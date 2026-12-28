"""Non-symmetric Jack & Macdonald polynomials, Dunkl/Hecke/Cherednik operators, and symmetrization.

Pure-Python/SymPy implementation replacing the Singular/SageMath routines in
``SageCompendium/superspace.py``. Grounded directly in:
- L. Alarie-Vézina, O. Blondeau-Fournier, P. Desrosiers, L. Lapointe, P. Mathieu,
  *Symmetric functions in superspace: a compendium of results and open problems*
  (arXiv:1903.07777, Sections "The symmetrization construction" and
  "Constructing the Macdonald superpolynomials from the non-symmetric Macdonald polynomials").
- O. Blondeau-Fournier, P. Desrosiers, L. Lapointe, P. Mathieu,
  *Macdonald polynomials in superspace: conjectural definition and positivity conjectures*
  (arXiv:1112.5188) and *Macdonald polynomials in superspace as eigenfunctions of commuting
  operators* (arXiv:1202.3922).

Conventions:
- All variable indices ``i`` are 0-indexed (``0 <= i < N`` for ``dunkl_operator`` and ``Y_i``;
  ``0 <= i < N - 1`` for Hecke generators ``T_i`` and ``T_i_inv``), matching ``SuperspacePoly``.
- Bosonic transpositions ``K_{ij}`` act only on the commuting variables ``x_i <-> x_j``.
- Diagonal permutations ``sigma`` act simultaneously on ``(x_i, theta_i) -> (x_{sigma(i)}, theta_{sigma(i)})``.
"""

from __future__ import annotations

from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
from math import factorial
from typing import Iterable, Sequence

import sympy as sp

from .algebra import ALPHA, Q, T
from .superpartition import Superpartition, compare_partition_dominance, inversion_count
from .superspace import SuperspacePoly


def eta_hat(composition: Sequence[int]) -> tuple[int, ...]:
    """Return the spectral shift tuple hat{eta}_i (arXiv:1903.07777 Eq. (1388)).

    For 0-indexed ``i in {0, ..., N-1}``:
        hat{eta}_i = #{j < i : eta_j >= eta_i} + #{j > i : eta_j > eta_i}.
    """
    eta = tuple(int(x) for x in composition)
    n = len(eta)
    return tuple(
        sum(1 for j in range(i) if eta[j] >= eta[i])
        + sum(1 for j in range(i + 1, n) if eta[j] > eta[i])
        for i in range(n)
    )


def bruhat_compare(comp1: Sequence[int], comp2: Sequence[int]) -> str:
    """Compare two weak compositions in the Baker-Forrester / Bruhat order (1801.02421, sparts.mpl).

    Returns ``'=='``, ``'>'``, ``'<'``, or ``'Non-comparable'``.
    Matches ``nu < eta`` iff ``nu^+ < eta^+`` in dominance order, or ``nu^+ == eta^+`` and
    partial sums satisfy ``sum_{k<=r} nu_k <= sum_{k<=r} eta_k`` (equivalently ``w_nu > w_eta``).
    """
    c1 = tuple(int(x) for x in comp1)
    c2 = tuple(int(x) for x in comp2)
    if c1 == c2:
        return "=="
    if len(c1) != len(c2) or sum(c1) != sum(c2):
        return "Non-comparable"
    p1 = sorted(c1, reverse=True)
    p2 = sorted(c2, reverse=True)
    dom = compare_partition_dominance(p1, p2)
    if dom != "==":
        return dom
    s1 = s2 = 0
    ge_all = True
    le_all = True
    for a, b in zip(c1, c2):
        s1 += a
        s2 += b
        if s1 < s2:
            ge_all = False
        if s1 > s2:
            le_all = False
    if ge_all:
        return ">"
    if le_all:
        return "<"
    return "Non-comparable"


def _swap_x(poly: SuperspacePoly, i: int, j: int) -> SuperspacePoly:
    """Apply bosonic transposition K_{ij}: x_i <-> x_j, leaving Grassmann variables untouched."""
    if i == j or poly.is_zero():
        return poly
    out: dict[tuple[int, tuple[int, ...]], sp.Expr] = {}
    for (mask, exps), coeff in poly.terms.items():
        ne = list(exps)
        ne[i], ne[j] = ne[j], ne[i]
        key = (mask, tuple(ne))
        out[key] = out.get(key, sp.Integer(0)) + coeff
    return SuperspacePoly(poly.n_vars, out)


def _cyclic_q_shift(poly: SuperspacePoly, q: sp.Expr = Q) -> SuperspacePoly:
    """Apply Cherednik cyclic operator omega = K_{N-2} ... K_0 tau_0 (arXiv:1903.07777 L2913).

    Explicitly: omega(f)(x_0, x_1, ..., x_{N-1}) = f(q x_{N-1}, x_0, ..., x_{N-2}).
    """
    if poly.is_zero():
        return poly
    n = poly.n_vars
    out: dict[tuple[int, tuple[int, ...]], sp.Expr] = {}
    for (mask, exps), coeff in poly.terms.items():
        ne = exps[1:] + (exps[0],)
        key = (mask, ne)
        out[key] = out.get(key, sp.Integer(0)) + coeff * (q ** exps[0])
    return SuperspacePoly(n, out)


# --- Dunkl-Cherednik operators & Non-symmetric Jack polynomials ---


def dunkl_operator(poly: SuperspacePoly, i: int, alpha: sp.Expr = ALPHA) -> SuperspacePoly:
    """Apply the trigonometric Dunkl-Cherednik operator D_i (0-indexed ``0 <= i < N``).

    Matches arXiv:1903.07777 Eq. (1371) (1-indexed ``1-i`` becomes ``-i`` in 0-indexing):
        D_i = alpha * x_i d/dx_i
              + sum_{j < i} (x_i / (x_i - x_j)) (1 - K_{ij})
              + sum_{j > i} (x_j / (x_i - x_j)) (1 - K_{ij})
              - i.
    """
    n = poly.n_vars
    if not (0 <= i < n):
        raise IndexError(f"Dunkl index i={i} out of range for N={n}")
    if poly.is_zero():
        return poly
    a_sym = sp.sympify(alpha)
    out: dict[tuple[int, tuple[int, ...]], sp.Expr] = {}
    for (mask, exps), coeff in poly.terms.items():
        a = exps[i]
        out[(mask, exps)] = out.get((mask, exps), sp.Integer(0)) + (a_sym * a - i) * coeff
        for j in range(n):
            if j == i:
                continue
            b = exps[j]
            if a == b:
                continue
            if j < i:
                # x_i / (x_i - x_j) * (x_i^a x_j^b - x_i^b x_j^a)
                if a > b:
                    for k in range(a - b):
                        ne = list(exps)
                        ne[i] = a - k
                        ne[j] = b + k
                        key = (mask, tuple(ne))
                        out[key] = out.get(key, sp.Integer(0)) + coeff
                else:
                    for k in range(b - a):
                        ne = list(exps)
                        ne[i] = a + 1 + k
                        ne[j] = b - 1 - k
                        key = (mask, tuple(ne))
                        out[key] = out.get(key, sp.Integer(0)) - coeff
            else:
                # x_j / (x_i - x_j) * (x_i^a x_j^b - x_i^b x_j^a)
                if a > b:
                    for k in range(a - b):
                        ne = list(exps)
                        ne[i] = a - 1 - k
                        ne[j] = b + 1 + k
                        key = (mask, tuple(ne))
                        out[key] = out.get(key, sp.Integer(0)) + coeff
                else:
                    for k in range(b - a):
                        ne = list(exps)
                        ne[i] = a + k
                        ne[j] = b - k
                        key = (mask, tuple(ne))
                        out[key] = out.get(key, sp.Integer(0)) - coeff
    return SuperspacePoly(n, out)


@lru_cache(maxsize=2048)
def _nonsym_jack_cached(eta: tuple[int, ...], alpha: sp.Expr) -> SuperspacePoly:
    """Knop-Sahi recursive construction of monic non-symmetric Jack polynomial E_eta^{(alpha)}."""
    n = len(eta)
    if all(e == 0 for e in eta):
        return SuperspacePoly.one(n)
    # Adjacent descent eta_i > eta_{i+1}: apply intertwining relation (1801.02421 Eq. (1149))
    for i in range(n - 1):
        if eta[i] > eta[i + 1]:
            mu_list = list(eta)
            mu_list[i], mu_list[i + 1] = mu_list[i + 1], mu_list[i]
            mu = tuple(mu_list)
            e_mu = _nonsym_jack_cached(mu, alpha)
            h = eta_hat(mu)
            delta = (alpha * mu[i] - h[i]) - (alpha * mu[i + 1] - h[i + 1])
            return _swap_x(e_mu, i, i + 1) - e_mu.scale(sp.cancel(1 / delta))
    # Weakly increasing composition with eta_{N-1} > 0: Knop-Sahi raising operator
    pre = (eta[-1] - 1,) + eta[:-1]
    e_pre = _nonsym_jack_cached(pre, alpha)
    out: dict[tuple[int, tuple[int, ...]], sp.Expr] = {}
    for (mask, exps), coeff in e_pre.terms.items():
        ne = exps[1:] + (exps[0] + 1,)
        out[(mask, ne)] = out.get((mask, ne), sp.Integer(0)) + coeff
    return SuperspacePoly(n, out)


def nonsym_jack(composition: Sequence[int], alpha: sp.Expr = ALPHA) -> SuperspacePoly:
    """Compute the monic non-symmetric Jack polynomial E_eta^{(alpha)}(x_0, ..., x_{N-1}).

    Satisfies ``D_i E_eta = (alpha * eta_i - hat{eta}_i) E_eta`` for all ``0 <= i < N``
    and ``E_eta = x^eta + sum_{nu < eta} a_{eta, nu}(alpha) x^nu`` in Bruhat order.
    """
    eta = tuple(int(x) for x in composition)
    if any(x < 0 for x in eta):
        raise ValueError(f"Composition entries must be >= 0, got {eta}")
    if len(eta) == 0:
        return SuperspacePoly.one(0)
    return _nonsym_jack_cached(eta, sp.sympify(alpha))


def _diag_symmetrize_fast(poly: SuperspacePoly) -> SuperspacePoly:
    """Sum sigma(poly) over all sigma in S_N with single final cancellation."""
    if poly.is_zero():
        return poly
    n = poly.n_vars
    out: dict[tuple[int, tuple[int, ...]], sp.Expr] = {}
    items = list(poly.terms.items())
    for perm in permutations(range(n)):
        for (mask, exps), coeff in items:
            if mask:
                mapped_bits = [perm[k] for k in range(n) if (mask & (1 << k))]
                sgn = -1 if (inversion_count(mapped_bits) & 1) else 1
                new_mask = 0
                for b in mapped_bits:
                    new_mask |= 1 << b
            else:
                sgn = 1
                new_mask = 0
            new_exps = [0] * n
            for k, e in enumerate(exps):
                new_exps[perm[k]] = e
            key = (new_mask, tuple(new_exps))
            out[key] = out.get(key, sp.Integer(0)) + (coeff if sgn == 1 else -coeff)
    return SuperspacePoly(n, out)


def _diag_coset_symmetrize(poly: SuperspacePoly, m_ferm: int) -> SuperspacePoly:
    """Sum sigma(poly) over left coset representatives S_N / S_{m, ..., N-1}.

    Valid when ``poly`` has Grassmann factor ``theta_0 ... theta_{m-1}`` and its bosonic
    coefficient is already symmetric in ``(x_m, ..., x_{N-1})``. Equals
    ``(1 / (N - m)!) * sum_{sigma in S_N} sigma(poly)``.
    """
    if poly.is_zero():
        return poly
    n = poly.n_vars
    if m_ferm == 0:
        return poly
    out: dict[tuple[int, tuple[int, ...]], sp.Expr] = {}
    items = list(poly.terms.items())
    all_idx = tuple(range(n))
    for ferm_pos in combinations(all_idx, m_ferm):
        ferm_set = set(ferm_pos)
        bos_pos = tuple(k for k in all_idx if k not in ferm_set)
        for ferm_perm in permutations(ferm_pos):
            perm = ferm_perm + bos_pos
            for (mask, exps), coeff in items:
                if mask:
                    mapped_bits = [perm[k] for k in range(n) if (mask & (1 << k))]
                    sgn = -1 if (inversion_count(mapped_bits) & 1) else 1
                    new_mask = 0
                    for b in mapped_bits:
                        new_mask |= 1 << b
                else:
                    sgn = 1
                    new_mask = 0
                new_exps = [0] * n
                for k, e in enumerate(exps):
                    new_exps[perm[k]] = e
                key = (new_mask, tuple(new_exps))
                out[key] = out.get(key, sp.Integer(0)) + (coeff if sgn == 1 else -coeff)
    return SuperspacePoly(n, out)


def jack_from_nonsym(
    spart: Superpartition,
    n_vars: int,
    alpha: sp.Expr = ALPHA,
) -> SuperspacePoly:
    """Construct Jack superpolynomial P_Lambda^{(alpha)}(x, theta) by symmetrizing E_{Lambda^R}.

    Implements arXiv:1903.07777 Eq. (1404):
        P_Lambda^{(alpha)}(x, theta) = ((-1)^{m(m-1)/2} / |Aut(Lambda^s)|)
                                       * sum_{sigma in S_N} sigma(theta_0 ... theta_{m-1} E_{Lambda^R}^{(alpha)}(x)),
    where ``Lambda^R = ((Lambda^a)^R, (Lambda^s_padded)^R)`` and ``|Aut(Lambda^s)|`` includes
    the multiplicity ``(N - ell(Lambda))!`` of trailing zeros in ``Lambda^s``.
    """
    if len(spart) > n_vars:
        return SuperspacePoly.zero(n_vars)
    if len(spart) == 0:
        return SuperspacePoly.one(n_vars)
    m = spart.fermionic_degree
    bos_padded = list(spart.bosonic) + [0] * (n_vars - len(spart))
    comp = list(reversed(spart.fermionic)) + list(reversed(bos_padded))
    e_poly = nonsym_jack(comp, alpha)

    # Dress with theta_0 * ... * theta_{m-1}
    theta_mask = (1 << m) - 1
    dressed = SuperspacePoly(
        n_vars,
        {(theta_mask, exps): coeff for (_, exps), coeff in e_poly.terms.items()},
    )
    sym = _diag_symmetrize_fast(dressed)
    aut = 1
    for cnt in Counter(bos_padded).values():
        aut *= factorial(cnt)
    sign = -1 if (((m * (m - 1)) // 2) & 1) else 1
    return sym.scale(sp.Rational(sign, aut))


# --- Hecke algebra, Cherednik operators Y_i, & Non-symmetric Macdonald polynomials ---


def T_i(poly: SuperspacePoly, i: int, t: sp.Expr = T) -> SuperspacePoly:
    """Apply Demazure-Lusztig / Hecke generator T_i (0-indexed ``0 <= i < N - 1``).

    Matches arXiv:1903.07777 Eq. (2905) and ``SageCompendium/superspace.py:T_i``:
        T_i = t + ((t x_i - x_{i+1}) / (x_i - x_{i+1})) (K_i - 1).
    Satisfies ``(T_i - t)(T_i + 1) = 0``, braid relations ``T_i T_{i+1} T_i = T_{i+1} T_i T_{i+1}``,
    and ``T_i T_j = T_j T_i`` for ``|i - j| > 1``.
    """
    n = poly.n_vars
    if not (0 <= i < n - 1):
        raise IndexError(f"Hecke index i={i} out of range for N={n}")
    if poly.is_zero():
        return poly
    t_sym = sp.sympify(t)
    out: dict[tuple[int, tuple[int, ...]], sp.Expr] = {}
    for (mask, exps), coeff in poly.terms.items():
        a, b = exps[i], exps[i + 1]
        out[(mask, exps)] = out.get((mask, exps), sp.Integer(0)) + t_sym * coeff
        if a == b:
            continue
        elif a > b:
            # (t x_i - x_{i+1}) * (x_i^b x_{i+1}^a - x_i^a x_{i+1}^b) / (x_i - x_{i+1})
            # = -(t x_i - x_{i+1}) * sum_{k=0}^{a-b-1} x_i^{a-1-k} x_{i+1}^{b+k}
            for k in range(a - b):
                ne1 = list(exps)
                ne1[i] = a - k
                ne1[i + 1] = b + k
                k1 = (mask, tuple(ne1))
                out[k1] = out.get(k1, sp.Integer(0)) - t_sym * coeff

                ne2 = list(exps)
                ne2[i] = a - 1 - k
                ne2[i + 1] = b + 1 + k
                k2 = (mask, tuple(ne2))
                out[k2] = out.get(k2, sp.Integer(0)) + coeff
        else:
            # +(t x_i - x_{i+1}) * sum_{k=0}^{b-a-1} x_i^{a+k} x_{i+1}^{b-1-k}
            for k in range(b - a):
                ne1 = list(exps)
                ne1[i] = a + 1 + k
                ne1[i + 1] = b - 1 - k
                k1 = (mask, tuple(ne1))
                out[k1] = out.get(k1, sp.Integer(0)) + t_sym * coeff

                ne2 = list(exps)
                ne2[i] = a + k
                ne2[i + 1] = b - k
                k2 = (mask, tuple(ne2))
                out[k2] = out.get(k2, sp.Integer(0)) - coeff
    return SuperspacePoly(n, out)


def T_i_inv(poly: SuperspacePoly, i: int, t: sp.Expr = T) -> SuperspacePoly:
    """Apply inverse Hecke generator ``T_i^{-1} = t^{-1} - 1 + t^{-1} T_i`` (arXiv:1903.07777 L2913)."""
    t_sym = sp.sympify(t)
    return poly.scale(1 / t_sym - 1) + T_i(poly, i, t_sym).scale(1 / t_sym)


def T_w(poly: SuperspacePoly, word: Iterable[int], t: sp.Expr = T) -> SuperspacePoly:
    """Apply ``T_{i_1} ... T_{i_k}`` (left-to-right in operator notation, so ``i_k`` acts first)."""
    cur = poly
    for idx in reversed(list(word)):
        cur = T_i(cur, idx, t)
    return cur


def Y_i(poly: SuperspacePoly, i: int, q: sp.Expr = Q, t: sp.Expr = T) -> SuperspacePoly:
    """Apply the commuting Cherednik operator Y_i (0-indexed ``0 <= i < N``).

    Matches arXiv:1903.07777 Eq. (2915) (1-indexed ``t^{-N+i}`` becomes ``t^{-(N-1-i)}``):
        Y_i = t^{-(N - 1 - i)} T_i ... T_{N-2} omega T_0^{-1} ... T_{i-1}^{-1}.
    """
    n = poly.n_vars
    if not (0 <= i < n):
        raise IndexError(f"Cherednik index i={i} out of range for N={n}")
    if poly.is_zero():
        return poly
    q_sym = sp.sympify(q)
    t_sym = sp.sympify(t)
    cur = poly
    for k in range(i - 1, -1, -1):
        cur = T_i_inv(cur, k, t_sym)
    cur = _cyclic_q_shift(cur, q_sym)
    for k in range(n - 2, i - 1, -1):
        cur = T_i(cur, k, t_sym)
    return cur.scale(t_sym ** (-(n - 1 - i)))


@lru_cache(maxsize=2048)
def _nonsym_macdonald_cached(eta: tuple[int, ...], q: sp.Expr, t: sp.Expr) -> SuperspacePoly:
    """Knop-Sahi recursive construction of monic non-symmetric Macdonald polynomial E_eta(x; q, t)."""
    n = len(eta)
    if all(e == 0 for e in eta):
        return SuperspacePoly.one(n)
    # Adjacent descent eta_i > eta_{i+1}: apply Hecke intertwiner on mu = s_i eta (mu_i < mu_{i+1})
    for i in range(n - 1):
        if eta[i] > eta[i + 1]:
            mu_list = list(eta)
            mu_list[i], mu_list[i + 1] = mu_list[i + 1], mu_list[i]
            mu = tuple(mu_list)
            e_mu = _nonsym_macdonald_cached(mu, q, t)
            h = eta_hat(mu)
            yi = (q ** mu[i]) * (t ** (-h[i]))
            yip1 = (q ** mu[i + 1]) * (t ** (-h[i + 1]))
            shift = sp.cancel((1 - t) / (1 - yip1 / yi))
            cand = T_i(e_mu, i, t) + e_mu.scale(shift)
            lead = cand.terms[(0, eta)]
            return cand.scale(sp.cancel(1 / lead))
    # Weakly increasing composition with eta_{N-1} > 0: Knop-Sahi raising operator
    pre = (eta[-1] - 1,) + eta[:-1]
    e_pre = _nonsym_macdonald_cached(pre, q, t)
    shifted = _cyclic_q_shift(e_pre, q)
    out: dict[tuple[int, tuple[int, ...]], sp.Expr] = {}
    q_pref = q ** (-pre[0])
    for (mask, exps), coeff in shifted.terms.items():
        ne = exps[:-1] + (exps[-1] + 1,)
        out[(mask, ne)] = out.get((mask, ne), sp.Integer(0)) + coeff * q_pref
    return SuperspacePoly(n, out)


def nonsym_macdonald(
    composition: Sequence[int],
    q: sp.Expr = Q,
    t: sp.Expr = T,
) -> SuperspacePoly:
    """Compute the monic non-symmetric Macdonald polynomial E_eta(x_0, ..., x_{N-1}; q, t).

    Satisfies ``Y_i E_eta = q^{eta_i} t^{-hat{eta}_i} E_eta`` for all ``0 <= i < N``
    and ``E_eta = x^eta + sum_{nu < eta} b_{eta, nu}(q, t) x^nu`` in Bruhat order.
    """
    eta = tuple(int(x) for x in composition)
    if any(x < 0 for x in eta):
        raise ValueError(f"Composition entries must be >= 0, got {eta}")
    if len(eta) == 0:
        return SuperspacePoly.one(0)
    return _nonsym_macdonald_cached(eta, sp.sympify(q), sp.sympify(t))


def hecke_symmetrizer(
    poly: SuperspacePoly,
    start: int,
    end: int,
    t: sp.Expr = T,
) -> SuperspacePoly:
    """Apply Hecke t-symmetrizer U^+_{start, ..., end-1} = sum_{sigma in S_k} T_sigma.

    Uses the exact Coxeter coset factorization
        U^+_k = (1 + T_{k-2} + T_{k-3} T_{k-2} + ... + T_0 ... T_{k-2}) U^+_{k-1},
    reducing O(k^2 * k!) Hecke applications to just k(k-1)/2 applications of T_i.
    """
    k = end - start
    if k <= 1 or poly.is_zero():
        return poly
    t_sym = sp.sympify(t)
    cur = poly
    for r in range(1, k):
        # Apply (1 + T_{start+r-1} + T_{start+r-2} T_{start+r-1} + ... + T_{start} ... T_{start+r-1})
        acc = cur
        term = cur
        for j in range(start + r - 1, start - 1, -1):
            term = T_i(term, j, t_sym)
            acc = acc + term
        cur = acc
    return cur


def hecke_antisymmetrizer(
    poly: SuperspacePoly,
    start: int,
    end: int,
    t: sp.Expr = T,
) -> SuperspacePoly:
    """Apply Hecke t-antisymmetrizer U^-_{start, ..., end-1} = sum_{sigma in S_k} (-t)^{-l(sigma)} T_sigma."""
    k = end - start
    if k <= 1 or poly.is_zero():
        return poly
    t_sym = sp.sympify(t)
    neg_t_inv = -1 / t_sym
    cur = poly
    for r in range(1, k):
        acc = cur
        term = cur
        for j in range(start + r - 1, start - 1, -1):
            term = T_i(term, j, t_sym).scale(neg_t_inv)
            acc = acc + term
        cur = acc
    return cur


def macdonald_from_nonsym(
    spart: Superpartition,
    n_vars: int,
    q: sp.Expr = Q,
    t: sp.Expr = T,
) -> SuperspacePoly:
    """Construct Macdonald superpolynomial P_Lambda^{(q, t)}(x, theta) by t-symmetrization of E_{Lambda^R}.

    Implements arXiv:1903.07777 Eq. (2945) (and ``SageCompendium/superspace.py:_mac_from_ns``):
        P_Lambda(q, t) propto sum_{sigma in S_N} sigma(theta_0 ... theta_{m-1} U^+_{m,...,N-1} E_{Lambda^R}(q, t)),
    using the exact cancellation
        prod_{i<j<=m} ((x_i - x_j) / (t x_i - x_j)) * U^-_{(1,...,m)} = t^{-m(m-1)/2} A_{(1,...,m)}
    and normalized so that the coefficient of the leading monomial ``m_Lambda`` equals ``1``.
    """
    if len(spart) > n_vars:
        return SuperspacePoly.zero(n_vars)
    if len(spart) == 0:
        return SuperspacePoly.one(n_vars)
    q_sym = sp.sympify(q)
    t_sym = sp.sympify(t)
    m = spart.fermionic_degree
    bos_padded = list(spart.bosonic) + [0] * (n_vars - len(spart))
    comp = list(reversed(spart.fermionic)) + list(reversed(bos_padded))

    e_poly = nonsym_macdonald(comp, q_sym, t_sym)
    # Apply Hecke t-symmetrizer U^+_{m, ..., N-1}; result is symmetric in (x_m, ..., x_{N-1})
    sym_bos = hecke_symmetrizer(e_poly, m, n_vars, t_sym)

    theta_mask = (1 << m) - 1
    dressed = SuperspacePoly(
        n_vars,
        {(theta_mask, exps): coeff for (_, exps), coeff in sym_bos.terms.items()},
    )
    # Since sym_bos is already symmetric in (x_m, ..., x_{N-1}), coset symmetrization suffices!
    sym = _diag_coset_symmetrize(dressed, m)

    # Normalize to monic in m_Lambda (leading term: theta_0...theta_{m-1} x_0^{La^a_0}...x_{N-1}^{La^s_{N-m-1}})
    lead_exps = tuple(spart.fermionic) + tuple(bos_padded)
    lead_coeff = sym.terms[(theta_mask, lead_exps)]
    return sym.scale(sp.cancel(1 / lead_coeff))
