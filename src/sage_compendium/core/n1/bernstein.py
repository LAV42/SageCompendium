r"""Super-Bernstein vertex operators and Macdonald Compendium automorphisms/specializations.

Implements:
1. All four families of super-Bernstein creation operators (Types I, I*, II, II*)
   building the four super-Schur bases ``s``, ``s*``, ``sbar``, ``sbar*`` recursively
   in the power-sum algebra:
   - L. Alarie-Vézina, O. Blondeau-Fournier, L. Lapointe, P. Mathieu,
     *Super Bernstein operators and super Schur functions* (arXiv:1802.01705).
   - L. Alarie-Vézina et al., *Symmetric functions in superspace: a compendium*
     (arXiv:1903.07777, Section "The Bernstein superoperators").
2. Full parity with ``SageCompendium.ipynb`` for Macdonald & Jack operations:
   - Second Macdonald automorphism ``rho_qt`` (arXiv:1903.07777 Eq. (2501)-(2509))
   - Modified Macdonald automorphism ``phi_t`` (arXiv:1903.07777 Eq. (2679))
   - Macdonald specialization ``macdonald_specialization`` (arXiv:1903.07777 Eq. (2604))
   - Integral forms ``jack_integral_form`` ($J_\Lambda^{(\alpha)} = v_\Lambda(\alpha) P_\Lambda^{(\alpha)}$)
     and ``macdonald_integral_form`` ($J_\Lambda^{(q, t)} = h_\Lambda^{\mathrm{lo}}(q, t) P_\Lambda^{(q, t)}$)
   - Modified Macdonald superpolynomial ``macdonald_modified`` ($H_\Lambda(q, t) = \varphi_t(J_\Lambda^{(q, t)})$).
"""

from __future__ import annotations

from functools import lru_cache
from typing import Mapping

import sympy as sp

from .algebra import ALPHA, P_alpha, P_qt, Q, SuperSymExpr, T, m
from .superpartition import (
    Superpartition,
    arm_length,
    b_stat,
    leg_length,
    partition_cells,
    superpartitions,
)

# --- Fast internal power-sum dict helpers ---


def _p_mul_dicts(
    d1: Mapping[Superpartition, sp.Expr],
    d2: Mapping[Superpartition, sp.Expr],
) -> dict[Superpartition, sp.Expr]:
    """Multiply two power-sum coefficient dicts without intermediate cancellation."""
    out: dict[Superpartition, sp.Expr] = {}
    for s1, c1 in d1.items():
        if c1 == 0:
            continue
        for s2, c2 in d2.items():
            if c2 == 0:
                continue
            sgn, s3 = s1.multiply_multiplicative(s2)
            if sgn == 0:
                continue
            out[s3] = out.get(s3, sp.Integer(0)) + (c1 * c2 if sgn == 1 else -(c1 * c2))
    return out


def _p_add_inplace(
    acc: dict[Superpartition, sp.Expr],
    terms: Mapping[Superpartition, sp.Expr],
    scale: sp.Expr | int = 1,
) -> None:
    for k, v in terms.items():
        if v == 0:
            continue
        acc[k] = acc.get(k, sp.Integer(0)) + (v if scale == 1 else (-v if scale == -1 else scale * v))


@lru_cache(maxsize=256)
def _h_bos_p_dict(r: int) -> dict[Superpartition, sp.Expr]:
    """Exact power-sum expansion of h_r = sum_{lam |- r} z_lam^{-1} p_lam."""
    if r < 0:
        return {}
    if r == 0:
        return {Superpartition((), ()): sp.Integer(1)}
    return {sp_k: sp.Rational(1, int(sp_k.z_lambda())) for sp_k in superpartitions(r, 0)}


@lru_cache(maxsize=256)
def _e_bos_p_dict(r: int) -> dict[Superpartition, sp.Expr]:
    """Exact power-sum expansion of e_r = sum_{lam |- r} (-1)^{r - ell(lam)} z_lam^{-1} p_lam."""
    if r < 0:
        return {}
    if r == 0:
        return {Superpartition((), ()): sp.Integer(1)}
    return {
        sp_k: sp.Rational((-1) ** (r - len(sp_k.bosonic)), int(sp_k.z_lambda()))
        for sp_k in superpartitions(r, 0)
    }


@lru_cache(maxsize=256)
def _htilde_p_dict(r: int) -> dict[Superpartition, sp.Expr]:
    """Exact power-sum expansion of h~_r = sum_{Lambda |- (r|1)} z_Lambda^{-1} p_Lambda."""
    if r < 0:
        return {}
    return {sp_k: sp.Rational(1, int(sp_k.z_lambda())) for sp_k in superpartitions(r, 1)}


@lru_cache(maxsize=256)
def _etilde_p_dict(r: int) -> dict[Superpartition, sp.Expr]:
    """Exact power-sum expansion of e~_r = sum_{Lambda |- (r|1)} (-1)^{r - ell(Lambda^s)} z_Lambda^{-1} p_Lambda."""
    if r < 0:
        return {}
    return {
        sp_k: sp.Rational((-1) ** (r - len(sp_k.bosonic)), int(sp_k.z_lambda()))
        for sp_k in superpartitions(r, 1)
    }


# --- Power-sum differential & adjoint operators ---


def d_p(expr: SuperSymExpr, k: int) -> SuperSymExpr:
    """Partial derivative d/dp_k acting on symmetric superfunctions (in power-sum basis)."""
    if k <= 0:
        return SuperSymExpr(expr.basis, {})
    p_terms = expr.to_basis("p").terms
    out: dict[Superpartition, sp.Expr] = {}
    for sp_k, c in p_terms.items():
        cnt = sp_k.bosonic.count(k)
        if cnt == 0:
            continue
        new_b = list(sp_k.bosonic)
        new_b.remove(k)
        nsp = Superpartition(sp_k.fermionic, new_b)
        out[nsp] = out.get(nsp, sp.Integer(0)) + c * cnt
    return SuperSymExpr("p", out).to_basis(expr.basis)


def _d_p_dict(p_terms: Mapping[Superpartition, sp.Expr], k: int) -> dict[Superpartition, sp.Expr]:
    out: dict[Superpartition, sp.Expr] = {}
    for sp_k, c in p_terms.items():
        cnt = sp_k.bosonic.count(k)
        if cnt == 0:
            continue
        new_b = list(sp_k.bosonic)
        new_b.remove(k)
        nsp = Superpartition(sp_k.fermionic, new_b)
        out[nsp] = out.get(nsp, sp.Integer(0)) + c * cnt
    return out


def d_ptilde(expr: SuperSymExpr, r: int) -> SuperSymExpr:
    """Left Grassmann derivative d/d(p~_r) acting on symmetric superfunctions."""
    if r < 0:
        return SuperSymExpr(expr.basis, {})
    return SuperSymExpr("p", _d_ptilde_dict(expr.to_basis("p").terms, r)).to_basis(expr.basis)


def _d_ptilde_dict(p_terms: Mapping[Superpartition, sp.Expr], r: int) -> dict[Superpartition, sp.Expr]:
    out: dict[Superpartition, sp.Expr] = {}
    for sp_k, c in p_terms.items():
        if r not in sp_k.fermionic:
            continue
        idx = sp_k.fermionic.index(r)
        sgn = -1 if (idx & 1) else 1
        new_f = sp_k.fermionic[:idx] + sp_k.fermionic[idx + 1 :]
        nsp = Superpartition(new_f, sp_k.bosonic)
        out[nsp] = out.get(nsp, sp.Integer(0)) + (c if sgn == 1 else -c)
    return out


def _apply_bos_perp_dict(
    bos_p_dict: Mapping[Superpartition, sp.Expr],
    target_p: Mapping[Superpartition, sp.Expr],
) -> dict[Superpartition, sp.Expr]:
    """Apply f[hat{d}_p] where p_k -> k * d/dp_k to a power-sum dict."""
    acc: dict[Superpartition, sp.Expr] = {}
    for sp_k, c in bos_p_dict.items():
        cur = dict(target_p)
        for part in sp_k.bosonic:
            cur = _d_p_dict(cur, part)
            if not cur:
                break
            cur = {k: v * part for k, v in cur.items()}
        if cur:
            _p_add_inplace(acc, cur, c)
    return {k: v for k, v in acc.items() if v != 0}


def e_perp(r: int, expr: SuperSymExpr) -> SuperSymExpr:
    """Adjoint operator e_r^perp = e_r[hat{d}_p] (p_k -> k * d/dp_k)."""
    if r < 0:
        return SuperSymExpr(expr.basis, {})
    if r == 0:
        return expr
    res = _apply_bos_perp_dict(_e_bos_p_dict(r), expr.to_basis("p").terms)
    return SuperSymExpr("p", res).to_basis(expr.basis)


def h_perp(r: int, expr: SuperSymExpr) -> SuperSymExpr:
    """Adjoint operator h_r^perp = h_r[hat{d}_p] (p_k -> k * d/dp_k)."""
    if r < 0:
        return SuperSymExpr(expr.basis, {})
    if r == 0:
        return expr
    res = _apply_bos_perp_dict(_h_bos_p_dict(r), expr.to_basis("p").terms)
    return SuperSymExpr("p", res).to_basis(expr.basis)


def _L0_dict(p_terms: Mapping[Superpartition, sp.Expr]) -> dict[Superpartition, sp.Expr]:
    """L_0 = d/d(e~_0) = sum_{r >= 0} h_r d_{p~_r} (arXiv:1903.07777 Eq. (3847))."""
    if not p_terms:
        return {}
    max_f = max((max(sp_k.fermionic) for sp_k in p_terms if sp_k.fermionic), default=-1)
    if max_f < 0:
        return {}
    acc: dict[Superpartition, sp.Expr] = {}
    for r in range(max_f + 1):
        dt = _d_ptilde_dict(p_terms, r)
        if dt:
            _p_add_inplace(acc, _p_mul_dicts(_h_bos_p_dict(r), dt))
    return {k: v for k, v in acc.items() if v != 0}


def L0(expr: SuperSymExpr) -> SuperSymExpr:
    """Apply odd derivation L_0 = d_{e~_0} = sum_{r >= 0} h_r d_{p~_r}."""
    return SuperSymExpr("p", _L0_dict(expr.to_basis("p").terms)).to_basis(expr.basis)


def _L0_perp_dict(p_terms: Mapping[Superpartition, sp.Expr]) -> dict[Superpartition, sp.Expr]:
    """L_0^perp = sum_{r >= 0} p~_r h_r[hat{d}_p] (arXiv:1903.07777 Eq. (3850))."""
    if not p_terms:
        return {}
    dmax = max((sum(sp_k.bosonic) for sp_k in p_terms), default=-1)
    acc: dict[Superpartition, sp.Expr] = {}
    for r in range(dmax + 1):
        hr = _apply_bos_perp_dict(_h_bos_p_dict(r), p_terms) if r > 0 else dict(p_terms)
        if hr:
            pt_r = {Superpartition((r,), ()): sp.Integer(1)}
            _p_add_inplace(acc, _p_mul_dicts(pt_r, hr))
    return {k: v for k, v in acc.items() if v != 0}


def L0_perp(expr: SuperSymExpr) -> SuperSymExpr:
    """Apply adjoint operator L_0^perp = sum_{r >= 0} p~_r h_r[hat{d}_p]."""
    return SuperSymExpr("p", _L0_perp_dict(expr.to_basis("p").terms)).to_basis(expr.basis)


def _beta_dict(k: int, p_terms: Mapping[Superpartition, sp.Expr]) -> dict[Superpartition, sp.Expr]:
    """Mode beta_k = sum_{j >= 0, j+k >= 0} p~_{j+k} d_{p~_j} (arXiv:1802.01705 Eq. (810))."""
    if not p_terms:
        return {}
    max_f = max((max(sp_k.fermionic) for sp_k in p_terms if sp_k.fermionic), default=-1)
    if max_f < 0:
        return {}
    acc: dict[Superpartition, sp.Expr] = {}
    for j in range(max_f + 1):
        if j + k < 0:
            continue
        dt = _d_ptilde_dict(p_terms, j)
        if dt:
            pt = {Superpartition((j + k,), ()): sp.Integer(1)}
            _p_add_inplace(acc, _p_mul_dicts(pt, dt))
    return {s: v for s, v in acc.items() if v != 0}


def beta_op(k: int, expr: SuperSymExpr) -> SuperSymExpr:
    """Apply fermionic shift mode beta_k = sum_{j >= 0} p~_{j+k} d_{p~_j}."""
    return SuperSymExpr("p", _beta_dict(k, expr.to_basis("p").terms)).to_basis(expr.basis)


def _V_mode_dict(s_deg: int, sign_dir: int, p_terms: Mapping[Superpartition, sp.Expr]) -> dict[Superpartition, sp.Expr]:
    """Apply [z^{sign_dir * s_deg}] of V_{sign_dir}(z) = exp(-sum_{k>0} (z^{+-k} / (+-k)) beta_{+-k}).

    - For ``sign_dir = +1``: ``V_+(z) = exp(-sum_{k>0} (z^k / k) beta_k) = sum_{s>=0} z^s h_s(-tilde{beta}_+)``.
    - For ``sign_dir = -1``: ``V_-(z) = exp(+sum_{k>0} (z^{-k} / k) beta_{-k}) = sum_{s>=0} z^{-s} h_s(+tilde{beta}_-)``.
    """
    if s_deg == 0:
        return dict(p_terms)
    if not p_terms:
        return {}
    sgn_factor = -1 if sign_dir == 1 else 1
    acc: dict[Superpartition, sp.Expr] = {}
    for sp_k, c in _h_bos_p_dict(s_deg).items():
        cur = dict(p_terms)
        for part in sp_k.bosonic:
            cur = _beta_dict(sign_dir * part, cur)
            if not cur:
                break
            if sgn_factor == -1:
                cur = {k: -v for k, v in cur.items()}
        if cur:
            _p_add_inplace(acc, cur, c)
    return {k: v for k, v in acc.items() if v != 0}


# --- Automorphisms rho and phi = omega o rho (arXiv:1802.01705 Sec. 3.4) ---


def rho_schur(expr: SuperSymExpr) -> SuperSymExpr:
    """Apply the Schur involution rho: p_k -> (-1)^{k-1} p_k, p~_r -> e~_r (1802.01705 Eq. (1512)).

    Satisfies ``rho(s_Lambda) = (-1)^{m(m-1)/2} s_{Lambda'}`` and ``rho^2 = id``.
    """
    p_terms = expr.to_basis("p").terms
    acc: dict[Superpartition, sp.Expr] = {}
    for sp_k, c in p_terms.items():
        bos_sgn = (-1) ** (sum(sp_k.bosonic) - len(sp_k.bosonic))
        cur: dict[Superpartition, sp.Expr] = {Superpartition((), sp_k.bosonic): c * bos_sgn}
        for r in reversed(sp_k.fermionic):
            cur = _p_mul_dicts(_etilde_p_dict(r), cur)
        _p_add_inplace(acc, cur)
    return SuperSymExpr("p", acc).to_basis(expr.basis)


def phi_schur(expr: SuperSymExpr) -> SuperSymExpr:
    """Apply homomorphism phi = omega o rho: p_k -> p_k, p~_r -> h~_r (1802.01705 Eq. (1571)).

    Maps Type I super-Schurs to Type II* super-Schurs: ``phi(s_Lambda) = sbar*_Lambda``.
    """
    p_terms = expr.to_basis("p").terms
    acc: dict[Superpartition, sp.Expr] = {}
    for sp_k, c in p_terms.items():
        cur: dict[Superpartition, sp.Expr] = {Superpartition((), sp_k.bosonic): c}
        for r in reversed(sp_k.fermionic):
            cur = _p_mul_dicts(_htilde_p_dict(r), cur)
        _p_add_inplace(acc, cur)
    return SuperSymExpr("p", acc).to_basis(expr.basis)


def phi_schur_inv(expr: SuperSymExpr) -> SuperSymExpr:
    """Apply inverse homomorphism phi^{-1} = rho o omega: p_k -> p_k, p~_r -> (-1)^r e~_r.

    Maps Type II* super-Schurs to Type I super-Schurs: ``phi^{-1}(sbar*_Lambda) = s_Lambda``.
    """
    p_terms = expr.to_basis("p").terms
    acc: dict[Superpartition, sp.Expr] = {}
    for sp_k, c in p_terms.items():
        cur: dict[Superpartition, sp.Expr] = {Superpartition((), sp_k.bosonic): c}
        for r in reversed(sp_k.fermionic):
            et = {k: ((-1) ** r) * v for k, v in _etilde_p_dict(r).items()}
            cur = _p_mul_dicts(et, cur)
        _p_add_inplace(acc, cur)
    return SuperSymExpr("p", acc).to_basis(expr.basis)


# --- All Four Families of Super-Bernstein Vertex Operators ---


def _bernstein_B_dict(n: int, eps: int, p_terms: Mapping[Superpartition, sp.Expr]) -> dict[Superpartition, sp.Expr]:
    """Type-I super-Bernstein modes B_n^{(0)}, B_n^{(1)} (1802.01705 Eq. (848), 1903.07777 Eq. (3879))."""
    if eps not in (0, 1):
        raise ValueError(f"Parity eps must be 0 or 1, got {eps}")
    if not p_terms:
        return {}
    dmax = max((sum(sp_k.bosonic) for sp_k in p_terms), default=-1)
    acc: dict[Superpartition, sp.Expr] = {}
    for r in range(dmax + 1):
        if n + r < 0:
            continue
        er = _apply_bos_perp_dict(_e_bos_p_dict(r), p_terms) if r > 0 else dict(p_terms)
        if not er:
            continue
        pt = {Superpartition((n + r,), ()): sp.Integer(1)}
        _p_add_inplace(acc, _p_mul_dicts(pt, er), -1 if (r & 1) else 1)
    acc = {k: v for k, v in acc.items() if v != 0}
    return acc if eps == 1 else _L0_dict(acc)


def bernstein_B(n: int, eps: int, expr: SuperSymExpr) -> SuperSymExpr:
    """Apply Type-I super-Bernstein operator B_n^{(eps)} (builds ``s_Lambda``).

    - ``B_n^{(1)} = sum_{r >= 0} (-1)^r p~_{n+r} o e_r^perp``
    - ``B_n^{(0)} = L_0 o B_n^{(1)}``
    """
    res = _bernstein_B_dict(n, eps, expr.to_basis("p").terms)
    return SuperSymExpr("p", res).to_basis(expr.basis)


def _bernstein_C_dict(n: int, eps: int, p_terms: Mapping[Superpartition, sp.Expr]) -> dict[Superpartition, sp.Expr]:
    """Type-I* super-Bernstein modes C_n^{(0)}, C_n^{(1)} (1802.01705 Eq. (988)-(993), 1903.07777 Eq. (3881))."""
    if eps not in (0, 1):
        raise ValueError(f"Parity eps must be 0 or 1, got {eps}")
    if not p_terms:
        return {}
    dmax = max((sum(sp_k.bosonic) for sp_k in p_terms), default=-1)
    acc: dict[Superpartition, sp.Expr] = {}
    for r in range(dmax + 1):
        if n + r < 0:
            continue
        er = _apply_bos_perp_dict(_e_bos_p_dict(r), p_terms) if r > 0 else dict(p_terms)
        if not er:
            continue
        _p_add_inplace(acc, _p_mul_dicts(_h_bos_p_dict(n + r), er), -1 if (r & 1) else 1)
    acc = {k: v for k, v in acc.items() if v != 0}
    return acc if eps == 0 else _L0_perp_dict(acc)


def bernstein_C(n: int, eps: int, expr: SuperSymExpr) -> SuperSymExpr:
    """Apply Type-I* super-Bernstein operator C_n^{(eps)} (builds ``s*_Lambda``).

    - ``C_n^{(0)} = sum_{r >= 0} (-1)^r h_{n+r} o e_r^perp``
    - ``C_n^{(1)} = L_0^perp o C_n^{(0)}``
    """
    res = _bernstein_C_dict(n, eps, expr.to_basis("p").terms)
    return SuperSymExpr("p", res).to_basis(expr.basis)


def _bernstein_Bbar_dict(n: int, eps: int, p_terms: Mapping[Superpartition, sp.Expr]) -> dict[Superpartition, sp.Expr]:
    """Type-II super-Bernstein modes Bbar_n^{(0)}, Bbar_n^{(1)} (1802.01705 Eq. (1675))."""
    if eps not in (0, 1):
        raise ValueError(f"Parity eps must be 0 or 1, got {eps}")
    if not p_terms:
        return {}
    dmax = max((sum(sp_k.bosonic) for sp_k in p_terms), default=-1)
    acc: dict[Superpartition, sp.Expr] = {}
    for r in range(dmax + 1):
        er = _apply_bos_perp_dict(_e_bos_p_dict(r), p_terms) if r > 0 else dict(p_terms)
        if not er:
            continue
        sgn = -1 if (r & 1) else 1
        for s_deg in range(n + r + 1):
            mult = _h_bos_p_dict(n + r - s_deg) if eps == 0 else _htilde_p_dict(n + r - s_deg)
            prod = _p_mul_dicts(mult, er)
            if not prod:
                continue
            shifted = _V_mode_dict(s_deg, +1, prod)
            if shifted:
                _p_add_inplace(acc, shifted, sgn)
    return {k: v for k, v in acc.items() if v != 0}


def bernstein_Bbar(n: int, eps: int, expr: SuperSymExpr) -> SuperSymExpr:
    """Apply Type-II super-Bernstein operator Bbar_n^{(eps)} (builds ``sbar_Lambda``).

    From arXiv:1802.01705 Eq. (824) and Eq. (1675):
        Bbar_n^{(0)} = sum_{r, s >= 0} (-1)^r h_s(-tilde{beta}_+) o h_{n+r-s} o e_r^perp,
        Bbar_n^{(1)} = sum_{r, s >= 0} (-1)^r h_s(-tilde{beta}_+) o h~_{n+r-s} o e_r^perp.
    """
    res = _bernstein_Bbar_dict(n, eps, expr.to_basis("p").terms)
    return SuperSymExpr("p", res).to_basis(expr.basis)


def _bernstein_Cbar_dict(n: int, eps: int, p_terms: Mapping[Superpartition, sp.Expr]) -> dict[Superpartition, sp.Expr]:
    """Type-II* super-Bernstein modes Cbar_n^{(0)}, Cbar_n^{(1)} (1802.01705 Eq. (825), (1620)).

    Directly expands the vertex operator
        Cbar(z; eta) = H(z) * (exp(eta d_{p~_0}) sum_{u >= 0} z^u p~_u) * E^perp(-z^{-1}) * V_-(z),
    giving ``Cbar_n^{(1)} = sum_{s, r >= 0} (-1)^r sum_{k + u = n + r + s} h_k p~_u e_r^perp h_s(+tilde{beta}_-)``
    and ``Cbar_n^{(0)} = d_{p~_0} o Cbar_n^{(1)}``.
    """
    if eps not in (0, 1):
        raise ValueError(f"Parity eps must be 0 or 1, got {eps}")
    if not p_terms:
        return {}
    max_f_sum = max((sum(sp_k.fermionic) for sp_k in p_terms), default=0)
    acc: dict[Superpartition, sp.Expr] = {}
    for s_deg in range(max_f_sum + 1):
        v_expr = _V_mode_dict(s_deg, -1, p_terms)
        if not v_expr:
            continue
        vdmax = max((sum(sp_k.bosonic) for sp_k in v_expr), default=-1)
        for r in range(vdmax + 1):
            target = n + r + s_deg
            if target < 0:
                continue
            er = _apply_bos_perp_dict(_e_bos_p_dict(r), v_expr) if r > 0 else dict(v_expr)
            if not er:
                continue
            sgn = -1 if (r & 1) else 1
            for k in range(target + 1):
                u = target - k
                pt_u = {Superpartition((u,), ()): sp.Integer(1)}
                prod = _p_mul_dicts(_h_bos_p_dict(k), _p_mul_dicts(pt_u, er))
                if prod:
                    _p_add_inplace(acc, prod, sgn)
    acc = {k: v for k, v in acc.items() if v != 0}
    return acc if eps == 1 else _d_ptilde_dict(acc, 0)


def bernstein_Cbar(n: int, eps: int, expr: SuperSymExpr) -> SuperSymExpr:
    """Apply Type-II* super-Bernstein operator Cbar_n^{(eps)} (builds ``sbar*_Lambda``).

    Matches both the direct vertex operator expansion (arXiv:1802.01705 Eq. (825))
    and the conjugation identity ``Cbar_n^{(eps)} = phi o B_n^{(eps)} o phi^{-1}`` (Lemma 3.4).
    """
    res = _bernstein_Cbar_dict(n, eps, expr.to_basis("p").terms)
    return SuperSymExpr("p", res).to_basis(expr.basis)


# Concise aliases matching paper notation
B_op = bernstein_B
C_op = bernstein_C
Bbar_op = bernstein_Bbar
Cbar_op = bernstein_Cbar


def _build_super_schur_via_dict_op(op_dict_fn, spart: Superpartition, target_basis: str = "p") -> SuperSymExpr:
    star, cstar = spart.partition_pair()
    cur: dict[Superpartition, sp.Expr] = {Superpartition((), ()): sp.Integer(1)}
    for i in range(len(cstar) - 1, -1, -1):
        val = star[i] if i < len(star) else 0
        eps = cstar[i] - val
        cur = op_dict_fn(val, eps, cur)
    return SuperSymExpr("p", cur).to_basis(target_basis)


def schur_from_bernstein(spart: Superpartition, basis: str = "p") -> SuperSymExpr:
    """Build Type-I super-Schur s_Lambda = B_{Lambda*_1}^{(eps_1)} ... B_{Lambda*_ell}^{(eps_ell)} . 1."""
    return _build_super_schur_via_dict_op(_bernstein_B_dict, spart, target_basis=basis)


def schur_star_from_bernstein(spart: Superpartition, basis: str = "p") -> SuperSymExpr:
    """Build Type-I* super-Schur s*_Lambda = C_{Lambda*_1}^{(eps_1)} ... C_{Lambda*_ell}^{(eps_ell)} . 1."""
    return _build_super_schur_via_dict_op(_bernstein_C_dict, spart, target_basis=basis)


def schur_bar_from_bernstein(spart: Superpartition, basis: str = "p") -> SuperSymExpr:
    """Build Type-II super-Schur sbar_Lambda = Bbar_{Lambda*_1}^{(eps_1)} ... Bbar_{Lambda*_ell}^{(eps_ell)} . 1."""
    return _build_super_schur_via_dict_op(_bernstein_Bbar_dict, spart, target_basis=basis)


def schur_bar_star_from_bernstein(spart: Superpartition, basis: str = "p") -> SuperSymExpr:
    """Build Type-II* super-Schur sbar*_Lambda = Cbar_{Lambda*_1}^{(eps_1)} ... Cbar_{Lambda*_ell}^{(eps_ell)} . 1."""
    return _build_super_schur_via_dict_op(_bernstein_Cbar_dict, spart, target_basis=basis)


# --- Missing Compendium Operations (SageCompendium.ipynb Parity) ---


@lru_cache(maxsize=256)
def _rho_qt_ptilde_dict(r: int, q: sp.Expr) -> dict[Superpartition, sp.Expr]:
    """Compute hat{rho}_{q,t}(p~_r) = sum_{Lambda |- (r|1)} z_Lambda^{-1} omega_Lambda prod_i (1 - q^{La^s_i}) p_Lambda."""
    out: dict[Superpartition, sp.Expr] = {}
    for la in superpartitions(r, 1):
        om = (-1) ** (la.bosonic_degree - len(la.bosonic))
        z = la.z_lambda()
        qprod = sp.Integer(1)
        for part in la.bosonic:
            qprod *= 1 - q**part
        out[la] = sp.cancel(om * qprod / z)
    return out


def rho_qt(
    expr: SuperSymExpr,
    q: sp.Expr = Q,
    t: sp.Expr = T,
    target_basis: str | None = None,
) -> SuperSymExpr:
    """Apply the second Macdonald automorphism hat{rho}_{q,t} (arXiv:1903.07777 Eq. (2501)-(2503)).

    Defined on power-sum generators by:
        hat{rho}_{q,t}(p_r)  = (-1)^{r-1} ((1 - q^r) / (1 - t^r)) p_r,
        hat{rho}_{q,t}(p~_r) = sum_{Lambda |- (r|1)} z_Lambda^{-1} omega_Lambda prod_i (1 - q^{Lambda^s_i}) p_Lambda.

    Conjecturally satisfies (with exact fermionic sign for all m >= 0, cf. SageCompendium Cell 280):
        hat{rho}_{q,t}(P_Lambda(q, t)) = (-1)^{m(m-1)/2} t^{|(Lambda')^a|} Q_{Lambda'}(t, q)
                                       = t^{|(Lambda')^a|} <P_{Lambda'}, P_{Lambda'}>_{t,q}^{-1} P_{Lambda'}(t, q).
    """
    q_sym = sp.sympify(q)
    t_sym = sp.sympify(t)
    p_terms = expr.to_basis("p").terms
    acc: dict[Superpartition, sp.Expr] = {}
    for sp_k, c in p_terms.items():
        bos_fac = sp.Integer(1)
        for r in sp_k.bosonic:
            bos_fac *= ((-1) ** (r - 1)) * (1 - q_sym**r) / (1 - t_sym**r)
        cur: dict[Superpartition, sp.Expr] = {Superpartition((), sp_k.bosonic): c * bos_fac}
        for r in reversed(sp_k.fermionic):
            cur = _p_mul_dicts(_rho_qt_ptilde_dict(r, q_sym), cur)
        _p_add_inplace(acc, cur)
    out_basis = expr.basis if target_basis is None else target_basis
    return SuperSymExpr("p", acc).to_basis(out_basis)


def phi_t(
    expr: SuperSymExpr,
    t: sp.Expr = T,
    target_basis: str | None = None,
) -> SuperSymExpr:
    """Apply the plethystic automorphism phi_t (arXiv:1903.07777 Eq. (2679)).

    Defined on power-sum generators by:
        phi_t(p_r) = (1 - t^r)^{-1} p_r  (r >= 1),    phi_t(p~_s) = p~_s  (s >= 0).
    """
    t_sym = sp.sympify(t)
    p_terms = expr.to_basis("p").terms
    out: dict[Superpartition, sp.Expr] = {}
    for sp_k, c in p_terms.items():
        fac = sp.Integer(1)
        for r in sp_k.bosonic:
            fac *= 1 - t_sym**r
        out[sp_k] = sp.cancel(c / fac)
    out_basis = expr.basis if target_basis is None else target_basis
    return SuperSymExpr("p", out).to_basis(out_basis)


def jack_v_lambda(spart: Superpartition, alpha: sp.Expr = ALPHA) -> sp.Expr:
    """Lower hook product v_Lambda(alpha) = prod_{s in B(Lambda)} h^{lo}_Lambda(s; alpha) (1903.07777 Eq. (1615))."""
    a_sym = sp.sympify(alpha)
    val = sp.Integer(1)
    for i, j in spart.bosonic_cells():
        val *= spart.lower_hook(i, j, a_sym)
    return sp.factor(val)


def macdonald_hlo(spart: Superpartition, q: sp.Expr = Q, t: sp.Expr = T) -> sp.Expr:
    """Lower (q, t)-hook product h^{lo}_Lambda(q, t) (arXiv:1903.07777 Eq. (2544), (2549))."""
    q_sym = sp.sympify(q)
    t_sym = sp.sympify(t)
    star, cstar = spart.partition_pair()
    val = sp.Integer(1)
    for i, j in spart.bosonic_cells():
        val *= 1 - (q_sym ** arm_length(cstar, i, j)) * (t_sym ** (leg_length(star, i, j) + 1))
    return sp.factor(val)


def macdonald_hup(spart: Superpartition, q: sp.Expr = Q, t: sp.Expr = T) -> sp.Expr:
    """Upper (q, t)-hook product h^{up}_Lambda(q, t) (arXiv:1903.07777 Eq. (2542), (2548))."""
    q_sym = sp.sympify(q)
    t_sym = sp.sympify(t)
    star, cstar = spart.partition_pair()
    val = sp.Integer(1)
    for i, j in spart.bosonic_cells():
        val *= 1 - (q_sym ** (arm_length(star, i, j) + 1)) * (t_sym ** leg_length(cstar, i, j))
    return sp.factor(val)


def macdonald_specialization(
    spart: Superpartition,
    n_vars: int,
    q: sp.Expr = Q,
    t: sp.Expr = T,
) -> sp.Expr:
    """Exact specialization P_Lambda(epsilon_{q,t}) in N variables (arXiv:1903.07777 Eq. (2604)).

    Evaluates ``(hat{varrho}_m P_Lambda^{(q,t)})|_{x_i = q^{-delta^m_i} t^{i-1}}`` via the
    closed combinatorial formula:
        P_Lambda(epsilon_{q,t}) = (t^{zeta_Lambda + n(Lambda^(*) / delta^{m+1})}
                                   / (q^{(m-1)|Lambda^a / delta^m| - n(Lambda^a / delta^m)} * h^{lo}_Lambda(q, t)))
                                  * prod_{(i, j) in S(Lambda)} (1 - q^{j-1} t^{N - (i-1)}).
    Returns ``0`` whenever ``len(spart) > n_vars``.
    """
    if len(spart) > n_vars:
        return sp.Integer(0)
    q_sym = sp.sympify(q)
    t_sym = sp.sympify(t)
    fm = spart.fermionic_degree
    stair_m = tuple(range(fm - 1, 0, -1))
    stair_mp1 = tuple(range(fm, 0, -1))

    zeta_val = spart.zeta()
    b_skew_cs = b_stat(spart.circle_star()) - b_stat(stair_mp1)
    q_exp_denom = (fm - 1) * (sum(spart.fermionic) - sum(stair_m)) - (
        b_stat(spart.fermionic) - b_stat(stair_m)
    )
    hlo = macdonald_hlo(spart, q_sym, t_sym)
    pref = (t_sym ** (zeta_val + b_skew_cs)) / ((q_sym ** q_exp_denom) * hlo)

    stair_cells = set(partition_cells(stair_mp1))
    prod_val = sp.Integer(1)
    for i, j in partition_cells(spart.circle_star()):
        if (i, j) not in stair_cells:
            prod_val *= 1 - (q_sym ** (j - 1)) * (t_sym ** (n_vars - (i - 1)))
    return sp.factor(pref * prod_val)


def jack_integral_form(spart: Superpartition, alpha: sp.Expr = ALPHA) -> SuperSymExpr:
    """Integral form of the Jack superpolynomial J_Lambda^{(alpha)} = v_Lambda(alpha) P_Lambda^{(alpha)}.

    Returned in the monomial basis ``m`` (arXiv:1903.07777 Eq. (1665)), where conjecturally
    every coefficient belongs to ``Z[alpha]``.
    """
    a_sym = sp.sympify(alpha)
    v_la = jack_v_lambda(spart, a_sym)
    p_m = m(P_alpha(spart))
    if a_sym != ALPHA:
        p_m = p_m.subs({ALPHA: a_sym})
    terms = {k: sp.expand(sp.cancel(v_la * v)) for k, v in p_m.terms.items()}
    return SuperSymExpr("m", terms)


def macdonald_integral_form(
    spart: Superpartition,
    q: sp.Expr = Q,
    t: sp.Expr = T,
) -> SuperSymExpr:
    """Integral form of the Macdonald superpolynomial J_Lambda^{(q, t)} = h^{lo}_Lambda(q, t) P_Lambda^{(q, t)}.

    Returned in the monomial basis ``m`` (arXiv:1903.07777 Eq. (2671)), where conjecturally
    every coefficient belongs to ``Z[q, t]``.
    """
    q_sym = sp.sympify(q)
    t_sym = sp.sympify(t)
    hlo = macdonald_hlo(spart, q_sym, t_sym)
    p_m = m(P_qt(spart))
    if q_sym != Q or t_sym != T:
        p_m = SuperSymExpr(
            "m",
            {k: sp.cancel(v.subs({Q: q_sym, T: t_sym}, simultaneous=True)) for k, v in p_m.terms.items()},
        )
    terms = {k: sp.expand(sp.cancel(hlo * v)) for k, v in p_m.terms.items()}
    return SuperSymExpr("m", terms)


def macdonald_modified(
    spart: Superpartition,
    q: sp.Expr = Q,
    t: sp.Expr = T,
    basis: str = "s",
) -> SuperSymExpr:
    """Modified Macdonald superpolynomial H_Lambda(q, t) = phi_t(J_Lambda^{(q, t)}) (1903.07777 Eq. (2683)).

    Defaults to the Type-I super-Schur basis ``s``, where coefficients are the (q, t)-Kostka
    polynomials ``K_{Omega, Lambda}(q, t)`` (conjecturally in ``N[q, t]``).
    """
    j_expr = macdonald_integral_form(spart, q, t)
    return phi_t(j_expr, t=t, target_basis=basis)
