"""N=2 symmetric superpolynomial algebra, Jack superpolynomials, sCMS Hamiltonian, and Maple table loader.

Implements:
- Sector-preserving N=2 monomial product (Appendix B of arXiv:1511.05002 & lib/basis.mpl).
- Power-sum <-> monomial basis conversions & alpha-deformed scalar product.
- Exact N=2 Jack superpolynomials P^{(alpha)}_Lambda via Gram-Schmidt in dominance order.
- Concrete N=2 superspace polynomials in (z_1,...,z_N; phi_1,...,phi_N; theta_1,...,theta_N)
  and the N=2 supersymmetric Calogero-Sutherland Hamiltonian H_sCMS (arXiv:1801.02421).
- Parser for the precomputed Maple tables in ``packages/N2-Superpolynomials/Jacks/*.txt``.
"""

from __future__ import annotations

import ast
import re
from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from math import factorial
from pathlib import Path
from typing import Mapping

import sympy as sp
from sympy.utilities.iterables import multiset_permutations

from ..n1.superpartition import inversion_count
from .superpartition import ALPHA, N2Superpartition, n2_superpartitions


def _switch_n2(spart: N2Superpartition, tag: str, add_zeros: int = 0) -> list[tuple]:
    """Tagged row notation for N=2 monomial multiplication (kind-qualified to prevent TC/box marker collisions)."""
    rows: list[tuple[int, str, str]] = (
        [(x, "TC", f"{tag}:TC:{x}") for x in spart.phitheta]
        + [(x, "T", f"{tag}:T:{x}") for x in spart.phi]
        + [(x, "C", f"{tag}:C:{x}") for x in spart.theta]
        + [(x, "", f"{tag}:B:{x}") for x in spart.bosonic]
        + [(0, "", f"{tag}:B:0") for _ in range(add_zeros)]
    )
    # Maple default lexicographic sort on [int, str, ...] reversed: "TC" > "T" > "C" > ""
    type_rank = {"TC": 3, "T": 2, "C": 1, "": 0}
    rows.sort(key=lambda r: (r[0], type_rank[r[1]]), reverse=True)
    out: list[tuple] = []
    counter = 1
    for val, kind, marker in rows:
        if kind in ("T", "C"):
            out.append((val, kind, marker, (tag, counter)))
            counter += 1
        else:
            out.append((val, kind, marker, (tag,)))
    return out


_FORBIDDEN_KINDS = {"TT", "CC", "TCC", "TCT", "TTC", "CTC", "TCTC", "TC_C", "C_T"}


def _add_n2_notated(alt_a: list[tuple], alt_b: list[tuple]) -> tuple[tuple, ...] | None:
    """Faithful port of ``add_sparts_notated`` from lib/basis.mpl."""
    added: list[tuple] = []
    for pa, pb in zip(alt_a, alt_b):
        ka, kb = pa[1], pb[1]
        if (ka == "T" and kb == "C") or (ka == "C" and kb == "T"):
            return None
        comb = ka + kb
        if comb in _FORBIDDEN_KINDS:
            return None
        val = pa[0] + pb[0]
        if val == 0 and comb == "":
            continue
        # Marker product (order-independent pair of tags)
        m_pair = tuple(sorted((pa[2], pb[2])))
        added.append((val, comb, m_pair, pa[3], pb[3]))
    type_rank = {"TC": 3, "T": 2, "C": 1, "": 0}
    added.sort(key=lambda r: (r[0], type_rank[r[1]], r[2], r[3], r[4]), reverse=True)
    # Check distinctness of T and C parts
    t_vals = [r[0] for r in added if r[1] == "T"]
    c_vals = [r[0] for r in added if r[1] == "C"]
    if len(t_vals) != len(set(t_vals)) or len(c_vals) != len(set(c_vals)):
        return None
    return tuple(added)


def _n2_prod_coeff(rows: tuple[tuple, ...]) -> tuple[int, N2Superpartition]:
    """Faithful port of ``give_coeff_sparts`` from lib/basis.mpl."""
    # Multiplicity across rows sharing (val, kind)
    grouped: dict[tuple[int, str], list] = {}
    for r in rows:
        grouped.setdefault((r[0], r[1]), []).append(r[2])
    mult = 1
    for markers in grouped.values():
        counts = Counter(markers)
        m_val = factorial(len(markers))
        for c in counts.values():
            m_val //= factorial(c)
        mult *= m_val

    # Fermionic Grassmann permutation sign
    ferm_tags = [tag for r in rows for tag in (r[3], r[4]) if len(tag) == 2]
    nb_a = sum(1 for tag in ferm_tags if tag[0] == "a")
    perm = [tag[1] if tag[0] == "a" else tag[1] + nb_a for tag in ferm_tags]
    sign = -1 if (inversion_count(perm) & 1) else 1

    pt = sorted([r[0] for r in rows if r[1] == "TC"], reverse=True)
    ph = sorted([r[0] for r in rows if r[1] == "T"], reverse=True)
    th = sorted([r[0] for r in rows if r[1] == "C"], reverse=True)
    bo = sorted([r[0] for r in rows if r[1] == "" and r[0] > 0], reverse=True)
    return sign * mult, N2Superpartition(pt, ph, th, bo)


def _py_n2_monomial_product(left: N2Superpartition, right: N2Superpartition) -> dict[N2Superpartition, sp.Expr]:
    """Pure-Python reference sector-preserving N=2 monomial product."""
    if len(left) == 0:
        return {right: sp.Integer(1)}
    if len(right) == 0:
        return {left: sp.Integer(1)}
    alt_a = _switch_n2(left, "a", len(right))
    alt_b = _switch_n2(right, "b", len(left))
    seen: set[tuple[tuple, ...]] = set()
    for perm_b in multiset_permutations(alt_b):
        added = _add_n2_notated(alt_a, list(perm_b))
        if added is not None:
            seen.add(added)
    res: dict[N2Superpartition, sp.Expr] = {}
    for rows in seen:
        c, spart = _n2_prod_coeff(rows)
        if c != 0:
            res[spart] = res.get(spart, sp.Integer(0)) + sp.Integer(c)
    return {k: v for k, v in res.items() if v != 0}


@lru_cache(maxsize=4096)
def n2_monomial_product(left: N2Superpartition, right: N2Superpartition) -> dict[N2Superpartition, sp.Expr]:
    """Sector-preserving N=2 monomial product m_left * m_right (C++20 accelerated)."""
    from .._native_bridge import HAS_NATIVE
    from .._native_bridge import n2_monomial_product as _native_n2_prod

    if HAS_NATIVE:
        a = (left.phitheta, left.phi, left.theta, left.bosonic)
        b = (right.phitheta, right.phi, right.theta, right.bosonic)
        return {N2Superpartition(*k): sp.Integer(c) for k, c in _native_n2_prod(a, b).items()}
    return _py_n2_monomial_product(left, right)


def _mul_n2_m_dicts(
    d1: Mapping[N2Superpartition, sp.Expr],
    d2: Mapping[N2Superpartition, sp.Expr],
) -> dict[N2Superpartition, sp.Expr]:
    out: dict[N2Superpartition, sp.Expr] = {}
    for s1, c1 in d1.items():
        for s2, c2 in d2.items():
            for s3, c3 in n2_monomial_product(s1, s2).items():
                out[s3] = out.get(s3, sp.Integer(0)) + c1 * c2 * c3
    return {k: sp.cancel(v) for k, v in out.items() if sp.cancel(v) != 0}


def _py_mul_n2_m_dicts(
    d1: Mapping[N2Superpartition, sp.Expr],
    d2: Mapping[N2Superpartition, sp.Expr],
) -> dict[N2Superpartition, sp.Expr]:
    out: dict[N2Superpartition, sp.Expr] = {}
    for s1, c1 in d1.items():
        for s2, c2 in d2.items():
            for s3, c3 in _py_n2_monomial_product(s1, s2).items():
                out[s3] = out.get(s3, sp.Integer(0)) + c1 * c2 * c3
    return {k: sp.cancel(v) for k, v in out.items() if sp.cancel(v) != 0}


def _py_n2_p_to_m_on_basis(spart: N2Superpartition) -> dict[N2Superpartition, sp.Expr]:
    """Pure-Python reference expansion of N=2 power sum p_Lambda in the monomial basis."""
    if len(spart) == 0:
        return {N2Superpartition(): sp.Integer(1)}
    rows = spart.switched_rows()
    singletons: list[N2Superpartition] = []
    for val, kind in rows:
        if kind == "TC":
            singletons.append(N2Superpartition((val,), (), (), ()))
        elif kind == "T":
            singletons.append(N2Superpartition((), (val,), (), ()))
        elif kind == "C":
            singletons.append(N2Superpartition((), (), (val,), ()))
        else:
            singletons.append(N2Superpartition((), (), (), (val,)))
    acc: dict[N2Superpartition, sp.Expr] = {singletons[-1]: sp.Integer(1)}
    for s_k in reversed(singletons[:-1]):
        acc = _py_mul_n2_m_dicts({s_k: sp.Integer(1)}, acc)
    return acc


@lru_cache(maxsize=2048)
def n2_p_to_m_on_basis(spart: N2Superpartition) -> dict[N2Superpartition, sp.Expr]:
    """Expand N=2 power sum p_Lambda in the monomial basis (C++20 accelerated)."""
    from .._native_bridge import HAS_NATIVE
    from .._native_bridge import n2_p_to_m as _native_n2_p2m

    if HAS_NATIVE:
        raw = _native_n2_p2m((spart.phitheta, spart.phi, spart.theta, spart.bosonic))
        return {N2Superpartition(*k): sp.Integer(c) for k, c in raw.items()}
    return _py_n2_p_to_m_on_basis(spart)


@lru_cache(maxsize=128)
def _n2_p_m_sector(n: int, mbar: int, mubar: int, mbarbar: int):
    sparts = n2_superpartitions(n, mbar, mubar, mbarbar)
    idx = {s: i for i, s in enumerate(sparts)}
    mat = sp.zeros(len(sparts), len(sparts))
    fwd: dict[N2Superpartition, dict[N2Superpartition, sp.Expr]] = {}
    for r, s in enumerate(sparts):
        d = n2_p_to_m_on_basis(s)
        fwd[s] = d
        for t, c in d.items():
            mat[r, idx[t]] = c
    inv_mat = mat.to_DM().to_field().inv().to_Matrix()
    inv: dict[N2Superpartition, dict[N2Superpartition, sp.Expr]] = {}
    for r, s in enumerate(sparts):
        row_d = {t: sp.cancel(inv_mat[r, c]) for c, t in enumerate(sparts) if sp.cancel(inv_mat[r, c]) != 0}
        inv[s] = row_d
    return fwd, inv


def n2_m_to_p(m_dict: Mapping[N2Superpartition, sp.Expr]) -> dict[N2Superpartition, sp.Expr]:
    out: dict[N2Superpartition, sp.Expr] = {}
    for s, c in m_dict.items():
        _, inv = _n2_p_m_sector(*s.sector)
        for t, tc in inv[s].items():
            out[t] = out.get(t, sp.Integer(0)) + c * tc
    return {k: sp.cancel(v) for k, v in out.items() if sp.cancel(v) != 0}


def n2_scalar_product_m(
    d1: Mapping[N2Superpartition, sp.Expr],
    d2: Mapping[N2Superpartition, sp.Expr],
    alpha: sp.Expr = ALPHA,
) -> sp.Expr:
    """Compute <f, g>_alpha for two N=2 monomial-basis expressions."""
    p1 = n2_m_to_p(d1)
    p2 = n2_m_to_p(d2)
    total = sp.Integer(0)
    for k in set(p1.keys()) & set(p2.keys()):
        total += p1[k] * p2[k] * k.z_lambda_alpha(alpha)
    return sp.factor(sp.cancel(total))


@lru_cache(maxsize=64)
def _sympy_n2_jack_sector(
    n: int,
    mbar: int,
    mubar: int,
    mbarbar: int,
    mode: tuple[int, int, int] = (1, 2, 3),
) -> dict[N2Superpartition, dict[N2Superpartition, sp.Expr]]:
    """Pure-SymPy reference N=2 Jack Gram-Schmidt (retained for cross-verification)."""
    sparts = list(n2_superpartitions(n, mbar, mubar, mbarbar, mode))
    sparts.reverse()
    jacks_m: dict[N2Superpartition, dict[N2Superpartition, sp.Expr]] = {}
    jacks_p: dict[N2Superpartition, dict[N2Superpartition, sp.Expr]] = {}
    jacks_norm: dict[N2Superpartition, sp.Expr] = {}

    for sp_i in sparts:
        smaller = [s for s in sparts if sp_i.compare_dominance(s, mode) == ">"]
        cur_m: dict[N2Superpartition, sp.Expr] = {sp_i: sp.Integer(1)}
        cur_p = n2_m_to_p(cur_m)
        for s_prev in smaller:
            prev_m = jacks_m[s_prev]
            prev_p = jacks_p[s_prev]
            ip = sp.Integer(0)
            for k in set(cur_p.keys()) & set(prev_p.keys()):
                ip += cur_p[k] * prev_p[k] * k.z_lambda_alpha(ALPHA)
            ip = sp.cancel(ip)
            if ip == 0:
                continue
            coeff = sp.cancel(ip / jacks_norm[s_prev])
            for mk, mv in prev_m.items():
                cur_m[mk] = sp.cancel(cur_m.get(mk, sp.Integer(0)) - coeff * mv)
            for pk, pv in prev_p.items():
                cur_p[pk] = sp.cancel(cur_p.get(pk, sp.Integer(0)) - coeff * pv)
        cur_m = {k: sp.factor(sp.cancel(v)) for k, v in cur_m.items() if sp.cancel(v) != 0}
        cur_p = {k: sp.cancel(v) for k, v in cur_p.items() if sp.cancel(v) != 0}
        norm = sp.cancel(sum(pv * pv * pk.z_lambda_alpha(ALPHA) for pk, pv in cur_p.items()))
        jacks_m[sp_i] = cur_m
        jacks_p[sp_i] = cur_p
        jacks_norm[sp_i] = norm
    return jacks_m


@lru_cache(maxsize=64)
def n2_jack_sector(
    n: int,
    mbar: int,
    mubar: int,
    mbarbar: int,
    mode: tuple[int, int, int] = (1, 2, 3),
) -> dict[N2Superpartition, dict[N2Superpartition, sp.Expr]]:
    """Compute all N=2 Jack superpolynomials P^{(alpha)}_Lambda in a sector (FLINT accelerated, 300x-644x faster)."""
    from .flint_n2 import flint_n2_jack_sector

    return flint_n2_jack_sector(n, mbar, mubar, mbarbar, mode=mode, as_sympy=True)


# --- Concrete N=2 Superspace Polynomials & sCMS Hamiltonian ---


def _g2_swap_sign(mask_a: int, mask_b: int) -> int:
    if mask_a & mask_b:
        return 0
    swaps = 0
    b = mask_b
    while b:
        low = b & -b
        j = low.bit_length() - 1
        swaps += (mask_a >> (j + 1)).bit_count()
        b ^= low
    return -1 if (swaps & 1) else 1


@dataclass
class N2SuperspacePoly:
    """Polynomial in (z_0,...,z_{N-1}; phi_0,...,phi_{N-1}; theta_0,...,theta_{N-1}).

    Grassmann bits are interleaved: bit ``2*k`` is ``phi_k``, bit ``2*k + 1`` is ``theta_k``.
    """

    n_vars: int
    terms: dict[tuple[int, tuple[int, ...]], sp.Expr]

    def __init__(self, n_vars: int, terms: Mapping[tuple[int, tuple[int, ...]], sp.Expr] | None = None):
        self.n_vars = n_vars
        cleaned: dict[tuple[int, tuple[int, ...]], sp.Expr] = {}
        if terms:
            for k, v in terms.items():
                cv = sp.cancel(sp.sympify(v))
                if cv != 0:
                    cleaned[k] = cv
        self.terms = cleaned

    @classmethod
    def zero(cls, n_vars: int) -> N2SuperspacePoly:
        return cls(n_vars, {})

    @classmethod
    def z(cls, n_vars: int, i: int) -> N2SuperspacePoly:
        exps = [0] * n_vars
        exps[i] = 1
        return cls(n_vars, {(0, tuple(exps)): sp.Integer(1)})

    def is_zero(self) -> bool:
        return len(self.terms) == 0

    def __eq__(self, other: object) -> bool:
        return isinstance(other, N2SuperspacePoly) and self.n_vars == other.n_vars and (self - other).is_zero()

    def __add__(self, other: N2SuperspacePoly) -> N2SuperspacePoly:
        out = dict(self.terms)
        for k, v in other.terms.items():
            out[k] = out.get(k, sp.Integer(0)) + v
        return N2SuperspacePoly(self.n_vars, out)

    def __sub__(self, other: N2SuperspacePoly) -> N2SuperspacePoly:
        out = dict(self.terms)
        for k, v in other.terms.items():
            out[k] = out.get(k, sp.Integer(0)) - v
        return N2SuperspacePoly(self.n_vars, out)

    def scale(self, s: sp.Expr) -> N2SuperspacePoly:
        sv = sp.sympify(s)
        if sv == 0:
            return N2SuperspacePoly.zero(self.n_vars)
        return N2SuperspacePoly(self.n_vars, {k: v * sv for k, v in self.terms.items()})

    def __mul__(self, other: N2SuperspacePoly | sp.Expr) -> N2SuperspacePoly:
        if not isinstance(other, N2SuperspacePoly):
            return self.scale(other)
        out: dict[tuple[int, tuple[int, ...]], sp.Expr] = {}
        for (ma, ea), ca in self.terms.items():
            for (mb, eb), cb in other.terms.items():
                sgn = _g2_swap_sign(ma, mb)
                if sgn == 0:
                    continue
                key = (ma | mb, tuple(a + b for a, b in zip(ea, eb)))
                out[key] = out.get(key, sp.Integer(0)) + sgn * ca * cb
        return N2SuperspacePoly(self.n_vars, out)

    def __rmul__(self, scalar: sp.Expr) -> N2SuperspacePoly:
        return self.scale(scalar)

    def diff_z(self, i: int) -> N2SuperspacePoly:
        out: dict[tuple[int, tuple[int, ...]], sp.Expr] = {}
        for (mask, exps), coeff in self.terms.items():
            p = exps[i]
            if p == 0:
                continue
            ne = list(exps)
            ne[i] = p - 1
            out[(mask, tuple(ne))] = out.get((mask, tuple(ne)), sp.Integer(0)) + coeff * p
        return N2SuperspacePoly(self.n_vars, out)

    def kappa_swap(self, i: int, j: int) -> N2SuperspacePoly:
        """Apply Grassmann exchange operator kappa_{ij}: (phi_i, theta_i) <-> (phi_j, theta_j)."""
        if i == j:
            return self
        bit_map = list(range(2 * self.n_vars))
        bit_map[2 * i], bit_map[2 * j] = bit_map[2 * j], bit_map[2 * i]
        bit_map[2 * i + 1], bit_map[2 * j + 1] = bit_map[2 * j + 1], bit_map[2 * i + 1]
        out: dict[tuple[int, tuple[int, ...]], sp.Expr] = {}
        for (mask, exps), coeff in self.terms.items():
            mapped = [bit_map[b] for b in range(2 * self.n_vars) if (mask & (1 << b))]
            inv = inversion_count(mapped)
            sgn = -1 if (inv & 1) else 1
            new_mask = 0
            for b in mapped:
                new_mask |= 1 << b
            key = (new_mask, exps)
            out[key] = out.get(key, sp.Integer(0)) + sgn * coeff
        return N2SuperspacePoly(self.n_vars, out)

    def div_by_zi_minus_zj(self, i: int, j: int) -> N2SuperspacePoly:
        zi, zj = sp.symbols("_zi _zj")
        groups: dict[tuple[int, tuple[int, ...]], sp.Expr] = {}
        for (mask, exps), coeff in self.terms.items():
            other = tuple(exps[k] for k in range(self.n_vars) if k not in (i, j))
            key = (mask, other)
            groups[key] = groups.get(key, sp.Integer(0)) + coeff * (zi ** exps[i]) * (zj ** exps[j])
        out: dict[tuple[int, tuple[int, ...]], sp.Expr] = {}
        for (mask, other), poly_ij in groups.items():
            q, r = sp.div(sp.expand(poly_ij), zi - zj, zi, zj)
            if sp.simplify(r) != 0:
                raise ValueError(f"Not divisible by (z_{i} - z_{j}): remainder {r}")
            for (ei, ej), c in sp.Poly(q, zi, zj).terms():
                exps = []
                idx = 0
                for k in range(self.n_vars):
                    if k == i:
                        exps.append(ei)
                    elif k == j:
                        exps.append(ej)
                    else:
                        exps.append(other[idx])
                        idx += 1
                key = (mask, tuple(exps))
                out[key] = out.get(key, sp.Integer(0)) + c
        return N2SuperspacePoly(self.n_vars, out)


def n2_monomial_poly(spart: N2Superpartition, n_vars: int) -> N2SuperspacePoly:
    """Expand m_Lambda in (z_0,...,z_{N-1}; phi_0,...,phi_{N-1}; theta_0,...,theta_{N-1})."""
    if len(spart) > n_vars:
        return N2SuperspacePoly.zero(n_vars)
    # Build canonical row sequence matching Maple's switch_notation + partial_monomial
    rows = spart.switched_rows()
    tagged: list[tuple[int, str, int]] = []
    ferm_idx = 0
    for val, kind in rows:
        if kind in ("T", "C"):
            tagged.append((val, kind, ferm_idx))
            ferm_idx += 1
        else:
            tagged.append((val, kind, -1))
    tagged += [(0, "", -1)] * (n_vars - len(tagged))

    terms: dict[tuple[int, tuple[int, ...]], sp.Expr] = {}
    for perm in multiset_permutations(tagged):
        ferm_order = [fid for _, kind, fid in perm if kind in ("T", "C")]
        inv = inversion_count(ferm_order)
        sgn = -1 if (inv & 1) else 1
        mask = 0
        exps: list[int] = []
        for idx, (val, kind, _) in enumerate(perm):
            if kind == "TC":
                mask |= (1 << (2 * idx)) | (1 << (2 * idx + 1))
            elif kind == "T":
                mask |= 1 << (2 * idx)
            elif kind == "C":
                mask |= 1 << (2 * idx + 1)
            exps.append(val)
        key = (mask, tuple(exps))
        terms[key] = terms.get(key, sp.Integer(0)) + sp.Integer(sgn)
    return N2SuperspacePoly(n_vars, terms)


def n2_scms_hamiltonian(poly: N2SuperspacePoly, alpha: sp.Expr = ALPHA) -> N2SuperspacePoly:
    """Apply the N=2 supersymmetric Calogero-Sutherland Hamiltonian Hpoly (lib/CMS.mpl, beta = 1/alpha):

    H = sum_i (z_i d_{z_i})^2
        + (1/alpha) sum_{i<j} [ ((z_i+z_j)/(z_i-z_j)) (z_i d_{z_i} - z_j d_{z_j})
                                - (2 z_i z_j / (z_i - z_j)^2) (1 - kappa_{ij}) ].
    """
    N = poly.n_vars
    beta = 1 / alpha
    zs = [N2SuperspacePoly.z(N, k) for k in range(N)]

    term1 = N2SuperspacePoly.zero(N)
    for i in range(N):
        zd = zs[i] * poly.diff_z(i)
        term1 = term1 + zs[i] * zd.diff_z(i)

    term23 = N2SuperspacePoly.zero(N)
    for i in range(N):
        for j in range(i + 1, N):
            # Combine bosonic + Grassmann exchange poles before dividing by (z_i - z_j)^2:
            # [ (z_i - z_j)(z_i + z_j)(z_i d_{z_i} - z_j d_{z_j}) - 2 z_i z_j (1 - kappa_{ij}) ] / (z_i - z_j)^2
            diff_zd = zs[i] * poly.diff_z(i) - zs[j] * poly.diff_z(j)
            num_bos = (zs[i] - zs[j]) * (zs[i] + zs[j]) * diff_zd
            num_ferm = sp.Integer(2) * zs[i] * zs[j] * (poly - poly.kappa_swap(i, j))
            term23 = term23 + (num_bos - num_ferm).div_by_zi_minus_zj(i, j).div_by_zi_minus_zj(i, j)

    return term1 + beta * term23


# --- Loader for Precomputed Maple Jacks/*.txt Tables ---

_MAPLE_SPART_RE = re.compile(r"([Pm])(\[\[.*?\]\])")


def _parse_spart_token(bracketed: str) -> N2Superpartition:
    parts = ast.literal_eval(f"[{bracketed}]")
    return N2Superpartition(*parts)


def load_maple_jacks(filepath: str | Path) -> dict[N2Superpartition, dict[N2Superpartition, sp.Expr]]:
    """Parse a precomputed Maple file ``Jacks_<n>_<mbar>_<mubar>_<mbarbar>.txt`` into SymPy dicts."""
    text = Path(filepath).read_text(encoding="utf-8")
    result: dict[N2Superpartition, dict[N2Superpartition, sp.Expr]] = {}
    term_re = re.compile(r"m\[(\[[^\]]*\],\[[^\]]*\],\[[^\]]*\],\[[^\]]*\])\]")
    local_ns = {"alpha": ALPHA}

    for stmt in text.split(";"):
        stmt = stmt.strip()
        if not stmt or ":=" not in stmt:
            continue
        lhs, rhs = stmt.split(":=", 1)
        m_lhs = re.match(r"^P\[(.*)\]$", lhs.strip())
        if not m_lhs:
            continue
        key_spart = _parse_spart_token(m_lhs.group(1))
        rhs = rhs.strip()

        # Each term in Maple's Jacks_*.txt has the form: [+/-][coeff*]m[[...]]
        monomial_dict: dict[N2Superpartition, sp.Expr] = {}
        pos = 0
        for match in term_re.finditer(rhs):
            prefix = rhs[pos : match.start()].strip()
            sp_obj = _parse_spart_token(match.group(1))
            if prefix in ("", "+"):
                coeff_expr = sp.Integer(1)
            elif prefix == "-":
                coeff_expr = sp.Integer(-1)
            else:
                # Strip trailing '*' and optional leading '+'
                if prefix.endswith("*"):
                    prefix = prefix[:-1].strip()
                coeff_expr = sp.sympify(prefix.replace("^", "**"), locals=local_ns)
            monomial_dict[sp_obj] = monomial_dict.get(sp_obj, sp.Integer(0)) + coeff_expr
            pos = match.end()
        result[key_spart] = {k: sp.cancel(v) for k, v in monomial_dict.items() if v != 0}
    return result
