"""Ring of N=1 symmetric superfunctions: classical, Jack, Macdonald, and super-Schur bases.

Supports exact symbolic arithmetic over Q(q, t, alpha) via SymPy, with automatic
basis conversion, scalar products, automorphisms (omega, omega_alpha, omega_qt, rho_qt),
evaluation/specialization formulas, and expansion in explicit superspace variables.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from math import factorial
from typing import Mapping

import sympy as sp
from sympy.utilities.iterables import multiset_permutations

from .superpartition import (
    Superpartition,
    inversion_count,
    partition_cells,
    superpartitions,
)
from .superspace import SuperspacePoly, monomial_poly

ALPHA, Q, T = sp.symbols("alpha q t")

VALID_BASES = (
    "m",
    "p",
    "e",
    "h",
    "g_alpha",
    "g_qt",
    "P_alpha",
    "P_qt",
    "s",
    "sbar",
    "s*",
    "sbar*",
)
MULTIPLICATIVE_BASES = {"p", "e", "h", "g_alpha", "g_qt"}


def _switch_notation(spart: Superpartition, tag: str, add_zeros: int = 0) -> tuple[tuple[int, str, tuple], ...]:
    ferms = [(v, "circle", (tag, idx)) for idx, v in enumerate(spart.fermionic)]
    boss = [(v, "box", (tag,)) for v in spart.bosonic]
    if add_zeros > 0:
        boss += [(0, "box", ("",)) for _ in range(add_zeros)]
    items = ferms + boss
    items.sort(reverse=True)
    return tuple(items)


def _switch_back(alt: tuple[tuple, ...]) -> Superpartition:
    f = sorted([r[0] for r in alt if r[1] == "circle"], reverse=True)
    b = sorted([r[0] for r in alt if r[1] == "box" and r[0] > 0], reverse=True)
    return Superpartition(f, b)


def _add_alt_sparts(
    alt_a: tuple[tuple[int, str, tuple], ...],
    alt_b: tuple[tuple[int, str, tuple], ...],
) -> tuple[tuple[int, str, tuple, tuple], ...] | None:
    out: list[tuple[int, str, tuple, tuple]] = []
    for pa, pb in zip(alt_a, alt_b):
        val = pa[0] + pb[0]
        if pa[1] == "box" and pb[1] == "box":
            kind = "box"
        elif pa[1] == "circle" and pb[1] == "circle":
            return None
        else:
            kind = "circle"
        summand_sig = (pa[0], pa[1], pb[0], pb[1])
        out.append((val, kind, summand_sig, (pa[2], pb[2])))
    out.sort(reverse=True)
    ferm_vals = [x[0] for x in out if x[1] == "circle"]
    if len(ferm_vals) != len(set(ferm_vals)):
        return None
    cleaned = [x for x in out if not (x[0] == 0 and x[1] == "box")]
    return tuple(cleaned)


def _prod_coeff(alt_spart: tuple[tuple[int, str, tuple, tuple], ...]) -> int:
    # Sign from Grassmann circle reordering (Appendix B of arXiv:1511.05002)
    circ_indices = [tag for _, _, _, pair in alt_spart for tag in pair if len(tag) == 2]
    nb_a = sum(1 for tag in circ_indices if tag[0] == "a")
    perm = [tag[1] if tag[0] == "a" else tag[1] + nb_a for tag in circ_indices]
    sign = -1 if (inversion_count(perm) & 1) else 1

    # Multiplicity from distinct permutations of rows sharing (val, kind),
    # distinguished by exact summand decomposition (val_a, kind_a, val_b, kind_b)
    grouped: dict[tuple[int, str], list] = {}
    for row in alt_spart:
        grouped.setdefault((row[0], row[1]), []).append(row[2])
    mult = 1
    for sigs in grouped.values():
        counts = Counter(sigs)
        m_val = factorial(len(sigs))
        for c in counts.values():
            m_val //= factorial(c)
        mult *= m_val
    return sign * mult


def _py_monomial_product_on_basis(left: Superpartition, right: Superpartition) -> dict[Superpartition, sp.Expr]:
    """Pure-Python reference product m_left * m_right expanded in the monomial basis."""
    if len(left) == 0:
        return {right: sp.Integer(1)}
    if len(right) == 0:
        return {left: sp.Integer(1)}
    alt_a = _switch_notation(left, "a", len(right))
    alt_b = _switch_notation(right, "b", len(left))
    seen: set[tuple[tuple[int, str, tuple, tuple], ...]] = set()
    for perm_b in multiset_permutations(list(alt_b)):
        added = _add_alt_sparts(alt_a, tuple(perm_b))
        if added is not None:
            seen.add(added)
    res: dict[Superpartition, sp.Expr] = {}
    for alt in seen:
        c = _prod_coeff(alt)
        if c == 0:
            continue
        spart = _switch_back(alt)
        res[spart] = res.get(spart, sp.Integer(0)) + sp.Integer(c)
    return {k: v for k, v in res.items() if v != 0}


@lru_cache(maxsize=4096)
def monomial_product_on_basis(left: Superpartition, right: Superpartition) -> dict[Superpartition, sp.Expr]:
    """Exact product m_left * m_right expanded in the monomial basis (C++20 accelerated)."""
    from .._native_bridge import HAS_NATIVE, n1_monomial_product

    if HAS_NATIVE:
        raw = n1_monomial_product(left.fermionic, left.bosonic, right.fermionic, right.bosonic)
        return {Superpartition(f, b): sp.Integer(c) for (f, b), c in raw.items()}
    return _py_monomial_product_on_basis(left, right)


def _mul_monomial_dicts(
    d1: Mapping[Superpartition, sp.Expr],
    d2: Mapping[Superpartition, sp.Expr],
) -> dict[Superpartition, sp.Expr]:
    out: dict[Superpartition, sp.Expr] = {}
    for sp1, c1 in d1.items():
        for sp2, c2 in d2.items():
            for sp3, c3 in monomial_product_on_basis(sp1, sp2).items():
                out[sp3] = out.get(sp3, sp.Integer(0)) + c1 * c2 * c3
    return {k: sp.cancel(v) for k, v in out.items() if sp.cancel(v) != 0}


def _mul_multiplicative_dicts(
    d1: Mapping[Superpartition, sp.Expr],
    d2: Mapping[Superpartition, sp.Expr],
) -> dict[Superpartition, sp.Expr]:
    out: dict[Superpartition, sp.Expr] = {}
    for sp1, c1 in d1.items():
        for sp2, c2 in d2.items():
            sgn, sp3 = sp1.multiply_multiplicative(sp2)
            if sgn == 0:
                continue
            out[sp3] = out.get(sp3, sp.Integer(0)) + sgn * c1 * c2
    return {k: sp.cancel(v) for k, v in out.items() if sp.cancel(v) != 0}


# --- Basis transition tables (cached per sector) ---


def _py_mul_monomial_dicts(
    d1: Mapping[Superpartition, sp.Expr],
    d2: Mapping[Superpartition, sp.Expr],
) -> dict[Superpartition, sp.Expr]:
    out: dict[Superpartition, sp.Expr] = {}
    for sp1, c1 in d1.items():
        for sp2, c2 in d2.items():
            for sp3, c3 in _py_monomial_product_on_basis(sp1, sp2).items():
                out[sp3] = out.get(sp3, sp.Integer(0)) + c1 * c2 * c3
    return {k: sp.cancel(v) for k, v in out.items() if sp.cancel(v) != 0}


def _py_p_to_m_on_basis(spart: Superpartition) -> dict[Superpartition, sp.Expr]:
    if len(spart) == 0:
        return {Superpartition((), ()): sp.Integer(1)}
    acc: dict[Superpartition, sp.Expr] = {Superpartition((), ()): sp.Integer(1)}
    for k in spart.fermionic:
        acc = _py_mul_monomial_dicts(acc, {Superpartition((k,), ()): sp.Integer(1)})
    for k in spart.bosonic:
        acc = _py_mul_monomial_dicts(acc, {Superpartition((), (k,)): sp.Integer(1)})
    return acc


@lru_cache(maxsize=2048)
def _p_to_m_on_basis(spart: Superpartition) -> dict[Superpartition, sp.Expr]:
    from .._native_bridge import HAS_NATIVE, n1_p_to_m

    if HAS_NATIVE:
        return {Superpartition(f, b): sp.Integer(c) for (f, b), c in n1_p_to_m(spart.fermionic, spart.bosonic).items()}
    return _py_p_to_m_on_basis(spart)


def _py_e_to_m_on_basis(spart: Superpartition) -> dict[Superpartition, sp.Expr]:
    if len(spart) == 0:
        return {Superpartition((), ()): sp.Integer(1)}
    acc: dict[Superpartition, sp.Expr] = {Superpartition((), ()): sp.Integer(1)}
    for k in spart.fermionic:
        acc = _py_mul_monomial_dicts(acc, {Superpartition((0,), (1,) * k): sp.Integer(1)})
    for k in spart.bosonic:
        acc = _py_mul_monomial_dicts(acc, {Superpartition((), (1,) * k): sp.Integer(1)})
    return acc


@lru_cache(maxsize=2048)
def _e_to_m_on_basis(spart: Superpartition) -> dict[Superpartition, sp.Expr]:
    from .._native_bridge import HAS_NATIVE, n1_e_to_m

    if HAS_NATIVE:
        return {Superpartition(f, b): sp.Integer(c) for (f, b), c in n1_e_to_m(spart.fermionic, spart.bosonic).items()}
    return _py_e_to_m_on_basis(spart)


def _py_h_to_m_on_basis(spart: Superpartition) -> dict[Superpartition, sp.Expr]:
    if len(spart) == 0:
        return {Superpartition((), ()): sp.Integer(1)}
    acc: dict[Superpartition, sp.Expr] = {Superpartition((), ()): sp.Integer(1)}
    for k in spart.fermionic:
        h_tilde_k = {sp_i: sp.Integer(sp_i.fermionic[0] + 1) for sp_i in superpartitions(k, 1)}
        acc = _py_mul_monomial_dicts(acc, h_tilde_k)
    for k in spart.bosonic:
        h_k = {sp_i: sp.Integer(1) for sp_i in superpartitions(k, 0)}
        acc = _py_mul_monomial_dicts(acc, h_k)
    return acc


@lru_cache(maxsize=2048)
def _h_to_m_on_basis(spart: Superpartition) -> dict[Superpartition, sp.Expr]:
    from .._native_bridge import HAS_NATIVE, n1_h_to_m

    if HAS_NATIVE:
        return {Superpartition(f, b): sp.Integer(c) for (f, b), c in n1_h_to_m(spart.fermionic, spart.bosonic).items()}
    return _py_h_to_m_on_basis(spart)


@lru_cache(maxsize=2048)
def _g_alpha_to_p_on_basis(spart: Superpartition) -> dict[Superpartition, sp.Expr]:
    if len(spart) == 0:
        return {Superpartition((), ()): sp.Integer(1)}
    acc: dict[Superpartition, sp.Expr] = {Superpartition((), ()): sp.Integer(1)}
    for k in spart.fermionic:
        g_tilde = {sp_i: sp.cancel(1 / sp_i.z_lambda_alpha(ALPHA)) for sp_i in superpartitions(k, 1)}
        acc = _mul_multiplicative_dicts(acc, g_tilde)
    for k in spart.bosonic:
        g_k = {sp_i: sp.cancel(1 / sp_i.z_lambda_alpha(ALPHA)) for sp_i in superpartitions(k, 0)}
        acc = _mul_multiplicative_dicts(acc, g_k)
    return acc


@lru_cache(maxsize=2048)
def _g_qt_to_p_on_basis(spart: Superpartition) -> dict[Superpartition, sp.Expr]:
    if len(spart) == 0:
        return {Superpartition((), ()): sp.Integer(1)}
    acc: dict[Superpartition, sp.Expr] = {Superpartition((), ()): sp.Integer(1)}
    for k in spart.fermionic:
        g_tilde = {sp_i: sp.cancel(1 / sp_i.z_lambda_qt(Q, T)) for sp_i in superpartitions(k, 1)}
        acc = _mul_multiplicative_dicts(acc, g_tilde)
    for k in spart.bosonic:
        g_k = {sp_i: sp.cancel(1 / sp_i.z_lambda_qt(Q, T)) for sp_i in superpartitions(k, 0)}
        acc = _mul_multiplicative_dicts(acc, g_k)
    m = spart.fermionic_degree
    sign = (-1) ** ((m * (m - 1)) // 2)
    return {k: sp.cancel(sign * v) for k, v in acc.items()}


def _sector_matrix_invert(
    sparts: tuple[Superpartition, ...],
    forward_fn,
) -> tuple[dict[Superpartition, dict[Superpartition, sp.Expr]], dict[Superpartition, dict[Superpartition, sp.Expr]]]:
    """Compute forward and inverse transition dicts over a sector."""
    n = len(sparts)
    idx = {s: i for i, s in enumerate(sparts)}
    mat = sp.zeros(n, n)
    fwd: dict[Superpartition, dict[Superpartition, sp.Expr]] = {}
    for r, s in enumerate(sparts):
        d = forward_fn(s)
        fwd[s] = d
        for t, c in d.items():
            mat[r, idx[t]] = c
    inv_mat = mat.to_DM().to_field().inv().to_Matrix()
    inv: dict[Superpartition, dict[Superpartition, sp.Expr]] = {}
    for r, s in enumerate(sparts):
        row_d: dict[Superpartition, sp.Expr] = {}
        for c_idx, t in enumerate(sparts):
            val = sp.cancel(inv_mat[r, c_idx])
            if val != 0:
                row_d[t] = val
        inv[s] = row_d
    return fwd, inv


def _convert_sector_pair(pair, conv):
    fwd, inv = pair
    return (
        {s: {t: conv(c) for t, c in row.items()} for s, row in fwd.items()},
        {s: {t: conv(c) for t, c in row.items()} for s, row in inv.items()},
    )


@lru_cache(maxsize=128)
def _p_m_sector(n: int, m: int):
    from .flint_engine import flint_p_m_sector, fmpq_to_sympy

    return _convert_sector_pair(flint_p_m_sector(n, m), fmpq_to_sympy)


@lru_cache(maxsize=128)
def _e_m_sector(n: int, m: int):
    from .flint_engine import flint_e_m_sector, fmpq_to_sympy

    return _convert_sector_pair(flint_e_m_sector(n, m), fmpq_to_sympy)


@lru_cache(maxsize=128)
def _h_m_sector(n: int, m: int):
    from .flint_engine import flint_h_m_sector, fmpq_to_sympy

    return _convert_sector_pair(flint_h_m_sector(n, m), fmpq_to_sympy)


@lru_cache(maxsize=128)
def _galpha_p_sector(n: int, m: int):
    from .flint_engine import flint_alpha_to_sympy, flint_g_alpha_p_sector

    return _convert_sector_pair(flint_g_alpha_p_sector(n, m), flint_alpha_to_sympy)


@lru_cache(maxsize=128)
def _gqt_p_sector(n: int, m: int):
    from .flint_engine import flint_g_qt_p_sector, flint_qt_to_sympy

    return _convert_sector_pair(flint_g_qt_p_sector(n, m), flint_qt_to_sympy)


def _m_dict_to_p_dict(d: Mapping[Superpartition, sp.Expr]) -> dict[Superpartition, sp.Expr]:
    out: dict[Superpartition, sp.Expr] = {}
    for sp_k, c in d.items():
        _, m_to_p = _p_m_sector(*sp_k.sector)
        for sp_t, tc in m_to_p[sp_k].items():
            out[sp_t] = out.get(sp_t, sp.Integer(0)) + c * tc
    return {k: sp.cancel(v) for k, v in out.items() if sp.cancel(v) != 0}


def _p_scalar_from_m(
    d1: Mapping[Superpartition, sp.Expr],
    d2: Mapping[Superpartition, sp.Expr],
    zee_fn,
) -> sp.Expr:
    p1 = _m_dict_to_p_dict(d1)
    p2 = _m_dict_to_p_dict(d2)
    total = sp.Integer(0)
    for k in set(p1.keys()) & set(p2.keys()):
        total += p1[k] * p2[k] * zee_fn(k)
    return sp.cancel(total)


def _gram_schmidt_sector(n: int, m: int, zee_fn) -> dict[Superpartition, dict[Superpartition, sp.Expr]]:
    """Upper-triangular Gram-Schmidt in dominance order on the monomial basis."""
    sparts = list(superpartitions(n, m))
    # Sort from smallest to largest in dominance so each P_Lambda = m_Lambda + sum_{Omega < Lambda} c m_Omega
    sparts.reverse()
    basis_in_m: list[dict[Superpartition, sp.Expr]] = []
    basis_in_p: list[dict[Superpartition, sp.Expr]] = []
    basis_norms: list[sp.Expr] = []
    result: dict[Superpartition, dict[Superpartition, sp.Expr]] = {}

    for sp_i in sparts:
        cur_m: dict[Superpartition, sp.Expr] = {sp_i: sp.Integer(1)}
        cur_p = _m_dict_to_p_dict(cur_m)
        for prev_m, prev_p, prev_norm in zip(basis_in_m, basis_in_p, basis_norms):
            ip = sp.Integer(0)
            for k in set(cur_p.keys()) & set(prev_p.keys()):
                ip += cur_p[k] * prev_p[k] * zee_fn(k)
            ip = sp.cancel(ip)
            if ip == 0:
                continue
            coeff = sp.cancel(ip / prev_norm)
            for mk, mv in prev_m.items():
                cur_m[mk] = sp.cancel(cur_m.get(mk, sp.Integer(0)) - coeff * mv)
            for pk, pv in prev_p.items():
                cur_p[pk] = sp.cancel(cur_p.get(pk, sp.Integer(0)) - coeff * pv)
        cur_m = {k: sp.cancel(v) for k, v in cur_m.items() if sp.cancel(v) != 0}
        cur_p = {k: sp.cancel(v) for k, v in cur_p.items() if sp.cancel(v) != 0}
        norm = sp.cancel(sum(pv * pv * zee_fn(pk) for pk, pv in cur_p.items()))
        basis_in_m.append(cur_m)
        basis_in_p.append(cur_p)
        basis_norms.append(norm)
        result[sp_i] = cur_m
    return result


@lru_cache(maxsize=64)
def _sympy_jack_m_sector(n: int, m: int):
    """Pure-SymPy reference Jack Gram-Schmidt (retained for cross-verification)."""
    fwd = _gram_schmidt_sector(n, m, lambda sp_k: sp_k.z_lambda_alpha(ALPHA))
    _, inv = _sector_matrix_invert(superpartitions(n, m), lambda sp_k: fwd[sp_k])
    return fwd, inv


@lru_cache(maxsize=64)
def _sympy_macdonald_m_sector(n: int, m: int):
    """Pure-SymPy reference Macdonald Gram-Schmidt (retained for cross-verification)."""
    fwd = _gram_schmidt_sector(n, m, lambda sp_k: sp_k.z_lambda_qt(Q, T))
    _, inv = _sector_matrix_invert(superpartitions(n, m), lambda sp_k: fwd[sp_k])
    return fwd, inv


@lru_cache(maxsize=64)
def _jack_m_sector(n: int, m: int):
    """Jack P^{(alpha)}_Lambda <-> m_Lambda transitions (FLINT accelerated)."""
    from .flint_engine import flint_jack_sector

    return flint_jack_sector(n, m, as_sympy=True)


@lru_cache(maxsize=64)
def _macdonald_m_sector(n: int, m: int):
    """Macdonald P^{(q,t)}_Lambda <-> m_Lambda transitions (FLINT accelerated)."""
    from .flint_engine import flint_macdonald_sector

    return flint_macdonald_sector(n, m, as_sympy=True)


def _schur_limit(coeff: sp.Expr, target) -> sp.Expr:
    subbed = sp.cancel(coeff.subs(Q, T))
    return sp.cancel(sp.limit(subbed, T, target))


@lru_cache(maxsize=64)
def _sympy_schur_m_sector(n: int, m: int):
    """Pure-SymPy Macdonald-limit reference for Type I super-Schurs s_Lambda."""
    mac_fwd, _ = _sympy_macdonald_m_sector(n, m)
    fwd = {
        sp_k: {mk: v for mk, mv in md.items() if (v := _schur_limit(mv, 0)) != 0}
        for sp_k, md in mac_fwd.items()
    }
    _, inv = _sector_matrix_invert(superpartitions(n, m), lambda sp_k: fwd[sp_k])
    return fwd, inv


@lru_cache(maxsize=64)
def _sympy_schurbar_m_sector(n: int, m: int):
    """Pure-SymPy Macdonald-limit reference for Type II super-Schurs sbar_Lambda."""
    mac_fwd, _ = _sympy_macdonald_m_sector(n, m)
    fwd = {
        sp_k: {mk: v for mk, mv in md.items() if (v := _schur_limit(mv, sp.oo)) != 0}
        for sp_k, md in mac_fwd.items()
    }
    _, inv = _sector_matrix_invert(superpartitions(n, m), lambda sp_k: fwd[sp_k])
    return fwd, inv


@lru_cache(maxsize=64)
def _schur_m_sector(n: int, m: int):
    """Type I super-Schur s_Lambda <-> m_Lambda transitions (Direct Pieri / FLINT)."""
    from .pieri import pieri_schur_m_sector

    return pieri_schur_m_sector("s", n, m, as_sympy=True)


@lru_cache(maxsize=64)
def _schurbar_m_sector(n: int, m: int):
    """Type II super-Schur sbar_Lambda <-> m_Lambda transitions (Direct Pieri / FLINT)."""
    from .pieri import pieri_schur_m_sector

    return pieri_schur_m_sector("sbar", n, m, as_sympy=True)


def _omega_on_p_dict(p_dict: Mapping[Superpartition, sp.Expr]) -> dict[Superpartition, sp.Expr]:
    return {
        sp_k: sp.cancel(((-1) ** (sp_k.bosonic_degree + len(sp_k.bosonic))) * c)
        for sp_k, c in p_dict.items()
        if c != 0
    }


def _omega_on_m_dict(m_dict: Mapping[Superpartition, sp.Expr]) -> dict[Superpartition, sp.Expr]:
    p_d = _m_dict_to_p_dict(m_dict)
    om_p = _omega_on_p_dict(p_d)
    out: dict[Superpartition, sp.Expr] = {}
    for sp_k, c in om_p.items():
        p_to_m, _ = _p_m_sector(*sp_k.sector)
        for mk, mc in p_to_m[sp_k].items():
            out[mk] = out.get(mk, sp.Integer(0)) + c * mc
    return {k: sp.cancel(v) for k, v in out.items() if sp.cancel(v) != 0}


@lru_cache(maxsize=64)
def _sympy_schurstar_m_sector(n: int, m: int):
    """Pure-SymPy omega-duality reference for s^*_Lambda."""
    sbar_fwd, _ = _sympy_schurbar_m_sector(n, m)
    sign = (-1) ** ((m * (m - 1)) // 2)
    fwd: dict[Superpartition, dict[Superpartition, sp.Expr]] = {}
    for sp_k in superpartitions(n, m):
        om = _omega_on_m_dict(sbar_fwd[sp_k.conjugate()])
        fwd[sp_k] = {mk: sp.cancel(sign * mv) for mk, mv in om.items() if mv != 0}
    _, inv = _sector_matrix_invert(superpartitions(n, m), lambda sp_k: fwd[sp_k])
    return fwd, inv


@lru_cache(maxsize=64)
def _sympy_schurbarstar_m_sector(n: int, m: int):
    """Pure-SymPy omega-duality reference for sbar^*_Lambda."""
    s_fwd, _ = _sympy_schur_m_sector(n, m)
    sign = (-1) ** ((m * (m - 1)) // 2)
    fwd: dict[Superpartition, dict[Superpartition, sp.Expr]] = {}
    for sp_k in superpartitions(n, m):
        om = _omega_on_m_dict(s_fwd[sp_k.conjugate()])
        fwd[sp_k] = {mk: sp.cancel(sign * mv) for mk, mv in om.items() if mv != 0}
    _, inv = _sector_matrix_invert(superpartitions(n, m), lambda sp_k: fwd[sp_k])
    return fwd, inv


@lru_cache(maxsize=64)
def _schurstar_m_sector(n: int, m: int):
    """Dual Type I super-Schur s^*_Lambda <-> m_Lambda transitions (Direct Pieri / FLINT)."""
    from .pieri import pieri_schur_m_sector

    return pieri_schur_m_sector("s*", n, m, as_sympy=True)


@lru_cache(maxsize=64)
def _schurbarstar_m_sector(n: int, m: int):
    """Dual Type II super-Schur sbar^*_Lambda <-> m_Lambda transitions (Direct Pieri / FLINT)."""
    from .pieri import pieri_schur_m_sector

    return pieri_schur_m_sector("sbar*", n, m, as_sympy=True)


def _basis_to_m_dict(basis: str, terms: Mapping[Superpartition, sp.Expr]) -> dict[Superpartition, sp.Expr]:
    if basis == "m":
        return dict(terms)
    if basis in ("g_alpha", "g_qt"):
        # Convert first to p, then to m
        p_out: dict[Superpartition, sp.Expr] = {}
        for sp_k, c in terms.items():
            fwd, _ = _galpha_p_sector(*sp_k.sector) if basis == "g_alpha" else _gqt_p_sector(*sp_k.sector)
            for pk, pc in fwd[sp_k].items():
                p_out[pk] = p_out.get(pk, sp.Integer(0)) + c * pc
        return _basis_to_m_dict("p", {k: sp.cancel(v) for k, v in p_out.items() if sp.cancel(v) != 0})

    sector_map = {
        "p": _p_m_sector,
        "e": _e_m_sector,
        "h": _h_m_sector,
        "P_alpha": _jack_m_sector,
        "P_qt": _macdonald_m_sector,
        "s": _schur_m_sector,
        "sbar": _schurbar_m_sector,
        "s*": _schurstar_m_sector,
        "sbar*": _schurbarstar_m_sector,
    }
    fn = sector_map[basis]
    out: dict[Superpartition, sp.Expr] = {}
    for sp_k, c in terms.items():
        fwd, _ = fn(*sp_k.sector)
        for mk, mc in fwd[sp_k].items():
            out[mk] = out.get(mk, sp.Integer(0)) + c * mc
    return {k: sp.cancel(v) for k, v in out.items() if sp.cancel(v) != 0}


def _m_dict_to_basis_dict(target_basis: str, m_terms: Mapping[Superpartition, sp.Expr]) -> dict[Superpartition, sp.Expr]:
    if target_basis == "m":
        return dict(m_terms)
    if target_basis in ("g_alpha", "g_qt"):
        p_terms = _m_dict_to_p_dict(m_terms)
        out: dict[Superpartition, sp.Expr] = {}
        for sp_k, c in p_terms.items():
            _, inv = _galpha_p_sector(*sp_k.sector) if target_basis == "g_alpha" else _gqt_p_sector(*sp_k.sector)
            for gk, gc in inv[sp_k].items():
                out[gk] = out.get(gk, sp.Integer(0)) + c * gc
        return {k: sp.cancel(v) for k, v in out.items() if sp.cancel(v) != 0}

    sector_map = {
        "p": _p_m_sector,
        "e": _e_m_sector,
        "h": _h_m_sector,
        "P_alpha": _jack_m_sector,
        "P_qt": _macdonald_m_sector,
        "s": _schur_m_sector,
        "sbar": _schurbar_m_sector,
        "s*": _schurstar_m_sector,
        "sbar*": _schurbarstar_m_sector,
    }
    fn = sector_map[target_basis]
    out: dict[Superpartition, sp.Expr] = {}
    for sp_k, c in m_terms.items():
        _, inv = fn(*sp_k.sector)
        for tk, tc in inv[sp_k].items():
            out[tk] = out.get(tk, sp.Integer(0)) + c * tc
    return {k: sp.cancel(v) for k, v in out.items() if sp.cancel(v) != 0}


# --- Closed-form combinatorial formulas ---


def jack_norm(spart: Superpartition, alpha: sp.Expr = ALPHA) -> sp.Expr:
    """Exact norm <P^{(alpha)}_Lambda, P^{(alpha)}_Lambda>_alpha (arXiv:1104.3260 / arXiv:1903.07777)."""
    m = spart.fermionic_degree
    sign = (-1) ** ((m * (m - 1)) // 2)
    prod_val = sp.Integer(sign) * (alpha**m)
    for i, j in spart.bosonic_cells():
        prod_val *= spart.upper_hook(i, j, alpha) / spart.lower_hook(i, j, alpha)
    return sp.factor(prod_val)


def jack_evaluation(spart: Superpartition, n_vars: int, alpha: sp.Expr = ALPHA) -> sp.Expr:
    """Exact evaluation formula for P^{(alpha)}_Lambda at x=(1,...,1) after projecting theta_1...theta_m / Delta_m."""
    v_lambda = sp.Integer(1)
    for i, j in spart.bosonic_cells():
        v_lambda *= spart.lower_hook(i, j, alpha)
    m = spart.fermionic_degree
    stair = tuple(range(m, 0, -1))
    stair_cells = set(partition_cells(stair))
    cs_cells = partition_cells(spart.circle_star())
    num = sp.Integer(1)
    for i, j in cs_cells:
        if (i, j) not in stair_cells:
            num *= n_vars - (i - 1) + alpha * (j - 1)
    return sp.factor(num / v_lambda)


def macdonald_norm(spart: Superpartition, q: sp.Expr = Q, t: sp.Expr = T) -> sp.Expr:
    """Exact norm <P^{(q,t)}_Lambda, P^{(q,t)}_Lambda>_{q,t} (arXiv:1202.3922 / arXiv:1903.07777)."""
    from .superpartition import arm_length, leg_length

    m = spart.fermionic_degree
    star = spart.star()
    cstar = spart.circle_star()
    pref = ((-1) ** ((m * (m - 1)) // 2)) * (q ** sum(spart.fermionic))
    prod_val = pref
    for i, j in spart.bosonic_cells():
        num = 1 - (q ** (arm_length(star, i, j) + 1)) * (t ** leg_length(cstar, i, j))
        den = 1 - (q ** arm_length(cstar, i, j)) * (t ** (leg_length(star, i, j) + 1))
        prod_val *= num / den
    return sp.factor(prod_val)


@dataclass(frozen=True)
class SuperSymExpr:
    """An element of the ring of N=1 symmetric superfunctions in a chosen basis."""

    basis: str
    terms: dict[Superpartition, sp.Expr]

    def __init__(self, basis: str, terms: Mapping[Superpartition, sp.Expr] | None = None):
        if basis not in VALID_BASES:
            raise ValueError(f"Unknown basis {basis!r}; expected one of {VALID_BASES}")
        cleaned = {}
        if terms:
            for k, v in terms.items():
                cv = sp.cancel(sp.sympify(v))
                if cv != 0:
                    cleaned[k] = cv
        object.__setattr__(self, "basis", basis)
        object.__setattr__(self, "terms", cleaned)

    def to_basis(self, target_basis: str) -> SuperSymExpr:
        if target_basis == self.basis:
            return self
        m_dict = _basis_to_m_dict(self.basis, self.terms)
        return SuperSymExpr(target_basis, _m_dict_to_basis_dict(target_basis, m_dict))

    def coefficient(self, spart: Superpartition) -> sp.Expr:
        return self.terms.get(spart, sp.Integer(0))

    def is_zero(self) -> bool:
        return len(self.terms) == 0

    def subs(self, subs_map: Mapping) -> SuperSymExpr:
        return SuperSymExpr(self.basis, {k: sp.cancel(v.subs(subs_map)) for k, v in self.terms.items()})

    def factor(self) -> SuperSymExpr:
        return SuperSymExpr(self.basis, {k: sp.factor(v) for k, v in self.terms.items()})

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, SuperSymExpr):
            return False
        other_same = other.to_basis(self.basis)
        return (self - other_same).is_zero()

    def __add__(self, other: SuperSymExpr) -> SuperSymExpr:
        other_same = other.to_basis(self.basis)
        out = dict(self.terms)
        for k, v in other_same.terms.items():
            out[k] = out.get(k, sp.Integer(0)) + v
        return SuperSymExpr(self.basis, out)

    def __sub__(self, other: SuperSymExpr) -> SuperSymExpr:
        other_same = other.to_basis(self.basis)
        out = dict(self.terms)
        for k, v in other_same.terms.items():
            out[k] = out.get(k, sp.Integer(0)) - v
        return SuperSymExpr(self.basis, out)

    def __neg__(self) -> SuperSymExpr:
        return SuperSymExpr(self.basis, {k: -v for k, v in self.terms.items()})

    def __mul__(self, other: SuperSymExpr | sp.Expr) -> SuperSymExpr:
        if not isinstance(other, SuperSymExpr):
            s = sp.sympify(other)
            return SuperSymExpr(self.basis, {k: v * s for k, v in self.terms.items()})
        if self.basis in MULTIPLICATIVE_BASES:
            other_same = other.to_basis(self.basis)
            return SuperSymExpr(self.basis, _mul_multiplicative_dicts(self.terms, other_same.terms))
        m1 = _basis_to_m_dict(self.basis, self.terms)
        m2 = _basis_to_m_dict(other.basis, other.terms)
        prod_m = _mul_monomial_dicts(m1, m2)
        return SuperSymExpr("m", prod_m).to_basis(self.basis)

    def __rmul__(self, scalar: sp.Expr) -> SuperSymExpr:
        s = sp.sympify(scalar)
        return SuperSymExpr(self.basis, {k: v * s for k, v in self.terms.items()})

    def scalar_product(self, other: SuperSymExpr, mode: str = "standard") -> sp.Expr:
        """Compute <self, other> for mode in {'standard', 'alpha', 'qt'}."""
        p1 = self.to_basis("p").terms
        p2 = other.to_basis("p").terms
        total = sp.Integer(0)
        for k in set(p1.keys()) & set(p2.keys()):
            if mode == "standard":
                z = k.z_lambda()
            elif mode == "alpha":
                z = k.z_lambda_alpha(ALPHA)
            elif mode == "qt":
                z = k.z_lambda_qt(Q, T)
            else:
                raise ValueError(f"Unknown scalar product mode {mode!r}")
            total += p1[k] * p2[k] * z
        return sp.factor(sp.cancel(total))

    def omega(self) -> SuperSymExpr:
        """Standard involution hat{omega}."""
        p_self = self.to_basis("p").terms
        return SuperSymExpr("p", _omega_on_p_dict(p_self)).to_basis(self.basis)

    def omega_alpha(self, alpha: sp.Expr = ALPHA) -> SuperSymExpr:
        """Alpha-deformed automorphism hat{omega}_alpha."""
        p_self = self.to_basis("p").terms
        out = {
            sp_k: sp.cancel(c * (alpha ** len(sp_k)) * ((-1) ** (sp_k.bosonic_degree - len(sp_k.bosonic))))
            for sp_k, c in p_self.items()
        }
        return SuperSymExpr("p", out).to_basis(self.basis)

    def omega_qt(self, q: sp.Expr = Q, t: sp.Expr = T) -> SuperSymExpr:
        """(q,t)-deformed automorphism hat{omega}_{q,t}."""
        p_self = self.to_basis("p").terms
        out = {}
        for sp_k, c in p_self.items():
            fac = (q ** sum(sp_k.fermionic)) * ((-1) ** (sp_k.bosonic_degree - len(sp_k.bosonic)))
            for part in sp_k.bosonic:
                fac *= (1 - q**part) / (1 - t**part)
            out[sp_k] = sp.cancel(c * fac)
        return SuperSymExpr("p", out).to_basis(self.basis)

    def rho_qt(self, q: sp.Expr = Q, t: sp.Expr = T) -> SuperSymExpr:
        """Second Macdonald automorphism hat{rho}_{q,t} (arXiv:1903.07777)."""
        from .bernstein import rho_qt as _rho_qt

        return _rho_qt(self, q=q, t=t)

    def phi_t(self, t: sp.Expr = T) -> SuperSymExpr:
        """Plethystic automorphism phi_t sending p_r -> p_r / (1 - t^r)."""
        from .bernstein import phi_t as _phi_t

        return _phi_t(self, t=t)

    def expand_vars(self, n_vars: int) -> SuperspacePoly:
        """Expand into explicit superspace variables (x_0,...,x_{N-1}; theta_0,...,theta_{N-1})."""
        m_self = self.to_basis("m").terms
        acc = SuperspacePoly.zero(n_vars)
        for sp_k, c in m_self.items():
            acc = acc + monomial_poly(sp_k, n_vars).scale(c)
        return acc

    def __repr__(self) -> str:
        if not self.terms:
            return "0"
        parts = []
        for sp_k, c in self.terms.items():
            parts.append(f"({sp.factor(c)})*{self.basis}{sp_k}")
        return " + ".join(parts)


class BasisFactory:
    """Convenient callable / subscriptable constructor for a basis of N=1 symmetric superfunctions."""

    def __init__(self, basis: str):
        if basis not in VALID_BASES:
            raise ValueError(f"Unknown basis {basis!r}")
        self.basis = basis

    def __call__(self, arg) -> SuperSymExpr:
        if isinstance(arg, SuperSymExpr):
            return arg.to_basis(self.basis)
        if isinstance(arg, Superpartition):
            return SuperSymExpr(self.basis, {arg: sp.Integer(1)})
        if isinstance(arg, (tuple, list)) and len(arg) == 2:
            return SuperSymExpr(self.basis, {Superpartition(arg[0], arg[1]): sp.Integer(1)})
        raise TypeError(f"Cannot coerce {type(arg)} into basis {self.basis!r}")

    def __getitem__(self, key) -> SuperSymExpr:
        if isinstance(key, Superpartition):
            return self(key)
        if isinstance(key, tuple) and len(key) == 2:
            return self(Superpartition(key[0], key[1]))
        raise TypeError("Use basis[fermionic_list, bosonic_list] or basis[Superpartition]")


# Ready-to-use basis constructors
m = BasisFactory("m")
p = BasisFactory("p")
e = BasisFactory("e")
h = BasisFactory("h")
g_alpha = BasisFactory("g_alpha")
g_qt = BasisFactory("g_qt")
P_alpha = BasisFactory("P_alpha")
P_qt = BasisFactory("P_qt")
s = BasisFactory("s")
sbar = BasisFactory("sbar")
s_star = BasisFactory("s*")
sbar_star = BasisFactory("sbar*")
