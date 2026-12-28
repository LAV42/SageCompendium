"""Typed Python bridge for the compiled C++20 engine ``superpoly._native``.

Imports the compiled extension ``superpoly._native`` when available and sets
``HAS_NATIVE = True``. When the compiled binary is absent, every function
gracefully falls back to the pure-Python reference implementations in
``superpoly.n1`` and ``superpoly.n2`` (imported lazily to avoid circular
imports).
"""

from __future__ import annotations

from typing import Sequence

try:
    from . import _native as _native_mod  # type: ignore[attr-defined]

    HAS_NATIVE: bool = True
except ImportError:
    _native_mod = None
    HAS_NATIVE = False

Spart1 = tuple[tuple[int, ...], tuple[int, ...]]
Spart2 = tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...], tuple[int, ...]]
Cell = tuple[int, int]
Mode3 = tuple[int, int, int]


# ---------------------------------------------------------------------------
# Pure-Python fallback implementations (lazy imports prevent circular deps)
# ---------------------------------------------------------------------------


def _py_n1_superpartitions(n: int, m: int) -> list[Spart1]:
    from .n1.superpartition import superpartitions

    return [(sp.fermionic, sp.bosonic) for sp in superpartitions(n, m)]


def _py_n1_star(ferm: Sequence[int], bos: Sequence[int]) -> tuple[int, ...]:
    from .n1.superpartition import Superpartition

    return Superpartition(ferm, bos).star()


def _py_n1_circle_star(ferm: Sequence[int], bos: Sequence[int]) -> tuple[int, ...]:
    from .n1.superpartition import Superpartition

    return Superpartition(ferm, bos).circle_star()


def _py_n1_conjugate(ferm: Sequence[int], bos: Sequence[int]) -> Spart1:
    from .n1.superpartition import Superpartition

    c = Superpartition(ferm, bos).conjugate()
    return (c.fermionic, c.bosonic)


def _py_n1_dominance_compare(
    a_ferm: Sequence[int],
    a_bos: Sequence[int],
    b_ferm: Sequence[int],
    b_bos: Sequence[int],
) -> str:
    from .n1.superpartition import Superpartition

    return Superpartition(a_ferm, a_bos).compare_dominance(Superpartition(b_ferm, b_bos))


def _py_n1_bosonic_cells(ferm: Sequence[int], bos: Sequence[int]) -> list[Cell]:
    from .n1.superpartition import Superpartition

    return Superpartition(ferm, bos).bosonic_cells()


def _py_n1_fermionic_cells(ferm: Sequence[int], bos: Sequence[int]) -> list[Cell]:
    from .n1.superpartition import Superpartition

    return Superpartition(ferm, bos).fermionic_cells()


def _py_n1_zeta(ferm: Sequence[int], bos: Sequence[int]) -> int:
    from .n1.superpartition import Superpartition

    return Superpartition(ferm, bos).zeta()


def _py_n1_monomial_product(
    a_ferm: Sequence[int],
    a_bos: Sequence[int],
    b_ferm: Sequence[int],
    b_bos: Sequence[int],
) -> dict[Spart1, int]:
    from .n1.algebra import monomial_product_on_basis
    from .n1.superpartition import Superpartition

    res = monomial_product_on_basis(Superpartition(a_ferm, a_bos), Superpartition(b_ferm, b_bos))
    return {(k.fermionic, k.bosonic): int(v) for k, v in res.items() if int(v) != 0}


def _py_n1_p_to_m(ferm: Sequence[int], bos: Sequence[int]) -> dict[Spart1, int]:
    from .n1.algebra import _p_to_m_on_basis
    from .n1.superpartition import Superpartition

    res = _p_to_m_on_basis(Superpartition(ferm, bos))
    return {(k.fermionic, k.bosonic): int(v) for k, v in res.items() if int(v) != 0}


def _py_n1_e_to_m(ferm: Sequence[int], bos: Sequence[int]) -> dict[Spart1, int]:
    from .n1.algebra import _e_to_m_on_basis
    from .n1.superpartition import Superpartition

    res = _e_to_m_on_basis(Superpartition(ferm, bos))
    return {(k.fermionic, k.bosonic): int(v) for k, v in res.items() if int(v) != 0}


def _py_n1_h_to_m(ferm: Sequence[int], bos: Sequence[int]) -> dict[Spart1, int]:
    from .n1.algebra import _h_to_m_on_basis
    from .n1.superpartition import Superpartition

    res = _h_to_m_on_basis(Superpartition(ferm, bos))
    return {(k.fermionic, k.bosonic): int(v) for k, v in res.items() if int(v) != 0}


def _py_n1_monomial_poly_terms(
    ferm: Sequence[int],
    bos: Sequence[int],
    n_vars: int,
) -> dict[tuple[int, tuple[int, ...]], int]:
    from .n1.superpartition import Superpartition
    from .n1.superspace import monomial_poly

    poly = monomial_poly(Superpartition(ferm, bos), n_vars)
    return {k: int(v) for k, v in poly.terms.items() if int(v) != 0}


def _py_n1_is_horizontal_strip_I(
    om_ferm: Sequence[int],
    om_bos: Sequence[int],
    lam_ferm: Sequence[int],
    lam_bos: Sequence[int],
    ferm: bool = False,
) -> int:
    from .n1.superpartition import Superpartition

    omega = Superpartition(om_ferm, om_bos)
    lam = Superpartition(lam_ferm, lam_bos)
    if omega.fermionic_degree != lam.fermionic_degree + (1 if ferm else 0):
        return 0
    os_ = omega.star()
    ls_ = lam.star()
    if len(os_) < len(ls_):
        return 0
    for i in range(len(os_)):
        li = ls_[i] if i < len(ls_) else 0
        if os_[i] < li:
            return 0
        if i > 0:
            prev_l = ls_[i - 1] if (i - 1) < len(ls_) else 0
            if os_[i] > prev_l:
                return 0
    om_circles = omega.circle_cells()
    lam_circles = lam.circle_cells()
    valid_om = set(om_circles)
    rightmost = (-1, -1)
    if ferm:
        om_all = set(omega.all_cells())
        lam_all = set(lam.all_cells())
        if not lam_all.issubset(om_all):
            return 0
        skew_cs = om_all - lam_all
        cols = [c[1] for c in skew_cs]
        if len(cols) != len(set(cols)):
            return 0
        rightmost = max(skew_cs, key=lambda c: c[1])
        if rightmost not in valid_om:
            return 0
        valid_om.remove(rightmost)
    for r, c in lam_circles:
        if (r, c) in valid_om:
            valid_om.remove((r, c))
            continue
        same_row = [x for x in valid_om if x[0] == r]
        if same_row:
            nc = same_row[0]
            if nc[1] < c:
                return 0
            if r == 1:
                valid_om.remove(nc)
                continue
            prev_row_len = ls_[r - 2] if (r - 2) < len(ls_) else 0
            if nc[1] <= prev_row_len:
                valid_om.remove(nc)
                continue
            return 0
        if (r + 1, c) in valid_om:
            valid_om.remove((r + 1, c))
            continue
        return 0
    if valid_om:
        return 0
    if ferm:
        below = sum(1 for x in om_circles if x[0] > rightmost[0])
        return -1 if (below & 1) else 1
    return 1


def _py_n1_is_horizontal_strip_II(
    om_ferm: Sequence[int],
    om_bos: Sequence[int],
    lam_ferm: Sequence[int],
    lam_bos: Sequence[int],
    ferm: bool = False,
) -> int:
    from .n1.superpartition import Superpartition

    omega = Superpartition(om_ferm, om_bos)
    lam = Superpartition(lam_ferm, lam_bos)
    if omega.fermionic_degree != lam.fermionic_degree + (1 if ferm else 0):
        return 0
    os_ = omega.star()
    ls_ = lam.star()
    if len(os_) < len(ls_):
        return 0
    skew_rows: set[int] = set()
    skew_cols: set[int] = set()
    for i in range(len(os_)):
        li = ls_[i] if i < len(ls_) else 0
        if os_[i] < li:
            return 0
        if i > 0:
            prev_l = ls_[i - 1] if (i - 1) < len(ls_) else 0
            if os_[i] > prev_l:
                return 0
        if os_[i] > li:
            skew_rows.add(i + 1)
            for j in range(li + 1, os_[i] + 1):
                skew_cols.add(j)
    om_circles = omega.circle_cells()
    lam_circles = lam.circle_cells()
    valid_om = list(om_circles)
    for r, c in reversed(lam_circles):
        if r not in skew_rows:
            if (r, c) in valid_om:
                valid_om.remove((r, c))
            else:
                return 0
        else:
            matches = [x for x in valid_om if x[0] == r + 1]
            if not matches:
                return 0
            valid_om.remove(matches[0])
    if ferm:
        if len(valid_om) != 1:
            return 0
        added = valid_om[0]
        if added[1] in skew_cols:
            return 0
        if any(col not in skew_cols for col in range(1, added[1])):
            return 0
        below = sum(1 for x in om_circles if x[0] > added[0])
        return -1 if (below & 1) else 1
    return 0 if valid_om else 1


def _py_n1_pieri_row_mult(
    lam_ferm: Sequence[int],
    lam_bos: Sequence[int],
    r: int,
    ferm: bool,
    pred,
) -> dict[Spart1, int]:
    from .n1.superpartition import Superpartition, superpartitions

    if r < 0:
        return {}
    lam = Superpartition(lam_ferm, lam_bos)
    out: dict[Spart1, int] = {}
    for om in superpartitions(lam.bosonic_degree + r, lam.fermionic_degree + (1 if ferm else 0)):
        c = pred(om.fermionic, om.bosonic, lam.fermionic, lam.bosonic, ferm)
        if c != 0:
            out[(om.fermionic, om.bosonic)] = c
    return out


def _py_n2_star_quatuor(spart: Sequence[Sequence[int]], mode: Mode3 = (1, 2, 3)) -> tuple[tuple[int, ...], ...]:
    from .n2.superpartition import N2Superpartition

    return N2Superpartition(*spart).star_quatuor(mode)


def _py_n2_dominance_compare(
    a: Sequence[Sequence[int]],
    b: Sequence[Sequence[int]],
    mode: Mode3 = (1, 2, 3),
) -> str:
    from .n2.superpartition import N2Superpartition

    return N2Superpartition(*a).compare_dominance(N2Superpartition(*b), mode)


def _py_n2_superpartitions(
    n: int,
    mbar: int,
    mubar: int,
    mbarbar: int,
    mode: Mode3 = (1, 2, 3),
) -> list[Spart2]:
    from .n2.superpartition import n2_superpartitions as py_n2_sparts

    return [(s.phitheta, s.phi, s.theta, s.bosonic) for s in py_n2_sparts(n, mbar, mubar, mbarbar, mode)]


def _py_n2_monomial_product(a: Sequence[Sequence[int]], b: Sequence[Sequence[int]]) -> dict[Spart2, int]:
    from .n2.algebra import n2_monomial_product as py_n2_mul
    from .n2.superpartition import N2Superpartition

    res = py_n2_mul(N2Superpartition(*a), N2Superpartition(*b))
    return {(k.phitheta, k.phi, k.theta, k.bosonic): int(v) for k, v in res.items() if int(v) != 0}


def _py_n2_p_to_m(spart: Sequence[Sequence[int]]) -> dict[Spart2, int]:
    from .n2.algebra import n2_p_to_m_on_basis
    from .n2.superpartition import N2Superpartition

    res = n2_p_to_m_on_basis(N2Superpartition(*spart))
    return {(k.phitheta, k.phi, k.theta, k.bosonic): int(v) for k, v in res.items() if int(v) != 0}


# ---------------------------------------------------------------------------
# Public typed API (dispatches to C++20 `_native` when compiled)
# ---------------------------------------------------------------------------


def n1_superpartitions(n: int, m: int) -> list[Spart1]:
    if _native_mod is not None:
        return _native_mod.n1_superpartitions(n, m)
    return _py_n1_superpartitions(n, m)


def n1_star(ferm: Sequence[int], bos: Sequence[int]) -> tuple[int, ...]:
    if _native_mod is not None:
        return _native_mod.n1_star(ferm, bos)
    return _py_n1_star(ferm, bos)


def n1_circle_star(ferm: Sequence[int], bos: Sequence[int]) -> tuple[int, ...]:
    if _native_mod is not None:
        return _native_mod.n1_circle_star(ferm, bos)
    return _py_n1_circle_star(ferm, bos)


def n1_conjugate(ferm: Sequence[int], bos: Sequence[int]) -> Spart1:
    if _native_mod is not None:
        return _native_mod.n1_conjugate(ferm, bos)
    return _py_n1_conjugate(ferm, bos)


def n1_dominance_compare(
    a_ferm: Sequence[int],
    a_bos: Sequence[int],
    b_ferm: Sequence[int],
    b_bos: Sequence[int],
) -> str:
    if _native_mod is not None:
        return _native_mod.n1_dominance_compare(a_ferm, a_bos, b_ferm, b_bos)
    return _py_n1_dominance_compare(a_ferm, a_bos, b_ferm, b_bos)


def n1_bosonic_cells(ferm: Sequence[int], bos: Sequence[int]) -> list[Cell]:
    if _native_mod is not None:
        return _native_mod.n1_bosonic_cells(ferm, bos)
    return _py_n1_bosonic_cells(ferm, bos)


def n1_fermionic_cells(ferm: Sequence[int], bos: Sequence[int]) -> list[Cell]:
    if _native_mod is not None:
        return _native_mod.n1_fermionic_cells(ferm, bos)
    return _py_n1_fermionic_cells(ferm, bos)


def n1_zeta(ferm: Sequence[int], bos: Sequence[int]) -> int:
    if _native_mod is not None:
        return _native_mod.n1_zeta(ferm, bos)
    return _py_n1_zeta(ferm, bos)


def n1_monomial_product(
    a_ferm: Sequence[int],
    a_bos: Sequence[int],
    b_ferm: Sequence[int],
    b_bos: Sequence[int],
) -> dict[Spart1, int]:
    if _native_mod is not None:
        return _native_mod.n1_monomial_product(a_ferm, a_bos, b_ferm, b_bos)
    return _py_n1_monomial_product(a_ferm, a_bos, b_ferm, b_bos)


def n1_p_to_m(ferm: Sequence[int], bos: Sequence[int]) -> dict[Spart1, int]:
    if _native_mod is not None:
        return _native_mod.n1_p_to_m(ferm, bos)
    return _py_n1_p_to_m(ferm, bos)


def n1_e_to_m(ferm: Sequence[int], bos: Sequence[int]) -> dict[Spart1, int]:
    if _native_mod is not None:
        return _native_mod.n1_e_to_m(ferm, bos)
    return _py_n1_e_to_m(ferm, bos)


def n1_h_to_m(ferm: Sequence[int], bos: Sequence[int]) -> dict[Spart1, int]:
    if _native_mod is not None:
        return _native_mod.n1_h_to_m(ferm, bos)
    return _py_n1_h_to_m(ferm, bos)


def n1_monomial_poly_terms(
    ferm: Sequence[int],
    bos: Sequence[int],
    n_vars: int,
) -> dict[tuple[int, tuple[int, ...]], int]:
    if _native_mod is not None:
        return _native_mod.n1_monomial_poly_terms(ferm, bos, n_vars)
    return _py_n1_monomial_poly_terms(ferm, bos, n_vars)


def n1_is_horizontal_strip_I(
    om_ferm: Sequence[int],
    om_bos: Sequence[int],
    lam_ferm: Sequence[int],
    lam_bos: Sequence[int],
    ferm: bool = False,
) -> int:
    if _native_mod is not None:
        return _native_mod.n1_is_horizontal_strip_I(om_ferm, om_bos, lam_ferm, lam_bos, ferm)
    return _py_n1_is_horizontal_strip_I(om_ferm, om_bos, lam_ferm, lam_bos, ferm)


def n1_is_horizontal_strip_II(
    om_ferm: Sequence[int],
    om_bos: Sequence[int],
    lam_ferm: Sequence[int],
    lam_bos: Sequence[int],
    ferm: bool = False,
) -> int:
    if _native_mod is not None:
        return _native_mod.n1_is_horizontal_strip_II(om_ferm, om_bos, lam_ferm, lam_bos, ferm)
    return _py_n1_is_horizontal_strip_II(om_ferm, om_bos, lam_ferm, lam_bos, ferm)


def n1_pieri_h_on_s(lam_ferm: Sequence[int], lam_bos: Sequence[int], r: int) -> dict[Spart1, int]:
    if _native_mod is not None:
        return _native_mod.n1_pieri_h_on_s(lam_ferm, lam_bos, r)
    return _py_n1_pieri_row_mult(lam_ferm, lam_bos, r, False, _py_n1_is_horizontal_strip_I)


def n1_pieri_ptilde_on_s(lam_ferm: Sequence[int], lam_bos: Sequence[int], r: int) -> dict[Spart1, int]:
    if _native_mod is not None:
        return _native_mod.n1_pieri_ptilde_on_s(lam_ferm, lam_bos, r)
    return _py_n1_pieri_row_mult(lam_ferm, lam_bos, r, True, _py_n1_is_horizontal_strip_I)


def n1_pieri_h_on_sstar(lam_ferm: Sequence[int], lam_bos: Sequence[int], r: int) -> dict[Spart1, int]:
    if _native_mod is not None:
        return _native_mod.n1_pieri_h_on_sstar(lam_ferm, lam_bos, r)
    return _py_n1_pieri_row_mult(lam_ferm, lam_bos, r, False, _py_n1_is_horizontal_strip_II)


def n1_pieri_htilde_on_sstar(lam_ferm: Sequence[int], lam_bos: Sequence[int], r: int) -> dict[Spart1, int]:
    if _native_mod is not None:
        return _native_mod.n1_pieri_htilde_on_sstar(lam_ferm, lam_bos, r)
    return _py_n1_pieri_row_mult(lam_ferm, lam_bos, r, True, _py_n1_is_horizontal_strip_II)


def n2_star_quatuor(spart: Sequence[Sequence[int]], mode: Mode3 = (1, 2, 3)) -> tuple[tuple[int, ...], ...]:
    if _native_mod is not None:
        return _native_mod.n2_star_quatuor(spart, mode)
    return _py_n2_star_quatuor(spart, mode)


def n2_dominance_compare(
    a: Sequence[Sequence[int]],
    b: Sequence[Sequence[int]],
    mode: Mode3 = (1, 2, 3),
) -> str:
    if _native_mod is not None:
        return _native_mod.n2_dominance_compare(a, b, mode)
    return _py_n2_dominance_compare(a, b, mode)


def n2_superpartitions(
    n: int,
    mbar: int,
    mubar: int,
    mbarbar: int,
    mode: Mode3 = (1, 2, 3),
) -> list[Spart2]:
    if _native_mod is not None:
        return _native_mod.n2_superpartitions(n, mbar, mubar, mbarbar, mode)
    return _py_n2_superpartitions(n, mbar, mubar, mbarbar, mode)


def n2_monomial_product(a: Sequence[Sequence[int]], b: Sequence[Sequence[int]]) -> dict[Spart2, int]:
    if _native_mod is not None:
        return _native_mod.n2_monomial_product(a, b)
    return _py_n2_monomial_product(a, b)


def n2_p_to_m(spart: Sequence[Sequence[int]]) -> dict[Spart2, int]:
    if _native_mod is not None:
        return _native_mod.n2_p_to_m(spart)
    return _py_n2_p_to_m(spart)


__all__ = [
    "HAS_NATIVE",
    "Spart1",
    "Spart2",
    "Cell",
    "Mode3",
    "n1_superpartitions",
    "n1_star",
    "n1_circle_star",
    "n1_conjugate",
    "n1_dominance_compare",
    "n1_bosonic_cells",
    "n1_fermionic_cells",
    "n1_zeta",
    "n1_monomial_product",
    "n1_p_to_m",
    "n1_e_to_m",
    "n1_h_to_m",
    "n1_monomial_poly_terms",
    "n1_is_horizontal_strip_I",
    "n1_is_horizontal_strip_II",
    "n1_pieri_h_on_s",
    "n1_pieri_ptilde_on_s",
    "n1_pieri_h_on_sstar",
    "n1_pieri_htilde_on_sstar",
    "n2_star_quatuor",
    "n2_dominance_compare",
    "n2_superpartitions",
    "n2_monomial_product",
    "n2_p_to_m",
]
