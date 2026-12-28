"""Direct Pieri-rule engine for all four families of N=1 super-Schur functions.

Implements the exact combinatorial Pieri rules from:
- O. Blondeau-Fournier, P. Mathieu, *Schur superpolynomials: combinatorial definition
  and Pieri rule*, SIGMA 11 (2015), 021 (arXiv:1408.2807)
- L. Alarie-Vézina, O. Blondeau-Fournier, L. Lapointe, P. Mathieu, *Bernstein operators
  and super-Schur functions: combinatorial aspects* (arXiv:1802.01705)
- L. Alarie-Vézina, O. Blondeau-Fournier, P. Desrosiers, L. Lapointe, P. Mathieu,
  *Symmetric functions in superspace: a compendium of results and open problems*
  (arXiv:1903.07777, Section "The super-Schurs" & "Pieri rules")

Computes all four sector transition matrices ``s <-> m``, ``sbar <-> m``, ``s* <-> m``,
``sbar* <-> m`` purely via exact integer/rational FLINT arithmetic — WITHOUT taking slow
Macdonald ``q = t -> 0, oo`` limits!
"""

from __future__ import annotations

from functools import lru_cache
from typing import Any, Iterator, Mapping

import flint

from .flint_engine import (
    _flint_e_to_m_on_basis,
    _flint_h_to_m_on_basis,
    flint_p_m_sector,
    flint_z_lambda,
    fmpq_to_sympy,
    invert_matrix,
)
from .superpartition import Superpartition, superpartitions

_FMPQ_ZERO = flint.fmpq(0)
_FMPQ_ONE = flint.fmpq(1)


# ---------------------------------------------------------------------------
# Fast horizontal and vertical strip generators
# ---------------------------------------------------------------------------


def horizontal_strips(lam: tuple[int, ...], r: int) -> Iterator[tuple[int, ...]]:
    """Yield all partitions mu such that mu / lam is a horizontal r-strip."""
    if r < 0:
        return
    if r == 0:
        yield lam
        return
    L = len(lam)
    if L == 0:
        yield (r,)
        return

    acc: list[int] = []

    def _rec(i: int, rem: int) -> Iterator[tuple[int, ...]]:
        if rem == 0:
            yield tuple(acc) + lam[i:]
            return
        if i == 0:
            base = lam[0]
            for a in range(rem + 1):
                acc.append(base + a)
                yield from _rec(1, rem - a)
                acc.pop()
        elif i < L:
            max_a = min(lam[i - 1] - lam[i], rem)
            base = lam[i]
            for a in range(max_a + 1):
                acc.append(base + a)
                yield from _rec(i + 1, rem - a)
                acc.pop()
        else:
            # New bottom row i == L: can receive at most lam[L - 1] boxes
            if rem <= lam[L - 1]:
                yield tuple(acc) + (rem,)

    yield from _rec(0, r)


def vertical_strips(lam: tuple[int, ...], r: int) -> Iterator[tuple[int, ...]]:
    """Yield all partitions mu such that mu / lam is a vertical r-strip."""
    if r < 0:
        return
    if r == 0:
        yield lam
        return
    L = len(lam)
    if L == 0:
        yield (1,) * r
        return

    acc: list[int] = []

    def _rec(i: int, rem: int, prev_val: int) -> Iterator[tuple[int, ...]]:
        if rem == 0:
            yield tuple(acc) + lam[i:]
            return
        if i == L:
            # All remaining boxes must occupy consecutive new rows of length 1
            yield tuple(acc) + (1,) * rem
            return
        cur = lam[i]
        # Option 0: no box in row i
        acc.append(cur)
        yield from _rec(i + 1, rem, cur)
        acc.pop()
        # Option 1: add 1 box in row i (preserving weakly decreasing rows)
        if i == 0 or cur + 1 <= prev_val:
            acc.append(cur + 1)
            yield from _rec(i + 1, rem - 1, cur + 1)
            acc.pop()

    yield from _rec(0, r, 10**9)


def _valid_circle_slots(om_star: tuple[int, ...]) -> dict[int, int]:
    """Return {1-indexed row: 1-indexed col} for all rows that may carry a circle in om_star.

    Row i (1 <= i <= len(om_star) + 1) can carry a circle at column om_star_i + 1 iff
    i == 1 or om_star_{i-1} > om_star_i (ensuring om^(*) is a partition with distinct
    circle columns).
    """
    slots: dict[int, int] = {}
    L = len(om_star)
    for i in range(1, L + 2):
        row_len = om_star[i - 1] if i <= L else 0
        if i == 1 or om_star[i - 2] > row_len:
            slots[i] = row_len + 1
    return slots


def _build_spart_from_rows(om_star: tuple[int, ...], circle_rows: set[int]) -> Superpartition:
    """Build Superpartition from its box partition om_star and 1-indexed fermionic rows."""
    L = len(om_star)
    ferm: list[int] = []
    bos: list[int] = []
    for i in range(1, L + 1):
        v = om_star[i - 1]
        if i in circle_rows:
            ferm.append(v)
        else:
            bos.append(v)
    if (L + 1) in circle_rows:
        ferm.append(0)
    return Superpartition(ferm, bos)


# ---------------------------------------------------------------------------
# Four fundamental Pieri rules: RMI, CMI, RMII, CMII (right multiplication)
# ---------------------------------------------------------------------------


@lru_cache(maxsize=16384)
def pieri_rmi(spart: Superpartition, r: int, ferm: bool = False) -> dict[Superpartition, int]:
    """Row multiplication of type I (RMI): right-multiplication on ``s_Lambda``.

    - ``ferm=False``: ``s_Lambda * h_r = s_Lambda * s_{(; r)}``
    - ``ferm=True``:  ``s_Lambda * p~_r = s_Lambda * s_{(r; )}``

    Sign for ``ferm=True`` is ``(-1)^{# circles strictly below added circle}``.
    """
    if r < 0:
        return {}
    if r == 0 and not ferm:
        return {spart: 1}

    lam_star = spart.star()
    L = len(lam_star)
    lam_circles = spart.circle_cells()  # sorted by increasing row i
    m = len(lam_circles)
    out: dict[Superpartition, int] = {}

    for om_star in horizontal_strips(lam_star, r):
        max_new_col = 0
        for idx in range(len(om_star)):
            old_v = lam_star[idx] if idx < L else 0
            if om_star[idx] > old_v and om_star[idx] > max_new_col:
                max_new_col = om_star[idx]

        slots = _valid_circle_slots(om_star)

        # Allowed destination rows for each original circle (i, j) of Lambda:
        # (i)   row 1: move horizontally without restriction
        # (ii)  row i > 1: move horizontally to (i, j') with j' <= Lambda^*_{i-1}
        # (iii) move vertically down by 1 row in the same column: (i + 1, j)
        choices: list[list[int]] = []
        possible = True
        for i, j in lam_circles:
            opts: list[int] = []
            if i in slots:
                jp = slots[i]
                if i == 1 or jp <= lam_star[i - 2]:
                    opts.append(i)
            if (i + 1) in slots and slots[i + 1] == j:
                opts.append(i + 1)
            if not opts:
                possible = False
                break
            choices.append(opts)
        if not possible:
            continue

        used: set[int] = set()

        def _bt(idx: int) -> None:
            if idx == m:
                if not ferm:
                    om = _build_spart_from_rows(om_star, used)
                    out[om] = 1
                else:
                    for i_new, j_new in slots.items():
                        if i_new not in used and j_new > max_new_col:
                            below = sum(1 for r_old in used if r_old > i_new)
                            sgn = -1 if (below & 1) else 1
                            om = _build_spart_from_rows(om_star, used | {i_new})
                            out[om] = sgn
                return
            for dest in choices[idx]:
                if dest not in used:
                    used.add(dest)
                    _bt(idx + 1)
                    used.remove(dest)

        _bt(0)

    return out


@lru_cache(maxsize=16384)
def pieri_cmi(spart: Superpartition, r: int, ferm: bool = False) -> dict[Superpartition, int]:
    """Column multiplication of type I (CMI): right-multiplication on ``s_Lambda``.

    - ``ferm=False``: ``s_Lambda * e_r = s_Lambda * s_{(; 1^r)}``
    - ``ferm=True``:  ``s_Lambda * e~_r = s_Lambda * s_{(0; 1^r)}``

    Exact transpose of RMI with fermionic sign correction ``(-1)^m`` reflecting the
    reversal of circle order under conjugation.
    """
    if r < 0:
        return {}
    if r == 0 and not ferm:
        return {spart: 1}
    rmi = pieri_rmi(spart.conjugate(), r, ferm=ferm)
    flip = -1 if (ferm and (spart.fermionic_degree & 1)) else 1
    return {om.conjugate(): flip * c for om, c in rmi.items()}


@lru_cache(maxsize=16384)
def pieri_rmii(spart: Superpartition, r: int, ferm: bool = False) -> dict[Superpartition, int]:
    """Row multiplication of type II (RMII): right-multiplication on ``s^*_Lambda``.

    - ``ferm=False``: ``s^*_Lambda * h_r = s^*_Lambda * s^*_{(; r)}``
    - ``ferm=True``:  ``s^*_Lambda * h~_r = s^*_Lambda * s^*_{(r; )}``

    Deterministic O(m + r) circle placement per horizontal r-strip:
    - Each old circle in row i moves to row i + 1 if row i gained a box, else stays in row i.
    - If ``ferm=True``, the new circle MUST sit in the unique column
      ``j_new = min{j >= 1 : j not in added_cols}``.
    """
    if r < 0:
        return {}
    if r == 0 and not ferm:
        return {spart: 1}

    lam_star = spart.star()
    L = len(lam_star)
    lam_circle_rows = [i for i, _ in spart.circle_cells()]
    out: dict[Superpartition, int] = {}

    for om_star in horizontal_strips(lam_star, r):
        added_rows: set[int] = set()
        added_cols: set[int] = set()
        for idx in range(len(om_star)):
            old_v = lam_star[idx] if idx < L else 0
            if om_star[idx] > old_v:
                added_rows.add(idx + 1)
                if ferm:
                    for col in range(old_v + 1, om_star[idx] + 1):
                        added_cols.add(col)

        slots = _valid_circle_slots(om_star)
        used: set[int] = set()
        ok = True
        for i in lam_circle_rows:
            dest = (i + 1) if (i in added_rows) else i
            if dest not in slots or dest in used:
                ok = False
                break
            used.add(dest)
        if not ok:
            continue

        if not ferm:
            om = _build_spart_from_rows(om_star, used)
            out[om] = 1
        else:
            j_new = 1
            while j_new in added_cols:
                j_new += 1
            i_new: int | None = None
            for r_slot, c_slot in slots.items():
                if c_slot == j_new:
                    i_new = r_slot
                    break
            if i_new is None or i_new in used:
                continue
            below = sum(1 for r_old in used if r_old > i_new)
            sgn = -1 if (below & 1) else 1
            om = _build_spart_from_rows(om_star, used | {i_new})
            out[om] = sgn

    return out


@lru_cache(maxsize=16384)
def pieri_cmii(spart: Superpartition, r: int, ferm: bool = False) -> dict[Superpartition, int]:
    """Column multiplication of type II (CMII): right-multiplication on ``s^*_Lambda``.

    - ``ferm=False``: ``s^*_Lambda * e_r = s^*_Lambda * s^*_{(; 1^r)}``
    - ``ferm=True``:  ``s^*_Lambda * (e~_0 e_r) = s^*_Lambda * s^*_{(0; 1^r)}``

    Bottom-up bumping rule (arXiv:1802.01705, Appendix B.4–B.5): adding a box to a
    fermionic row bumps its circle repeatedly down past rows with added boxes until the
    first row with no added box, without overpassing any lower circle.
    """
    if r < 0:
        return {}
    if r == 0 and not ferm:
        return {spart: 1}

    lam_star = spart.star()
    L = len(lam_star)
    lam_circle_rows = sorted((i for i, _ in spart.circle_cells()), reverse=True)
    out: dict[Superpartition, int] = {}

    for om_star in vertical_strips(lam_star, r):
        added_rows: set[int] = set()
        for idx in range(len(om_star)):
            old_v = lam_star[idx] if idx < L else 0
            if om_star[idx] > old_v:
                added_rows.add(idx + 1)

        slots = _valid_circle_slots(om_star)
        used: set[int] = set()
        ok = True
        for i in lam_circle_rows:
            dest = i
            while dest in added_rows:
                dest += 1
                if dest in used:
                    ok = False
                    break
            if not ok or dest not in slots or dest in used:
                ok = False
                break
            used.add(dest)
        if not ok:
            continue

        if not ferm:
            om = _build_spart_from_rows(om_star, used)
            out[om] = 1
        else:
            # First column must carry the new circle at bottom (row len(om_star) + 1)
            i_new = len(om_star) + 1
            if i_new in used:
                continue
            om = _build_spart_from_rows(om_star, used | {i_new})
            out[om] = 1

    return out


# ---------------------------------------------------------------------------
# All 16 Pieri rules across the 4 super-Schur families (s, sbar, s*, sbar*)
# ---------------------------------------------------------------------------


def s_mul_h(spart: Superpartition, r: int) -> dict[Superpartition, int]:
    """``s_Lambda * h_r`` (bosonic RMI)."""
    return pieri_rmi(spart, r, ferm=False)


def s_mul_ptilde(spart: Superpartition, r: int) -> dict[Superpartition, int]:
    """``s_Lambda * p~_r`` (fermionic RMI)."""
    return pieri_rmi(spart, r, ferm=True)


def s_mul_e(spart: Superpartition, r: int) -> dict[Superpartition, int]:
    """``s_Lambda * e_r`` (bosonic CMI)."""
    return pieri_cmi(spart, r, ferm=False)


def s_mul_etilde(spart: Superpartition, r: int) -> dict[Superpartition, int]:
    """``s_Lambda * e~_r`` (fermionic CMI)."""
    return pieri_cmi(spart, r, ferm=True)


def sstar_mul_h(spart: Superpartition, r: int) -> dict[Superpartition, int]:
    """``s^*_Lambda * h_r`` (bosonic RMII)."""
    return pieri_rmii(spart, r, ferm=False)


def sstar_mul_htilde(spart: Superpartition, r: int) -> dict[Superpartition, int]:
    """``s^*_Lambda * h~_r`` (fermionic RMII)."""
    return pieri_rmii(spart, r, ferm=True)


def sstar_mul_e(spart: Superpartition, r: int) -> dict[Superpartition, int]:
    """``s^*_Lambda * e_r`` (bosonic CMII)."""
    return pieri_cmii(spart, r, ferm=False)


def sstar_mul_etilde0_e(spart: Superpartition, r: int) -> dict[Superpartition, int]:
    """``s^*_Lambda * (e~_0 e_r)`` (fermionic CMII)."""
    return pieri_cmii(spart, r, ferm=True)


def sbar_mul_e(spart: Superpartition, r: int) -> dict[Superpartition, int]:
    """``sbar_Lambda * e_r`` (omega-dual of bosonic RMII)."""
    rmii = pieri_rmii(spart.conjugate(), r, ferm=False)
    return {om.conjugate(): c for om, c in rmii.items()}


def sbar_mul_etilde(spart: Superpartition, r: int) -> dict[Superpartition, int]:
    """``sbar_Lambda * e~_r`` (omega-dual of fermionic RMII, with (-1)^m sign)."""
    rmii = pieri_rmii(spart.conjugate(), r, ferm=True)
    flip = -1 if (spart.fermionic_degree & 1) else 1
    return {om.conjugate(): flip * c for om, c in rmii.items()}


def sbar_mul_h(spart: Superpartition, r: int) -> dict[Superpartition, int]:
    """``sbar_Lambda * h_r`` (omega-dual of bosonic CMII)."""
    cmii = pieri_cmii(spart.conjugate(), r, ferm=False)
    return {om.conjugate(): c for om, c in cmii.items()}


def sbar_mul_htilde0_h(spart: Superpartition, r: int) -> dict[Superpartition, int]:
    """``sbar_Lambda * (h~_0 h_r)`` (omega-dual of fermionic CMII, with (-1)^m sign)."""
    cmii = pieri_cmii(spart.conjugate(), r, ferm=True)
    flip = -1 if (spart.fermionic_degree & 1) else 1
    return {om.conjugate(): flip * c for om, c in cmii.items()}


def sbarstar_mul_h(spart: Superpartition, r: int) -> dict[Superpartition, int]:
    """``sbar^*_Lambda * h_r`` (omega-dual of bosonic CMI == bosonic RMI!)."""
    return pieri_rmi(spart, r, ferm=False)


def sbarstar_mul_htilde(spart: Superpartition, r: int) -> dict[Superpartition, int]:
    """``sbar^*_Lambda * h~_r`` (omega-dual of fermionic CMI == fermionic RMI!)."""
    return pieri_rmi(spart, r, ferm=True)


def sbarstar_mul_e(spart: Superpartition, r: int) -> dict[Superpartition, int]:
    """``sbar^*_Lambda * e_r`` (omega-dual of bosonic RMI == bosonic CMI!)."""
    return pieri_cmi(spart, r, ferm=False)


def sbarstar_mul_ptilde(spart: Superpartition, r: int) -> dict[Superpartition, int]:
    """``sbar^*_Lambda * p~_r`` (omega-dual of fermionic RMI, since omega(p~_r) = (-1)^r p~_r)."""
    cmi = pieri_cmi(spart, r, ferm=True)
    if r & 1:
        return {om: -c for om, c in cmi.items()}
    return cmi


_PIERI_DISPATCH = {
    ("s", "h"): (s_mul_h, False),
    ("s", "p~"): (s_mul_ptilde, True),
    ("s", "e"): (s_mul_e, False),
    ("s", "e~"): (s_mul_etilde, True),
    ("s*", "h"): (sstar_mul_h, False),
    ("s*", "h~"): (sstar_mul_htilde, True),
    ("s*", "e"): (sstar_mul_e, False),
    ("s*", "e~0_e"): (sstar_mul_etilde0_e, True),
    ("sbar", "e"): (sbar_mul_e, False),
    ("sbar", "e~"): (sbar_mul_etilde, True),
    ("sbar", "h"): (sbar_mul_h, False),
    ("sbar", "h~0_h"): (sbar_mul_htilde0_h, True),
    ("sbar*", "h"): (sbarstar_mul_h, False),
    ("sbar*", "h~"): (sbarstar_mul_htilde, True),
    ("sbar*", "e"): (sbarstar_mul_e, False),
    ("sbar*", "p~"): (sbarstar_mul_ptilde, True),
}


def pieri_mul_on_basis(
    basis: str,
    spart: Superpartition,
    gen: str,
    r: int,
    side: str = "right",
) -> dict[Superpartition, int]:
    """Apply a Pieri rule to a single super-Schur basis element.

    Parameters
    ----------
    basis : {'s', 'sbar', 's*', 'sbar*'}
    spart : Superpartition
    gen : generator name ('h', 'h~', 'e', 'e~', 'p~', 'e~0_e', 'h~0_h')
    r : non-negative integer degree of the strip
    side : 'right' (compute ``f_Lambda * g``, Compendium convention) or
           'left' (compute ``g * f_Lambda``, Bernstein-paper convention).
    """
    key = (basis, gen)
    if key not in _PIERI_DISPATCH:
        raise ValueError(f"Unsupported Pieri rule for basis={basis!r}, gen={gen!r}")
    fn, is_ferm = _PIERI_DISPATCH[key]
    res = fn(spart, r)
    if side == "right":
        return res
    if side == "left":
        if is_ferm and (spart.fermionic_degree & 1):
            return {k: -v for k, v in res.items()}
        return res
    raise ValueError(f"side must be 'right' or 'left', got {side!r}")


def pieri_mul_dict(
    basis: str,
    terms: Mapping[Superpartition, Any],
    gen: str,
    r: int,
    side: str = "right",
) -> dict[Superpartition, Any]:
    """Linearly apply a Pieri rule to a dict ``{spart: coeff}`` in the same basis."""
    out: dict[Superpartition, Any] = {}
    for sp_k, c in terms.items():
        if c == 0:
            continue
        for om, mult in pieri_mul_on_basis(basis, sp_k, gen, r, side=side).items():
            val = c * mult
            if om in out:
                nv = out[om] + val
                if nv == 0:
                    del out[om]
                else:
                    out[om] = nv
            else:
                out[om] = val
    return out


# ---------------------------------------------------------------------------
# Direct Pieri sector transitions: s, sbar, s*, sbar* <-> m (ZERO q,t!)
# ---------------------------------------------------------------------------


@lru_cache(maxsize=8192)
def _bosonic_pieri_chain(basis: str, bos_gen: str, parts: tuple[int, ...]) -> dict[Superpartition, int]:
    """Expand ``gen_{parts[0]} * ... * gen_{parts[-1]}`` in ``basis`` via Pieri."""
    if not parts:
        return {Superpartition((), ()): 1}
    prev = _bosonic_pieri_chain(basis, bos_gen, parts[:-1])
    return pieri_mul_dict(basis, prev, bos_gen, parts[-1], side="right")


@lru_cache(maxsize=8192)
def _multiplicative_to_schur_on_basis(
    basis: str, bos_gen: str, ferm_gen: str, spart: Superpartition
) -> dict[Superpartition, int]:
    """Expand ``gen_Lambda = gen~_{a1} ... gen~_{am} gen_{s1} ... gen_{sl}`` in ``basis``."""
    acc: dict[Superpartition, int] = _bosonic_pieri_chain(basis, bos_gen, spart.bosonic)
    for a in spart.fermionic:
        acc = pieri_mul_dict(basis, acc, ferm_gen, a, side="right")
    return acc


def _compose_int_transitions(
    sparts: tuple[Superpartition, ...],
    left_map: Mapping[Superpartition, Mapping[Superpartition, flint.fmpq]],
    right_fn,
) -> dict[Superpartition, dict[Superpartition, flint.fmpq]]:
    """Compose A (left_map: basis -> mid) with B (right_fn: mid -> m)."""
    out: dict[Superpartition, dict[Superpartition, flint.fmpq]] = {}
    for s in sparts:
        acc: dict[Superpartition, flint.fmpq] = {}
        for mid, c_mid in left_map[s].items():
            for mk, c_m in right_fn(mid).items():
                val = c_mid * c_m
                old = acc.get(mk)
                if old is None:
                    acc[mk] = val
                else:
                    nv = old + val
                    if nv == 0:
                        del acc[mk]
                    else:
                        acc[mk] = nv
        out[s] = acc
    return out


def _invert_dict_q(
    sparts: tuple[Superpartition, ...],
    fwd: Mapping[Superpartition, Mapping[Superpartition, Any]],
) -> tuple[dict[Superpartition, dict[Superpartition, flint.fmpq]], str]:
    dim = len(sparts)
    idx = {s: i for i, s in enumerate(sparts)}
    mat = [[_FMPQ_ZERO] * dim for _ in range(dim)]
    for r, s in enumerate(sparts):
        for t, c in fwd[s].items():
            if c != 0:
                mat[r][idx[t]] = c if isinstance(c, flint.fmpq) else flint.fmpq(c)
    inv_mat, kind = invert_matrix(mat, field="q")
    inv = {
        sparts[r]: {sparts[c]: inv_mat[r][c] for c in range(dim) if inv_mat[r][c] != 0}
        for r in range(dim)
    }
    return inv, kind


def _pieri_build_schur_m_sector_raw(
    basis: str, bos_gen: str, ferm_gen: str, mid_to_m_fn, n: int, m: int
) -> tuple[
    dict[Superpartition, dict[Superpartition, flint.fmpq]],
    dict[Superpartition, dict[Superpartition, flint.fmpq]],
]:
    sparts = superpartitions(n, m)
    if not sparts:
        return {}, {}
    # Step 1: Build exact integer matrix T_{mid -> basis} via Pieri rules
    mid_to_schur = {
        s: _multiplicative_to_schur_on_basis(basis, bos_gen, ferm_gen, s)
        for s in sparts
    }
    # Step 2: Invert T_{mid -> basis} -> T_{basis -> mid}
    # (automatically permuted-lower unitriangular for e->s, e->sbar; lower unitriangular for h->s*, h->sbar*!)
    schur_to_mid, _ = _invert_dict_q(sparts, mid_to_schur)
    # Step 3: Compose T_{basis -> m} = T_{basis -> mid} * T_{mid -> m}
    schur_to_m = _compose_int_transitions(sparts, schur_to_mid, mid_to_m_fn)
    # Step 4: Invert T_{basis -> m} -> T_{m -> basis}
    # (automatically upper-unitriangular for s->m and sbar->m; dense fmpq_mat.inv() for s*->m and sbar*->m!)
    m_to_schur, _ = _invert_dict_q(sparts, schur_to_m)
    return schur_to_m, m_to_schur


@lru_cache(maxsize=128)
def pieri_s_m_sector_raw(
    n: int, m: int
) -> tuple[
    dict[Superpartition, dict[Superpartition, flint.fmpq]],
    dict[Superpartition, dict[Superpartition, flint.fmpq]],
]:
    """Direct Pieri computation of ``(s -> m, m -> s)`` via CMI (``e -> s``)."""
    return _pieri_build_schur_m_sector_raw("s", "e", "e~", _flint_e_to_m_on_basis, n, m)


@lru_cache(maxsize=128)
def pieri_sbar_m_sector_raw(
    n: int, m: int
) -> tuple[
    dict[Superpartition, dict[Superpartition, flint.fmpq]],
    dict[Superpartition, dict[Superpartition, flint.fmpq]],
]:
    """Direct Pieri computation of ``(sbar -> m, m -> sbar)`` via dual-RMII (``e -> sbar``)."""
    return _pieri_build_schur_m_sector_raw("sbar", "e", "e~", _flint_e_to_m_on_basis, n, m)


@lru_cache(maxsize=128)
def pieri_sstar_m_sector_raw(
    n: int, m: int
) -> tuple[
    dict[Superpartition, dict[Superpartition, flint.fmpq]],
    dict[Superpartition, dict[Superpartition, flint.fmpq]],
]:
    """Direct Pieri computation of ``(s* -> m, m -> s*)`` via RMII (``h -> s*``)."""
    return _pieri_build_schur_m_sector_raw("s*", "h", "h~", _flint_h_to_m_on_basis, n, m)


@lru_cache(maxsize=128)
def pieri_sbarstar_m_sector_raw(
    n: int, m: int
) -> tuple[
    dict[Superpartition, dict[Superpartition, flint.fmpq]],
    dict[Superpartition, dict[Superpartition, flint.fmpq]],
]:
    """Direct Pieri computation of ``(sbar* -> m, m -> sbar*)`` via dual-CMI (``h -> sbar*``)."""
    return _pieri_build_schur_m_sector_raw("sbar*", "h", "h~", _flint_h_to_m_on_basis, n, m)


def pieri_schur_m_sector(
    basis: str,
    n: int,
    m: int,
    as_sympy: bool = True,
) -> tuple[dict[Superpartition, dict[Superpartition, Any]], dict[Superpartition, dict[Superpartition, Any]]]:
    """Compute ``(basis -> m, m -> basis)`` for ``basis in {'s', 'sbar', 's*', 'sbar*'}`` via Pieri rules."""
    dispatch = {
        "s": pieri_s_m_sector_raw,
        "sbar": pieri_sbar_m_sector_raw,
        "s*": pieri_sstar_m_sector_raw,
        "sbar*": pieri_sbarstar_m_sector_raw,
    }
    if basis not in dispatch:
        raise ValueError(f"Unknown super-Schur basis {basis!r}; expected one of {tuple(dispatch)}")
    fwd, inv = dispatch[basis](n, m)
    if not as_sympy:
        return fwd, inv
    fwd_sp = {s: {t: fmpq_to_sympy(c) for t, c in d.items()} for s, d in fwd.items()}
    inv_sp = {s: {t: fmpq_to_sympy(c) for t, c in d.items()} for s, d in inv.items()}
    return fwd_sp, inv_sp


def pieri_scalar_product_m(
    d1: Mapping[Superpartition, flint.fmpq],
    d2: Mapping[Superpartition, flint.fmpq],
    n: int,
    m: int,
) -> flint.fmpq:
    """Fast FLINT standard scalar product <d1, d2> for monomial-expanded elements in sector (n, m)."""
    _, m_to_p = flint_p_m_sector(n, m)
    p1: dict[Superpartition, flint.fmpq] = {}
    for mk, mc in d1.items():
        for pk, pc in m_to_p[mk].items():
            p1[pk] = p1.get(pk, _FMPQ_ZERO) + mc * pc
    p2: dict[Superpartition, flint.fmpq] = {}
    for mk, mc in d2.items():
        for pk, pc in m_to_p[mk].items():
            p2[pk] = p2.get(pk, _FMPQ_ZERO) + mc * pc
    total = _FMPQ_ZERO
    for pk in set(p1) & set(p2):
        total = total + p1[pk] * p2[pk] * flint_z_lambda(pk)
    return total


__all__ = [
    "horizontal_strips",
    "pieri_cmi",
    "pieri_cmii",
    "pieri_mul_dict",
    "pieri_mul_on_basis",
    "pieri_rmi",
    "pieri_rmii",
    "pieri_s_m_sector_raw",
    "pieri_sbar_m_sector_raw",
    "pieri_sbarstar_m_sector_raw",
    "pieri_scalar_product_m",
    "pieri_schur_m_sector",
    "pieri_sstar_m_sector_raw",
    "s_mul_e",
    "s_mul_etilde",
    "s_mul_h",
    "s_mul_ptilde",
    "sbar_mul_e",
    "sbar_mul_etilde",
    "sbar_mul_h",
    "sbar_mul_htilde0_h",
    "sbarstar_mul_e",
    "sbarstar_mul_h",
    "sbarstar_mul_htilde",
    "sbarstar_mul_ptilde",
    "sstar_mul_e",
    "sstar_mul_etilde0_e",
    "sstar_mul_h",
    "sstar_mul_htilde",
    "vertical_strips",
]
