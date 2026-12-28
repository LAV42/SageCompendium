"""Pieri rules and direct super-Schur transition matrices (arXiv:1903.07777, Sec. 5).

Cleanly refactored and bug-fixed port of the experimental ``origin/pieri``
branch, completely independent of SageMath so it can run directly on both
``sage_compendium.superpartition.Superpartition`` and
``superpoly.n1.Superpartition`` objects.

Bugs fixed relative to ``origin/pieri`` (commits ``b3ee2c9..4713e46``):
1. ``is_RMI`` Rule (ii): checks that the *new* circle column ``the_circ[1]``
   (not the old column ``circ[1]``) has a box above it in ``Lambda^*``, and
   verifies rightward movement ``the_circ[1] >= circ[1]`` plus exhaustion of
   all circles in ``Omega``.
2. ``is_RMII``: replaces Python 2 ``range(...)`` list equality with
   ``list(range(...))`` and validates exact circle counts for both bosonic and
   fermionic additions.
3. ``sbar`` and ``sbar*`` column multiplications: includes the exact graded
   signs ``(-1)^m`` (for ``sbar_Lambda * e~_r``) and ``(-1)^{m + r}`` (for
   ``sbar*_Lambda * p~_r``) rather than masking missing signs via reversed
   fermionic lists (which previously left ``p -> sbar*`` off by ``(-1)^{|Lambda^a|}``).
4. Transition matrices (commit ``9062893`` "Bug sbar is not triangular"):
   constructs exact sector transition matrices for ``p <-> s``, ``h <-> s*``,
   ``e <-> sbar``, and ``p <-> sbar*`` via Pieri rules and inverts them
   directly over ``QQ`` without any faulty triangularity assumption.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Any, Callable, Iterable, Mapping, Sequence

# ---------------------------------------------------------------------------
# Duck-typing helpers so Pieri rules work identically on SageCompendium
# Superpartition objects AND superpoly.n1.Superpartition objects.
# ---------------------------------------------------------------------------


def _fermionic_parts(spart: Any) -> tuple[int, ...]:
    if hasattr(spart, "fermionic"):
        return tuple(int(x) for x in spart.fermionic)
    return tuple(int(x) for x in spart[0])


def _bosonic_parts(spart: Any) -> tuple[int, ...]:
    if hasattr(spart, "bosonic"):
        return tuple(int(x) for x in spart.bosonic if int(x) > 0)
    return tuple(int(x) for x in spart[1] if int(x) > 0)


def _sector(spart: Any) -> tuple[int, int]:
    sec = spart.sector
    if callable(sec):
        sec = sec()
    return (int(sec[0]), int(sec[1]))


def _star(spart: Any) -> tuple[int, ...]:
    return tuple(int(x) for x in spart.star())


def _cells(spart: Any) -> set[tuple[int, int]]:
    return {(int(i), int(j)) for i, j in spart.cells()}


def _all_cells(spart: Any) -> set[tuple[int, int]]:
    return {(int(i), int(j)) for i, j in spart.all_cells()}


def _conjugate(spart: Any) -> Any:
    return spart.conjugate()


def _make_same_type(template: Any, ferm: Sequence[int], bos: Sequence[int]) -> Any:
    """Construct a superpartition of the same concrete class as ``template``."""
    f = [int(x) for x in ferm]
    b = [int(x) for x in bos if int(x) > 0]
    if hasattr(template, "parent") and callable(template.parent):
        return template.parent()([f, b])
    return type(template)(tuple(f), tuple(b))


def _default_sector_generator(template: Any) -> Callable[[int, int], list[Any]]:
    """Infer an appropriate sector iterator matching the class of ``template``."""
    mod = type(template).__module__
    if "sage_compendium.core" in mod:
        from .core.n1.superpartition import superpartitions as sp_superpartitions

        return lambda n, m: list(sp_superpartitions(n, m))
    if "superpoly" in mod:
        from superpoly.n1.superpartition import superpartitions as sp_superpartitions

        return lambda n, m: list(sp_superpartitions(n, m))
    if hasattr(template, "parent") and callable(template.parent):
        parent_cls = type(template.parent())
        return lambda n, m: list(parent_cls(n, m))
    # Fallback pure-Python generator constructing instances via _make_same_type
    return lambda n, m: [
        _make_same_type(template, f, b) for f, b in _raw_superpartitions(n, m)
    ]


def _raw_partitions(n: int, max_part: int | None = None) -> Iterable[tuple[int, ...]]:
    if n < 0:
        return
    if n == 0:
        yield ()
        return
    upper = n if max_part is None else min(n, max_part)
    for first in range(upper, 0, -1):
        for rest in _raw_partitions(n - first, first):
            yield (first,) + rest


def _raw_distinct_nonneg(n: int, m: int) -> Iterable[tuple[int, ...]]:
    if m == 0:
        if n == 0:
            yield ()
        return
    if n < (m * (m - 1)) // 2:
        return

    def _rec(rem: int, k: int, upper: int) -> Iterable[tuple[int, ...]]:
        if k == 0:
            if rem == 0:
                yield ()
            return
        if rem < (k * (k - 1)) // 2:
            return
        max_v = min(upper, rem - ((k - 1) * (k - 2)) // 2)
        for v in range(max_v, k - 2, -1):
            for tail in _rec(rem - v, k - 1, v - 1):
                yield (v,) + tail

    yield from _rec(n, m, n)


def _raw_superpartitions(n: int, m: int) -> list[tuple[tuple[int, ...], tuple[int, ...]]]:
    if n < 0 or m < 0:
        return []
    min_boxes = (m * (m - 1)) // 2
    if n < min_boxes:
        return []
    out: list[tuple[tuple[int, ...], tuple[int, ...]]] = []
    if m == 0:
        for b in _raw_partitions(n):
            out.append(((), b))
    else:
        for k in range(n, min_boxes - 1, -1):
            for f in _raw_distinct_nonneg(k, m):
                for b in _raw_partitions(n - k):
                    out.append((f, b))
    return out


# ---------------------------------------------------------------------------
# The Four Combinatorial Pieri Predicates (arXiv:1903.07777, Sec. 5.1)
# ---------------------------------------------------------------------------


def is_RMI(omega: Any, lam: Any, ferm: bool = True) -> tuple[int, Any] | None:
    """Test whether ``omega`` belongs to RMI(``lam``, ``Gamma``) (Compendium Sec. 5.1.1).

    Governs row multiplication of type I super-Schurs:
    - ``ferm=True``:  ``s_Lambda * p~_r = sum (-1)^{#below} s_Omega``
    - ``ferm=False``: ``s_Lambda * h_r  = sum s_Omega``

    Returns ``(sign, omega)`` if valid, else ``None``.
    """
    om_cells = _cells(omega)
    lam_cells = _cells(lam)
    if not lam_cells.issubset(om_cells):
        return None
    skew_star = om_cells - lam_cells
    # Horizontal r-strip: at most one added box per column
    if len(skew_star) != len({cell[1] for cell in skew_star}):
        return None

    om_all = _all_cells(omega)
    lam_all = _all_cells(lam)
    om_circles = om_all - om_cells
    lam_circles = lam_all - lam_cells
    valid_om_circles = list(om_circles)

    rightmost: tuple[int, int] | None = None
    if ferm:
        skew_cs = om_all - lam_all
        if not skew_cs:
            return None
        rightmost = max(skew_cs, key=lambda cell: cell[1])
        if rightmost not in om_circles:
            return None
        if len(skew_cs) != len({cell[1] for cell in skew_cs}):
            return None
        valid_om_circles.remove(rightmost)

    if len(valid_om_circles) != len(lam_circles):
        return None

    star_lam = _star(lam)
    # Circles in a superpartition have strictly increasing rows (and strictly
    # decreasing columns). Since each circle moves either horizontally in its
    # own row or down by 1 row, circles can never overtake each other: the
    # k-th circle from the top of Lambda must map to the k-th remaining circle
    # from the top of Omega.
    for (r, c), (s, d) in zip(sorted(lam_circles), sorted(valid_om_circles)):
        if s == r + 1 and d == c:
            # (iii) Vertical move down by 1 row in the same column
            continue
        if s == r and d == c:
            # Circle stays in place
            continue
        if s == r and d > c:
            # (i) First row: unrestricted rightward move
            if r == 1:
                continue
            # (ii) Row r > 1: must have a box in row r - 1 of ORIGINAL Lambda^*
            row_above_idx = r - 2
            if row_above_idx < len(star_lam) and d <= star_lam[row_above_idx]:
                continue
        return None

    if ferm:
        assert rightmost is not None
        below = sum(1 for c in om_circles if c[0] > rightmost[0])
        sign = -1 if (below & 1) else 1
    else:
        sign = 1
    return (sign, omega)


def is_CMI(omega: Any, lam: Any, ferm: bool = True) -> tuple[int, Any] | None:
    """Test whether ``omega`` belongs to CMI(``lam``, ``Gamma``) (Compendium Sec. 5.1.2).

    Governs column multiplication of type I super-Schurs:
    - ``ferm=True``:  ``s_Lambda * e~_r = sum (-1)^{#below} s_Omega``
    - ``ferm=False``: ``s_Lambda * e_r  = sum s_Omega``

    Diagrams in CMI are exact transposes of diagrams in RMI; the sign counts
    circles strictly below the added circle (the lowermost cell of
    ``Omega^(*) \\ Lambda^(*)``).
    """
    if is_RMI(_conjugate(omega), _conjugate(lam), ferm=ferm) is None:
        return None
    if ferm:
        om_all = _all_cells(omega)
        lam_all = _all_cells(lam)
        om_circles = om_all - _cells(omega)
        lowermost = max(om_all - lam_all, key=lambda cell: cell[0])
        below = sum(1 for c in om_circles if c[0] > lowermost[0])
        sign = -1 if (below & 1) else 1
    else:
        sign = 1
    return (sign, omega)


def is_RMII(omega: Any, lam: Any, ferm: bool = True) -> tuple[int, Any] | None:
    """Test whether ``omega`` belongs to RMII(``lam``, ``Gamma``) (Compendium Sec. 5.1.3).

    Governs row multiplication of dual type I super-Schurs ``s^*``:
    - ``ferm=True``:  ``s^*_Lambda * h~_r = sum (-1)^{#below} s^*_Omega``
    - ``ferm=False``: ``s^*_Lambda * h_r  = sum s^*_Omega``
    """
    om_cells = _cells(omega)
    lam_cells = _cells(lam)
    if not lam_cells.issubset(om_cells):
        return None
    skew_star = om_cells - lam_cells
    j_coords = sorted(cell[1] for cell in skew_star)
    if len(j_coords) != len(set(j_coords)):
        return None

    om_all = _all_cells(omega)
    lam_all = _all_cells(lam)
    om_circles = om_all - om_cells
    lam_circles = sorted(lam_all - lam_cells, reverse=True)
    valid_om_circles = list(om_circles)
    om_circle_rows = [c[0] for c in valid_om_circles]
    added_rows = {cell[0] for cell in skew_star}

    for circ in lam_circles:
        row_i = circ[0]
        if row_i not in added_rows and row_i in om_circle_rows:
            if circ not in valid_om_circles:
                return None
            valid_om_circles.remove(circ)
        elif row_i in added_rows and (row_i + 1) in om_circle_rows:
            the_circ = next(c for c in valid_om_circles if c[0] == row_i + 1)
            valid_om_circles.remove(the_circ)
        else:
            return None
        om_circle_rows = [c[0] for c in valid_om_circles]

    if ferm:
        if len(valid_om_circles) != 1:
            return None
        added_circ = valid_om_circles[0]
        # No new box in the column of the added circle
        if added_circ[1] in j_coords:
            return None
        # Every column strictly to the left of the added circle must have a new box
        if j_coords[: added_circ[1] - 1] != list(range(1, added_circ[1])):
            return None
        below = sum(1 for c in om_circles if c[0] > added_circ[0])
        sign = -1 if (below & 1) else 1
    else:
        if valid_om_circles:
            return None
        sign = 1
    return (sign, omega)


def is_CMII(omega: Any, lam: Any, ferm: bool = True) -> tuple[int, Any] | None:
    """Test whether ``omega`` belongs to CMII(``lam``, ``Gamma``) (Compendium Sec. 5.1.4).

    Governs column multiplication of dual type I super-Schurs ``s^*``:
    - ``ferm=True``:  ``s^*_Lambda * (e~_0 e_r) = sum (-1)^{#below} s^*_Omega``
    - ``ferm=False``: ``s^*_Lambda * e_r        = sum s^*_Omega``
    """
    om_cells = _cells(omega)
    lam_cells = _cells(lam)
    if not lam_cells.issubset(om_cells):
        return None
    skew_star = om_cells - lam_cells
    # Vertical r-strip: at most one added box per row
    added_rows = [cell[0] for cell in skew_star]
    if len(added_rows) != len(set(added_rows)):
        return None
    added_row_set = set(added_rows)

    om_all = _all_cells(omega)
    lam_all = _all_cells(lam)
    om_circles = sorted(om_all - om_cells)
    lam_circles = sorted(lam_all - lam_cells)

    lam_circ_rows = [c[0] for c in lam_circles]
    lam_circ_row_set = set(lam_circ_rows)
    expected_rows: list[int] = []
    for row_i in lam_circ_rows:
        cur = row_i
        # Adding a bosonic box to a fermionic row bumps its circle repeatedly
        # through subsequent bosonic rows that also received a box.
        while cur in added_row_set:
            cur += 1
            if cur in lam_circ_row_set:
                return None
        if cur in expected_rows:
            return None
        expected_rows.append(cur)

    om_circ_rows = [c[0] for c in om_circles]
    if ferm:
        # First column of Omega must be fermionic (0 in Omega^a)
        col1_circles = [c for c in om_circles if c[1] == 1]
        if len(col1_circles) != 1:
            return None
        new_circ_row = col1_circles[0][0]
        if new_circ_row in expected_rows:
            return None
        if om_circ_rows != sorted(expected_rows + [new_circ_row]):
            return None
        below = sum(1 for r_x in om_circ_rows if r_x > new_circ_row)
        sign = -1 if (below & 1) else 1
    else:
        if om_circ_rows != sorted(expected_rows):
            return None
        sign = 1
    return (sign, omega)


# ---------------------------------------------------------------------------
# Single-step Pieri multiplications on a superpartition
# ---------------------------------------------------------------------------


def row_mult_RMI(
    spart: Any,
    row: int,
    ferm: bool = False,
    sector_generator: Callable[[int, int], Iterable[Any]] | None = None,
) -> dict[Any, int]:
    """Compute ``s_spart * p~_row`` (``ferm=True``) or ``s_spart * h_row`` (``ferm=False``)."""
    n, m = _sector(spart)
    gen = sector_generator or _default_sector_generator(spart)
    candidates = gen(n + row, m + (1 if ferm else 0))
    out: dict[Any, int] = {}
    for omega in candidates:
        res = is_RMI(omega, spart, ferm=bool(ferm))
        if res is not None:
            out[res[1]] = res[0]
    return out


def col_mult_CMI(
    spart: Any,
    col: int,
    ferm: bool = False,
    sector_generator: Callable[[int, int], Iterable[Any]] | None = None,
) -> dict[Any, int]:
    """Compute ``s_spart * e~_col`` (``ferm=True``) or ``s_spart * e_col`` (``ferm=False``)."""
    n, m = _sector(spart)
    gen = sector_generator or _default_sector_generator(spart)
    candidates = gen(n + col, m + (1 if ferm else 0))
    out: dict[Any, int] = {}
    for omega in candidates:
        res = is_CMI(omega, spart, ferm=bool(ferm))
        if res is not None:
            out[res[1]] = res[0]
    return out


def row_mult_RMII(
    spart: Any,
    row: int,
    ferm: bool = False,
    sector_generator: Callable[[int, int], Iterable[Any]] | None = None,
) -> dict[Any, int]:
    """Compute ``s^*_spart * h~_row`` (``ferm=True``) or ``s^*_spart * h_row`` (``ferm=False``)."""
    n, m = _sector(spart)
    gen = sector_generator or _default_sector_generator(spart)
    candidates = gen(n + row, m + (1 if ferm else 0))
    out: dict[Any, int] = {}
    for omega in candidates:
        res = is_RMII(omega, spart, ferm=bool(ferm))
        if res is not None:
            out[res[1]] = res[0]
    return out


def col_mult_CMII(
    spart: Any,
    col: int,
    ferm: bool = False,
    sector_generator: Callable[[int, int], Iterable[Any]] | None = None,
) -> dict[Any, int]:
    """Compute ``s^*_spart * (e~_0 e_col)`` (``ferm=True``) or ``s^*_spart * e_col`` (``ferm=False``)."""
    n, m = _sector(spart)
    gen = sector_generator or _default_sector_generator(spart)
    candidates = gen(n + col, m + (1 if ferm else 0))
    out: dict[Any, int] = {}
    for omega in candidates:
        res = is_CMII(omega, spart, ferm=bool(ferm))
        if res is not None:
            out[res[1]] = res[0]
    return out


def sbar_etilde_rmul(
    spart: Any,
    r: int,
    sector_generator: Callable[[int, int], Iterable[Any]] | None = None,
) -> dict[Any, int]:
    """Compute ``sbar_spart * e~_r`` in the ``sbar`` basis.

    Derived by applying ``hat{omega}`` to ``s^*_{Lambda'} * h~_r`` using
    ``sbar_Lambda = (-1)^{m(m-1)/2} hat{omega}(s^*_{Lambda'})`` and
    ``hat{omega}(h~_r) = e~_r``, which contributes an exact factor ``(-1)^m``.
    """
    _, m = _sector(spart)
    sign_m = -1 if (m & 1) else 1
    rmii = row_mult_RMII(_conjugate(spart), r, ferm=True, sector_generator=sector_generator)
    return {_conjugate(omega): sign_m * coeff for omega, coeff in rmii.items()}


def sbar_e_rmul(
    spart: Any,
    r: int,
    sector_generator: Callable[[int, int], Iterable[Any]] | None = None,
) -> dict[Any, int]:
    """Compute ``sbar_spart * e_r`` in the ``sbar`` basis via RMII + conjugation."""
    rmii = row_mult_RMII(_conjugate(spart), r, ferm=False, sector_generator=sector_generator)
    return {_conjugate(omega): coeff for omega, coeff in rmii.items()}


def sbarstar_ptilde_rmul(
    spart: Any,
    r: int,
    sector_generator: Callable[[int, int], Iterable[Any]] | None = None,
) -> dict[Any, int]:
    """Compute ``sbar^*_spart * p~_r`` in the ``sbar^*`` basis.

    Derived by applying ``hat{omega}`` to ``s_{Lambda'} * p~_r`` using
    ``sbar^*_Lambda = (-1)^{m(m-1)/2} hat{omega}(s_{Lambda'})`` and
    ``hat{omega}(p~_r) = (-1)^r p~_r``, which contributes ``(-1)^{m + r}``.
    """
    _, m = _sector(spart)
    sign_mr = -1 if ((m + r) & 1) else 1
    rmi = row_mult_RMI(_conjugate(spart), r, ferm=True, sector_generator=sector_generator)
    return {_conjugate(omega): sign_mr * coeff for omega, coeff in rmi.items()}


def sbarstar_e_rmul(
    spart: Any,
    r: int,
    sector_generator: Callable[[int, int], Iterable[Any]] | None = None,
) -> dict[Any, int]:
    """Compute ``sbar^*_spart * e_r`` in the ``sbar^*`` basis via RMI + conjugation."""
    rmi = row_mult_RMI(_conjugate(spart), r, ferm=False, sector_generator=sector_generator)
    return {_conjugate(omega): coeff for omega, coeff in rmi.items()}


# ---------------------------------------------------------------------------
# Pure-Python Bosonic (m = 0) Classical -> Schur Expansion Helpers
# (Murnaghan-Nakayama for p -> s, horizontal Pieri for h -> s, vertical for e -> s)
# ---------------------------------------------------------------------------


def _murnaghan_nakayama_step(part: tuple[int, ...], r: int) -> dict[tuple[int, ...], int]:
    """Add all border strips (rim hooks) of size ``r`` to bosonic partition ``part``.

    Uses the standard Frobenius / Maya diagram representation: adding a rim
    hook of length ``r`` corresponds to moving a single bead ``r`` steps to the
    right into an empty slot, with sign ``(-1)^{# beads jumped over}``.
    """
    if r == 0:
        return {part: 1}
    # Encode partition lambda of length L in shifted Maya coordinates:
    # beta_i = lambda_i + L + r - i for i = 1..L, plus L_pad trailing empty rows (lambda=0)
    k = len(part) + r
    padded = list(part) + [0] * r
    beads = [padded[i] + (k - 1 - i) for i in range(k)]
    bead_set = set(beads)

    out: dict[tuple[int, ...], int] = {}
    for idx, pos in enumerate(beads):
        new_pos = pos + r
        if new_pos in bead_set:
            continue
        # Count beads strictly between pos and new_pos (height - 1 of the rim hook)
        jumped = sum(1 for b in beads if pos < b < new_pos)
        sign = -1 if (jumped & 1) else 1
        new_beads = sorted((b if j != idx else new_pos for j, b in enumerate(beads)), reverse=True)
        new_part = tuple(v for j, b in enumerate(new_beads) if (v := b - (k - 1 - j)) > 0)
        out[new_part] = out.get(new_part, 0) + sign
    return {p_key: c for p_key, c in out.items() if c != 0}


def _bosonic_h_step(part: tuple[int, ...], r: int) -> dict[tuple[int, ...], int]:
    """Add all horizontal ``r``-strips to ordinary partition ``part``."""
    if r == 0:
        return {part: 1}
    out: dict[tuple[int, ...], int] = {}

    def _rec(row: int, rem: int, max_new: int | None, acc: list[int]) -> None:
        if rem == 0:
            tail = list(part[row:])
            res = tuple(x for x in (acc + tail) if x > 0)
            out[res] = out.get(res, 0) + 1
            return
        cur = part[row] if row < len(part) else 0
        # Row can grow from cur up to min(cur + rem, max_new)
        upper = cur + rem if max_new is None else min(cur + rem, max_new)
        if row >= len(part):
            # All remaining rows have cur == 0; horizontal strip adds at most
            # min(rem, max_new) to this new row and 0 to further rows
            if max_new is None or rem <= max_new:
                res = tuple(acc + [rem])
                out[res] = out.get(res, 0) + 1
            return
        for new_len in range(cur, upper + 1):
            added = new_len - cur
            # Next row cannot exceed old length of current row (horizontal strip!)
            _rec(row + 1, rem - added, cur, acc + [new_len])

    _rec(0, r, None, [])
    return out


def _bosonic_e_step(part: tuple[int, ...], r: int) -> dict[tuple[int, ...], int]:
    """Add all vertical ``r``-strips to ordinary partition ``part``."""
    if r == 0:
        return {part: 1}
    out: dict[tuple[int, ...], int] = {}

    def _rec(row: int, rem: int, prev_new: int | None, acc: list[int]) -> None:
        if rem == 0:
            res = tuple(x for x in (acc + list(part[row:])) if x > 0)
            out[res] = out.get(res, 0) + 1
            return
        if row >= len(part):
            # Must place all remaining `rem` boxes as 1s in consecutive new rows
            if prev_new is None or prev_new >= 1:
                res = tuple(acc + [1] * rem)
                out[res] = out.get(res, 0) + 1
            return
        cur = part[row]
        # Option 1: add 0 boxes to this row
        if prev_new is None or cur <= prev_new:
            _rec(row + 1, rem, cur, acc + [cur])
        # Option 2: add 1 box to this row
        if prev_new is None or cur + 1 <= prev_new:
            _rec(row + 1, rem - 1, cur + 1, acc + [cur + 1])

    _rec(0, r, None, [])
    return out


def bosonic_classical_to_schur(basis: str, bos_parts: Sequence[int]) -> dict[tuple[int, ...], int]:
    """Expand ordinary bosonic ``p_mu``, ``h_mu``, or ``e_mu`` in standard Schur ``s_nu``."""
    step_map = {
        "p": _murnaghan_nakayama_step,
        "h": _bosonic_h_step,
        "e": _bosonic_e_step,
    }
    if basis not in step_map:
        raise ValueError(f"Expected bosonic basis in {{'p', 'h', 'e'}}, got {basis!r}")
    step_fn = step_map[basis]
    cur: dict[tuple[int, ...], int] = {(): 1}
    for r in bos_parts:
        nxt: dict[tuple[int, ...], int] = {}
        for part, coeff in cur.items():
            for new_part, mult in step_fn(part, int(r)).items():
                val = nxt.get(new_part, 0) + coeff * mult
                if val:
                    nxt[new_part] = val
                elif new_part in nxt:
                    del nxt[new_part]
        cur = nxt
    return cur


# ---------------------------------------------------------------------------
# Direct Classical -> Super-Schur Expansions via Pieri Rules
# ---------------------------------------------------------------------------


def _apply_pieri_step(
    expr: Mapping[Any, int],
    step_fn: Callable[[Any], Mapping[Any, int]],
) -> dict[Any, int]:
    out: dict[Any, int] = {}
    for sp_k, coeff in expr.items():
        if coeff == 0:
            continue
        for omega, mult in step_fn(sp_k).items():
            val = out.get(omega, 0) + coeff * mult
            if val:
                out[omega] = val
            elif omega in out:
                del out[omega]
    return out


def expand_p_in_s(
    spart: Any,
    sector_generator: Callable[[int, int], Iterable[Any]] | None = None,
    bosonic_p_to_s: Callable[[Sequence[int]], Mapping[tuple[int, ...], int]] | None = None,
) -> dict[Any, int]:
    """Expand ``p_spart`` directly into the type-I super-Schur basis ``s`` using RMI."""
    gen = sector_generator or _default_sector_generator(spart)
    bos_fn = bosonic_p_to_s or (lambda mu: bosonic_classical_to_schur("p", mu))
    cur: dict[Any, int] = {
        _make_same_type(spart, (), part): int(coeff)
        for part, coeff in bos_fn(_bosonic_parts(spart)).items()
        if coeff != 0
    }
    for r in _fermionic_parts(spart):
        cur = _apply_pieri_step(cur, lambda sp_k, r=r: row_mult_RMI(sp_k, r, ferm=True, sector_generator=gen))
    return cur


def expand_h_in_sstar(
    spart: Any,
    sector_generator: Callable[[int, int], Iterable[Any]] | None = None,
    bosonic_h_to_s: Callable[[Sequence[int]], Mapping[tuple[int, ...], int]] | None = None,
) -> dict[Any, int]:
    """Expand ``h_spart`` directly into the dual super-Schur basis ``s^*`` using RMII."""
    gen = sector_generator or _default_sector_generator(spart)
    bos_fn = bosonic_h_to_s or (lambda mu: bosonic_classical_to_schur("h", mu))
    cur: dict[Any, int] = {
        _make_same_type(spart, (), part): int(coeff)
        for part, coeff in bos_fn(_bosonic_parts(spart)).items()
        if coeff != 0
    }
    for r in _fermionic_parts(spart):
        cur = _apply_pieri_step(cur, lambda sp_k, r=r: row_mult_RMII(sp_k, r, ferm=True, sector_generator=gen))
    return cur


def expand_e_in_sbar(
    spart: Any,
    sector_generator: Callable[[int, int], Iterable[Any]] | None = None,
    bosonic_e_to_s: Callable[[Sequence[int]], Mapping[tuple[int, ...], int]] | None = None,
) -> dict[Any, int]:
    """Expand ``e_spart`` directly into the type-II super-Schur basis ``sbar`` via RMII + conjugation."""
    gen = sector_generator or _default_sector_generator(spart)
    bos_fn = bosonic_e_to_s or (lambda mu: bosonic_classical_to_schur("e", mu))
    cur: dict[Any, int] = {
        _make_same_type(spart, (), part): int(coeff)
        for part, coeff in bos_fn(_bosonic_parts(spart)).items()
        if coeff != 0
    }
    for r in _fermionic_parts(spart):
        cur = _apply_pieri_step(cur, lambda sp_k, r=r: sbar_etilde_rmul(sp_k, r, sector_generator=gen))
    return cur


def expand_p_in_sbarstar(
    spart: Any,
    sector_generator: Callable[[int, int], Iterable[Any]] | None = None,
    bosonic_p_to_s: Callable[[Sequence[int]], Mapping[tuple[int, ...], int]] | None = None,
) -> dict[Any, int]:
    """Expand ``p_spart`` directly into ``sbar^*`` via RMI + conjugation with exact ``(-1)^{m+r}`` sign."""
    gen = sector_generator or _default_sector_generator(spart)
    bos_fn = bosonic_p_to_s or (lambda mu: bosonic_classical_to_schur("p", mu))
    cur: dict[Any, int] = {
        _make_same_type(spart, (), part): int(coeff)
        for part, coeff in bos_fn(_bosonic_parts(spart)).items()
        if coeff != 0
    }
    for r in _fermionic_parts(spart):
        cur = _apply_pieri_step(cur, lambda sp_k, r=r: sbarstar_ptilde_rmul(sp_k, r, sector_generator=gen))
    return cur


# ---------------------------------------------------------------------------
# Exact Rational Matrix Inversion & Sector Transition Tables (No Triangularity Bug!)
# ---------------------------------------------------------------------------


def invert_rational_matrix(matrix: Sequence[Sequence[int | Fraction]]) -> list[list[Fraction]]:
    """Exact Gauss-Jordan matrix inversion over ``fractions.Fraction``."""
    n = len(matrix)
    if n == 0:
        return []
    aug = [
        [Fraction(matrix[i][j]) for j in range(n)]
        + [Fraction(1 if i == j else 0) for j in range(n)]
        for i in range(n)
    ]
    for col in range(n):
        pivot = None
        for row in range(col, n):
            if aug[row][col] != 0:
                pivot = row
                break
        if pivot is None:
            raise ValueError("Singular transition matrix cannot be inverted.")
        if pivot != col:
            aug[col], aug[pivot] = aug[pivot], aug[col]
        piv_val = aug[col][col]
        aug[col] = [x / piv_val for x in aug[col]]
        for row in range(n):
            if row == col:
                continue
            factor = aug[row][col]
            if factor != 0:
                aug[row] = [aug[row][k] - factor * aug[col][k] for k in range(2 * n)]
    return [row[n:] for row in aug]


def build_pieri_sector_transitions(
    sparts: Sequence[Any],
    kind: str,
    sector_generator: Callable[[int, int], Iterable[Any]] | None = None,
    bosonic_expand_fn: Callable[[Sequence[int]], Mapping[tuple[int, ...], int]] | None = None,
) -> tuple[dict[Any, dict[Any, Fraction]], dict[Any, dict[Any, Fraction]]]:
    """Compute exact forward and inverse Pieri transition dicts for a sector.

    ``kind`` must be one of:
    - ``"p_to_s"``        -> returns ``(p -> s, s -> p)``
    - ``"h_to_sstar"``    -> returns ``(h -> s*, s* -> h)``
    - ``"e_to_sbar"``     -> returns ``(e -> sbar, sbar -> e)``
    - ``"p_to_sbarstar"`` -> returns ``(p -> sbar*, sbar* -> p)``

    Uses direct full-matrix inversion over ``QQ`` so non-triangular bases
    (``s*``, ``sbar*``, and cross-Schur maps) are handled accurately without
    triggering the triangularity bug of commit ``9062893``.
    """
    expanders = {
        "p_to_s": expand_p_in_s,
        "h_to_sstar": expand_h_in_sstar,
        "e_to_sbar": expand_e_in_sbar,
        "p_to_sbarstar": expand_p_in_sbarstar,
    }
    if kind not in expanders:
        raise ValueError(f"Unknown Pieri transition kind {kind!r}; expected one of {tuple(expanders)}")
    expander = expanders[kind]
    sp_list = list(sparts)
    idx = {sp: i for i, sp in enumerate(sp_list)}
    n = len(sp_list)
    mat: list[list[Fraction]] = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    fwd: dict[Any, dict[Any, Fraction]] = {}
    for r, sp_k in enumerate(sp_list):
        raw = expander(sp_k, sector_generator, bosonic_expand_fn)
        row_d: dict[Any, Fraction] = {}
        for tgt, c in raw.items():
            fc = Fraction(c)
            if fc != 0:
                row_d[tgt] = fc
                mat[r][idx[tgt]] = fc
        fwd[sp_k] = row_d

    inv_mat = invert_rational_matrix(mat)
    inv: dict[Any, dict[Any, Fraction]] = {}
    for r, sp_k in enumerate(sp_list):
        inv[sp_k] = {
            sp_list[c_idx]: inv_mat[r][c_idx]
            for c_idx in range(n)
            if inv_mat[r][c_idx] != 0
        }
    return fwd, inv
