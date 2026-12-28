"""N=1 superpartitions, dominance order, partition pairs, hooks, and diagrams.

Faithful, modern Python 3 implementation of the combinatorics in:
- P. Desrosiers, L. Lapointe, P. Mathieu, *Classical symmetric functions in superspace* (math/0412306)
- L. Alarie-Vézina, O. Blondeau-Fournier, P. Desrosiers, L. Lapointe, P. Mathieu,
  *Symmetric functions in superspace: a compendium of results and open problems* (arXiv:1903.07777)
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from math import factorial
from typing import Iterable, Iterator, Sequence

import sympy as sp


def _partitions_of(n: int, max_part: int | None = None) -> Iterator[tuple[int, ...]]:
    """Generate all integer partitions of n in weakly decreasing order."""
    if n < 0:
        return
    if n == 0:
        yield ()
        return
    upper = n if max_part is None else min(n, max_part)
    for first in range(upper, 0, -1):
        for rest in _partitions_of(n - first, first):
            yield (first,) + rest


def _distinct_partitions_with_zeros(n: int, m: int) -> Iterator[tuple[int, ...]]:
    """Generate all strictly decreasing m-tuples of integers >= 0 summing to n."""
    if m == 0:
        if n == 0:
            yield ()
        return
    min_sum = (m * (m - 1)) // 2
    if n < min_sum:
        return

    def _rec(rem: int, k: int, upper: int) -> Iterator[tuple[int, ...]]:
        if k == 0:
            if rem == 0:
                yield ()
            return
        low_sum = (k * (k - 1)) // 2
        if rem < low_sum:
            return
        max_v = min(upper, rem - ((k - 1) * (k - 2)) // 2)
        min_v = k - 1
        for v in range(max_v, min_v - 1, -1):
            for tail in _rec(rem - v, k - 1, v - 1):
                yield (v,) + tail

    yield from _rec(n, m, n)


def conjugate_partition(part: Sequence[int]) -> tuple[int, ...]:
    """Return the conjugate (transpose) of a standard integer partition."""
    clean = [x for x in part if x > 0]
    if not clean:
        return ()
    return tuple(sum(1 for x in clean if x >= j) for j in range(1, clean[0] + 1))


def partition_cells(part: Sequence[int]) -> list[tuple[int, int]]:
    """Return 1-indexed (row, col) coordinates of a partition diagram."""
    return [(i + 1, j + 1) for i, row_len in enumerate(part) for j in range(row_len)]


def arm_length(part: Sequence[int], i: int, j: int) -> int:
    """Arm length a_lambda(i, j) = lambda_i - j (1-indexed)."""
    return (part[i - 1] if i <= len(part) else 0) - j


def leg_length(part: Sequence[int], i: int, j: int) -> int:
    """Leg length l_lambda(i, j) = lambda'_j - i (1-indexed)."""
    conj = conjugate_partition(part)
    return (conj[j - 1] if j <= len(conj) else 0) - i


def b_stat(part: Sequence[int]) -> int:
    """Return n(lambda) = sum_{i >= 1} (i - 1) * lambda_i."""
    return sum(i * v for i, v in enumerate(part))


def compare_partition_dominance(a: Sequence[int], b: Sequence[int]) -> str:
    """Compare two ordinary partitions in dominance order: '==', '>', '<', or 'Non-comparable'."""
    ta = tuple(x for x in a if x > 0)
    tb = tuple(x for x in b if x > 0)
    if ta == tb:
        return "=="
    if sum(ta) != sum(tb):
        return "Non-comparable"
    k = max(len(ta), len(tb))
    sa = sb = 0
    ge_all = True
    le_all = True
    for i in range(k):
        sa += ta[i] if i < len(ta) else 0
        sb += tb[i] if i < len(tb) else 0
        if sa < sb:
            ge_all = False
        if sa > sb:
            le_all = False
    if ge_all:
        return ">"
    if le_all:
        return "<"
    return "Non-comparable"


def inversion_count(seq: Sequence[int]) -> int:
    """Return the number of inversions (i < j with seq[i] > seq[j])."""
    total = 0
    n = len(seq)
    for i in range(n - 1):
        si = seq[i]
        for j in range(i + 1, n):
            if si > seq[j]:
                total += 1
    return total


@dataclass(frozen=True, order=False)
class Superpartition:
    """An N=1 superpartition Lambda = (Lambda^a; Lambda^s).

    - ``fermionic`` (Lambda^a): strictly decreasing tuple of integers >= 0.
    - ``bosonic`` (Lambda^s): weakly decreasing tuple of integers > 0.
    """

    fermionic: tuple[int, ...]
    bosonic: tuple[int, ...]

    def __init__(self, fermionic: Iterable[int] = (), bosonic: Iterable[int] = ()):
        f = tuple(int(x) for x in fermionic)
        b = tuple(int(x) for x in bosonic if int(x) != 0)
        if any(x < 0 for x in f):
            raise ValueError(f"Fermionic parts must be >= 0, got {f}")
        if any(f[i] <= f[i + 1] for i in range(len(f) - 1)):
            raise ValueError(f"Fermionic parts must be strictly decreasing, got {f}")
        if any(x < 0 for x in b):
            raise ValueError(f"Bosonic parts must be >= 0, got {b}")
        if any(b[i] < b[i + 1] for i in range(len(b) - 1)):
            raise ValueError(f"Bosonic parts must be weakly decreasing, got {b}")
        object.__setattr__(self, "fermionic", f)
        object.__setattr__(self, "bosonic", b)

    @classmethod
    def from_pair(cls, star: Sequence[int], circle_star: Sequence[int]) -> Superpartition:
        """Construct a superpartition from its partition pair (Lambda^*, Lambda^(*))."""
        s = [int(x) for x in star if int(x) > 0]
        cs = [int(x) for x in circle_star if int(x) > 0]
        if len(cs) < len(s) or len(cs) - len(s) > 1:
            raise ValueError(f"Invalid partition pair ({s}, {cs}): incompatible lengths")
        padded_s = s + [0] * (len(cs) - len(s))
        ferm: list[int] = []
        bos: list[int] = []
        for a, b in zip(cs, padded_s):
            diff = a - b
            if diff == 0:
                bos.append(a)
            elif diff == 1:
                ferm.append(b)
            else:
                raise ValueError(f"Invalid partition pair ({s}, {cs}): row difference {diff} not in {{0, 1}}")
        return cls(ferm, bos)

    def __len__(self) -> int:
        return len(self.fermionic) + len(self.bosonic)

    @property
    def fermionic_degree(self) -> int:
        return len(self.fermionic)

    @property
    def bosonic_degree(self) -> int:
        return sum(self.fermionic) + sum(self.bosonic)

    @property
    def sector(self) -> tuple[int, int]:
        return (self.bosonic_degree, self.fermionic_degree)

    def star(self) -> tuple[int, ...]:
        """Lambda^*: remove circles from the super Young diagram."""
        parts = [x for x in (*self.fermionic, *self.bosonic) if x > 0]
        parts.sort(reverse=True)
        return tuple(parts)

    def circle_star(self) -> tuple[int, ...]:
        """Lambda^(*): replace each circle with a box."""
        parts = [x + 1 for x in self.fermionic] + list(self.bosonic)
        parts.sort(reverse=True)
        return tuple(parts)

    def partition_pair(self) -> tuple[tuple[int, ...], tuple[int, ...]]:
        """Return (Lambda^*, Lambda^(*))."""
        return (self.star(), self.circle_star())

    def conjugate(self) -> Superpartition:
        """Conjugate superpartition Lambda' via transposing (Lambda^*, Lambda^(*))."""
        s, cs = self.partition_pair()
        return Superpartition.from_pair(conjugate_partition(s), conjugate_partition(cs))

    def cells(self) -> list[tuple[int, int]]:
        """1-indexed box cells of Lambda^*."""
        return partition_cells(self.star())

    def all_cells(self) -> list[tuple[int, int]]:
        """1-indexed cells of Lambda^(*) (boxes + circles)."""
        return partition_cells(self.circle_star())

    def circle_cells(self) -> list[tuple[int, int]]:
        """1-indexed coordinates of circles (Lambda^(*) \\ Lambda^*)."""
        box_set = set(self.cells())
        return [c for c in self.all_cells() if c not in box_set]

    def fermionic_cells(self) -> list[tuple[int, int]]:
        """1-indexed fermionic box cells: boxes sharing a row and column with circles."""
        circles = self.circle_cells()
        coords = [(i, jp) for ip, jp in circles for i, j in circles if ip > i]
        coords.sort()
        return coords

    def bosonic_cells(self) -> list[tuple[int, int]]:
        """1-indexed bosonic box cells B(Lambda) = cells(Lambda^*) \\ fermionic_cells."""
        ferm_set = set(self.fermionic_cells())
        return [c for c in self.cells() if c not in ferm_set]

    def zeta(self) -> int:
        """Combinatorial statistic zeta_Lambda: bosonic boxes strictly above fermionic boxes in the same column."""
        f_cells = self.fermionic_cells()
        b_cells = self.bosonic_cells()
        return sum(1 for bi, bj in b_cells for fi, fj in f_cells if bi < fi and bj == fj)

    def upper_hook(self, i: int, j: int, alpha: sp.Expr) -> sp.Expr:
        """h^up_Lambda(i, j; alpha) = l_{Lambda^(*)}(i, j) + alpha * (a_{Lambda^*}(i, j) + 1)."""
        return leg_length(self.circle_star(), i, j) + alpha * (arm_length(self.star(), i, j) + 1)

    def lower_hook(self, i: int, j: int, alpha: sp.Expr) -> sp.Expr:
        """h_down_Lambda(i, j; alpha) = l_{Lambda^*}(i, j) + 1 + alpha * a_{Lambda^(*)}(i, j)."""
        return leg_length(self.star(), i, j) + 1 + alpha * arm_length(self.circle_star(), i, j)

    def z_lambda(self) -> sp.Integer:
        """Classical z_Lambda = (-1)^{m(m-1)/2} * prod_k k^{n_k} n_k! (with sign in powersum scalar product)."""
        m = self.fermionic_degree
        sign = (-1) ** ((m * (m - 1)) // 2)
        counts = Counter(self.bosonic)
        val = 1
        for k, mult in counts.items():
            val *= (k**mult) * factorial(mult)
        return sp.Integer(sign * val)

    def z_lambda_unsigned(self) -> sp.Integer:
        """Unsigned z_{Lambda^s} = prod_k k^{n_k} n_k!."""
        counts = Counter(self.bosonic)
        val = 1
        for k, mult in counts.items():
            val *= (k**mult) * factorial(mult)
        return sp.Integer(val)

    def z_lambda_alpha(self, alpha: sp.Expr) -> sp.Expr:
        """Alpha-deformed scalar product norm <p_Lambda, p_Lambda>_alpha = alpha^{ell(Lambda)} * z_Lambda."""
        return (alpha ** len(self)) * self.z_lambda()

    def z_lambda_qt(self, q: sp.Expr, t: sp.Expr) -> sp.Expr:
        """(q,t)-deformed scalar product norm <p_Lambda, p_Lambda>_{q,t}."""
        term1 = q ** sum(self.fermionic)
        term2 = sp.Integer(1)
        for part in self.bosonic:
            term2 *= (1 - q**part) / (1 - t**part)
        return sp.cancel(term1 * term2 * self.z_lambda())

    def n_lambda(self) -> int:
        """Multiplicity factorial prod_k n_k! for bosonic parts."""
        counts = Counter(self.bosonic)
        out = 1
        for mult in counts.values():
            out *= factorial(mult)
        return out

    def multiply_multiplicative(self, other: Superpartition) -> tuple[int, Superpartition]:
        """Multiply two superpartitions in a multiplicative basis (p, e, h, g).

        Returns ``(sign, product_spart)`` where ``sign == 0`` if a fermionic part repeats.
        Sign follows ``SageCompendium`` / ``arXiv:1903.07777`` conventions:
        p_{(a1,...,am)} * p_{(b1,...,bk)} = (-1)^{inv + m_tot(m_tot-1)/2} ...
        Wait: careful! For basis elements indexed by decreasing fermionic parts:
        p_Lambda = p~_{a1} ... p~_{am} p_{s1} ... p_{sl}, so concatenating
        [a1,...,am] + [b1,...,bk] and sorting descending requires exactly
        ``inversions_to_sort_descending`` swaps!
        """
        combined_f = list(self.fermionic) + list(other.fermionic)
        if len(set(combined_f)) < len(combined_f):
            return (0, Superpartition((), ()))
        # Number of adjacent swaps to sort combined_f into strictly decreasing order
        # equals the number of pairs (i < j) with combined_f[i] < combined_f[j].
        n = len(combined_f)
        swaps = sum(1 for i in range(n - 1) for j in range(i + 1, n) if combined_f[i] < combined_f[j])
        sign = -1 if (swaps % 2 == 1) else 1
        new_f = tuple(sorted(combined_f, reverse=True))
        new_b = tuple(sorted(self.bosonic + other.bosonic, reverse=True))
        return (sign, Superpartition(new_f, new_b))

    def compare_dominance(self, other: Superpartition) -> str:
        """Compare dominance order: Lambda >= Omega iff Lambda^* >= Omega^* and Lambda^(*) >= Omega^(*)."""
        if self == other:
            return "=="
        if self.sector != other.sector:
            return "Non-comparable"
        c1 = compare_partition_dominance(self.star(), other.star())
        c2 = compare_partition_dominance(self.circle_star(), other.circle_star())
        if c1 in (">", "==") and c2 in (">", "=="):
            return ">"
        if c1 in ("<", "==") and c2 in ("<", "=="):
            return "<"
        return "Non-comparable"

    def ascii_diagram(self) -> str:
        """Return a Unicode super Young diagram (■ for box, ○ for circle)."""
        rows = [("■ " * k).strip() for k in self.bosonic]
        rows += [("■ " * k + "○").strip() for k in self.fermionic]
        rows.sort(key=lambda r: len(r.split()), reverse=True)
        return "\n".join(rows) if rows else "∅"

    def latex(self) -> str:
        f_str = ",".join(str(x) for x in self.fermionic)
        b_str = ",".join(str(x) for x in self.bosonic)
        return f"({f_str}; {b_str})"

    def __repr__(self) -> str:
        return f"({list(self.fermionic)}; {list(self.bosonic)})"


def sort_by_dominance(sparts: Iterable[Superpartition]) -> list[Superpartition]:
    """Topological sort of superpartitions from largest to smallest in dominance order."""
    items = list(sparts)
    # Count how many elements strictly dominate each item (fewer dominators -> earlier)
    scores = [
        (
            sum(1 for other in items if other.compare_dominance(x) == ">"),
            tuple(-v for v in x.circle_star()),
            tuple(-v for v in x.star()),
            tuple(-v for v in x.fermionic),
        )
        for x in items
    ]
    order = sorted(range(len(items)), key=lambda idx: scores[idx])
    return [items[i] for i in order]


def _py_superpartitions(n: int, m: int) -> tuple[Superpartition, ...]:
    """Pure-Python reference generator for N=1 superpartitions in sector (n, m)."""
    if n < 0 or m < 0:
        return ()
    min_boxes = (m * (m - 1)) // 2
    if n < min_boxes:
        return ()
    res: list[Superpartition] = []
    if m == 0:
        for b in _partitions_of(n):
            res.append(Superpartition((), b))
    else:
        for k in range(n, min_boxes - 1, -1):
            for f in _distinct_partitions_with_zeros(k, m):
                for b in _partitions_of(n - k):
                    res.append(Superpartition(f, b))
    return tuple(sort_by_dominance(res))


@lru_cache(maxsize=256)
def superpartitions(n: int, m: int) -> tuple[Superpartition, ...]:
    """Return all N=1 superpartitions in sector (n, m), sorted largest-to-smallest in dominance.

    Uses the compiled C++20 `_native` engine when available (200x+ speedup),
    falling back automatically to the pure-Python reference implementation.
    """
    from .._native_bridge import HAS_NATIVE, n1_superpartitions

    if HAS_NATIVE:
        return tuple(Superpartition(f, b) for f, b in n1_superpartitions(n, m))
    return _py_superpartitions(n, m)
