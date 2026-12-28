"""Combinatorics of N=1 superpartitions for SageMath 9-10+ (Python 3).

Implements ``BosonicPartition``, ``FermionicPartition``, ``Superpartition``,
and their parent classes ``BosonicPartitions``, ``FermionicPartitions``, and
``Superpartitions``, following:

- P. Desrosiers, L. Lapointe, P. Mathieu, *Classical symmetric functions in
  superspace* (math/0412306)
- L. Alarie-Vézina, O. Blondeau-Fournier, P. Desrosiers, L. Lapointe,
  P. Mathieu, *Symmetric functions in superspace: a compendium of results and
  open problems* (arXiv:1903.07777)
"""

from __future__ import annotations

import itertools
from collections import Counter
from typing import Iterable

from sage.arith.srange import srange
from sage.categories.sets_cat import Sets
from sage.combinat.partition import Partition
from sage.combinat.partitions import ZS1_iterator, ZS1_iterator_nk
from sage.functions.other import factorial
from sage.misc.cachefunc import cached_function
from sage.misc.flatten import flatten
from sage.misc.misc_c import prod
from sage.misc.prandom import randint
from sage.rings.rational_field import QQ
from sage.structure.list_clone import ClonableArray
from sage.structure.parent import Parent
from sage.structure.richcmp import op_EQ, op_GE, op_GT, op_LE, op_LT, op_NE
from sage.structure.unique_representation import UniqueRepresentation


class BosonicPartition(ClonableArray):
    """Standard weakly decreasing integer partition."""

    def check(self) -> None:
        """Validate that parts are non-negative integers in weakly decreasing order."""
        parts = list(self)
        if not all(k >= 0 for k in parts):
            raise ValueError("The parts must be >= 0.")
        if not all(k == int(k) for k in parts):
            raise ValueError("The parts must be integers.")
        for i in range(len(parts) - 1):
            if parts[i] < parts[i + 1]:
                raise ValueError(
                    "The bosonic partition must contain parts in weakly decreasing order."
                )

    def __hash__(self) -> int:
        return hash(tuple(self))

    def _add_(self, other: BosonicPartition) -> BosonicPartition:
        """Concatenate two partitions and sort in decreasing order."""
        new_partition = list(self) + list(other)
        new_partition.sort(reverse=True)
        return BosonicPartition(_BosonicPartitions, new_partition)

    def _richcmp_(self, other: object, op: int) -> bool:
        if not isinstance(other, BosonicPartition):
            if op == op_EQ:
                return False
            if op == op_NE:
                return True
            return False
        comp = BosonicPartitions.compare_dominance(self, other)
        if op == op_EQ:
            return comp == "=="
        if op == op_NE:
            return comp != "=="
        if op == op_LE:
            return comp in ("<", "==")
        if op == op_LT:
            return comp == "<"
        if op == op_GE:
            return comp in (">", "==")
        if op == op_GT:
            return comp == ">"
        return False

    def cells(self) -> list[tuple[int, int]]:
        """Return 1-indexed ``(row, col)`` cell coordinates of the partition."""
        part = Partition(list(self))
        return [(x + 1, y + 1) for x, y in part.cells()]

    def degree(self) -> int:
        """Return the size (sum of parts) of the partition."""
        return sum(self)

    def conjugate(self) -> BosonicPartition:
        """Return the conjugate (transpose) partition."""
        parts = [int(x) for x in self if int(x) > 0]
        if not parts:
            return _BosonicPartitions([])
        conj_part = [sum(1 for x in parts if x >= k) for k in range(1, parts[0] + 1)]
        return _BosonicPartitions(conj_part)

    def terminal_diagram(self) -> None:
        """Print the Young diagram to stdout using Unicode squares."""
        _Superpartitions([[], list(self)]).terminal_diagram()

    def leg_length(self, *args: int) -> int:
        """Return the leg length l_lambda(i, j) for 1-indexed coordinates ``(i, j)``."""
        i, j = args
        return Partition(list(self)).leg_length(i - 1, j - 1)

    def arm_length(self, *args: int) -> int:
        """Return the arm length a_lambda(i, j) for 1-indexed coordinates ``(i, j)``."""
        i, j = args
        return Partition(list(self)).arm_length(i - 1, j - 1)

    def b(self) -> int:
        """Return ``n(lambda) = sum_{i >= 1} (i - 1) * lambda_i``."""
        return sum(i * val for i, val in enumerate(self))

    def n_lambda(self) -> int:
        """Alias for :meth:`b`."""
        return self.b()


class BosonicPartitions(UniqueRepresentation, Parent):
    """Parent set of ordinary integer partitions."""

    def __init__(self, degree: int | None = None, length: int | None = None) -> None:
        Parent.__init__(self, category=Sets())
        self.degree = degree
        self.length = length

    Element = BosonicPartition

    def _repr_(self) -> str:
        if self.degree is None:
            return "The set of partitions."
        return f"Partitions of degree {self.degree} and length {self.length}"

    def _element_constructor_(self, *args, **kwargs) -> BosonicPartition:
        return self.element_class(self, *args, **kwargs)

    def __iter__(self):
        if self.degree is None:
            raise ValueError("No iterator over all partitions.")
        if self.degree < 0:
            return
        if self.length is None:
            for a_part in ZS1_iterator(self.degree):
                yield self.element_class(self, a_part)
        else:
            if self.length < 0 or self.degree < self.length:
                return
            if self.length == 0:
                if self.degree == 0:
                    yield self.element_class(self, [])
                return
            for a_part in ZS1_iterator_nk(self.degree - self.length, self.length):
                v = [i + 1 for i in a_part]
                adds = [1] * (self.length - len(v))
                yield self.element_class(self, v + adds)

    @staticmethod
    def compare_dominance(parta: BosonicPartition, partb: BosonicPartition) -> str:
        """Compare dominance order on two partitions: ``'=='``, ``'>'``, ``'<'``, or ``'Non-comparable'``."""
        ta = tuple(int(x) for x in parta if int(x) > 0)
        tb = tuple(int(x) for x in partb if int(x) > 0)
        if ta == tb:
            return "=="
        if sum(ta) != sum(tb):
            return "Non-comparable"
        return _compare_tuples(ta, tb)


class FermionicPartition(BosonicPartition):
    """Strictly decreasing partition of non-negative integers (zeros allowed)."""

    def check(self) -> None:
        parts = list(self)
        if not all(k >= 0 for k in parts):
            raise ValueError("The parts must be >= 0.")
        if not all(k == int(k) for k in parts):
            raise ValueError("The parts must be integers.")
        for i in range(len(parts) - 1):
            if parts[i] <= parts[i + 1]:
                raise ValueError(
                    "The fermionic partition must contain strictly decreasing parts >= 0."
                )

    def _add_(self, other: FermionicPartition) -> tuple[int, FermionicPartition]:
        """Graded concatenation of two fermionic partitions returning ``(sign, result)``."""
        newparts = list(self) + list(other)
        length = len(newparts)
        inv_number = self.inversion(newparts) + (length * (length - 1)) // 2
        newparts.sort(reverse=True)
        if any(newparts[k] <= newparts[k + 1] for k in range(length - 1)):
            return (0, FermionicPartition(_FermionicPartitions, []))
        sign = -1 if (inv_number & 1) else 1
        return (sign, FermionicPartition(_FermionicPartitions, newparts))

    @staticmethod
    def inversion(aList: Iterable[int]) -> int:
        """Return the number of inversions ``(k < j with aList[k] > aList[j])``."""
        seq = list(aList)
        return sum(
            1
            for k in range(len(seq) - 1)
            for j in range(k + 1, len(seq))
            if seq[k] > seq[j]
        )


class FermionicPartitions(UniqueRepresentation, Parent):
    """Parent set of strictly decreasing non-negative integer partitions."""

    def __init__(self, n: int | None = None, m: int | None = None) -> None:
        Parent.__init__(self, category=Sets())
        self.degree = n
        self.ferm_degree = m

    Element = FermionicPartition

    def _repr_(self) -> str:
        if self.degree is None and self.ferm_degree is None:
            return "The set of fermionic partitions"
        return (
            f"Partitions of distinct parts of degree {self.degree} "
            f"and length {self.ferm_degree}"
        )

    def _element_constructor_(self, *args, **kwargs) -> FermionicPartition:
        return self.element_class(self, *args, **kwargs)

    def __iter__(self):
        n = self.degree
        m = self.ferm_degree
        if n is None or m is None:
            raise ValueError("No iterator over all fermionic partitions.")
        if m == 0:
            if n == 0:
                yield self.element_class(self, [])
            return
        if n < (m * (m - 1)) // 2:
            return
        for a_partition in iter(BosonicPartitions(n + m, m)):
            if all(a_partition[k] > a_partition[k + 1] for k in range(len(a_partition) - 1)):
                new_partition = [x - 1 for x in a_partition]
                yield self.element_class(self, new_partition)


_BosonicPartitions = BosonicPartitions()
_FermionicPartitions = FermionicPartitions()


class Superpartition(ClonableArray):
    """An N=1 superpartition ``Lambda = (Lambda^a; Lambda^s)``."""

    def __init__(self, parent: Superpartitions, lst) -> None:
        bosonic_list = [x for x in lst[1] if x != 0]
        spart = [_FermionicPartitions(list(lst[0])), _BosonicPartitions(bosonic_list)]
        ClonableArray.__init__(self, parent, spart)
        self._partition_pair = self.partition_pair()

    def check(self) -> None:
        if len(list(self)) != 2:
            raise ValueError("Invalid format for superpartition.")
        FermionicPartition(_FermionicPartitions, self[0]).check()
        BosonicPartition(_BosonicPartitions, self[1]).check()

    def _add_(self, other: Superpartition) -> list:
        thesign, ferm_part = self[0] + other[0]
        bos_part = self[1] + other[1]
        new_spart = _Superpartitions([ferm_part, bos_part])
        return [thesign, new_spart]

    def __hash__(self) -> int:
        return hash((tuple(self[0]), tuple(self[1])))

    def __len__(self) -> int:
        """Return total length ``ell(Lambda) = m + ell(Lambda^s)``."""
        return len(self[0]) + len(self[1])

    def star(self) -> BosonicPartition:
        """Return ``Lambda^*`` (diagram with circles removed)."""
        new_spart = [x for x in flatten(list(map(list, self))) if x != 0]
        new_spart.sort(reverse=True)
        return _BosonicPartitions(new_spart)

    def circle_star(self) -> BosonicPartition:
        """Return ``Lambda^(*)`` (diagram with every circle replaced by a box)."""
        new_list = [x + 1 for x in self[0]] + list(self[1])
        new_list.sort(reverse=True)
        return _BosonicPartitions(new_list)

    def cells(self) -> list[tuple[int, int]]:
        """Return 1-indexed box coordinates of ``Lambda^*``."""
        part = Partition(list(self.star()))
        return [(x + 1, y + 1) for x, y in part.cells()]

    def all_cells(self) -> list[tuple[int, int]]:
        """Return 1-indexed coordinates of ``Lambda^(*)`` (boxes and circles)."""
        part = Partition(list(self.circle_star()))
        return [(x + 1, y + 1) for x, y in part.cells()]

    def circle_cells(self) -> list[tuple[int, int]]:
        """Return 1-indexed coordinates of the circles ``Lambda^(*) \\ Lambda^*``."""
        box_set = set(self.cells())
        return [cell for cell in self.all_cells() if cell not in box_set]

    def fermionic_cells(self) -> list[tuple[int, int]]:
        """Return 1-indexed fermionic box cells ``F(Lambda)``."""
        circles = self.circle_cells()
        coords = [(i, jp) for ip, jp in circles for i, _j in circles if ip > i]
        coords.sort()
        return coords

    def bosonic_cells(self) -> list[tuple[int, int]]:
        """Return 1-indexed bosonic box cells ``B(Lambda) = cells \\ F(Lambda)``."""
        ferm_set = set(self.fermionic_cells())
        return [cell for cell in self.cells() if cell not in ferm_set]

    def zeta(self) -> int:
        """Return the combinatorial statistic ``zeta_Lambda`` (Compendium eq. 2586)."""
        ferm_cells = self.fermionic_cells()
        bos_cells = self.bosonic_cells()
        return sum(
            1
            for bi, bj in bos_cells
            for fi, fj in ferm_cells
            if bi < fi and bj == fj
        )

    def upper_hook_length(self, i: int, j: int, parameter):
        """Return ``h^up_Lambda(i, j; alpha) = l_{Lambda^(*)}(i, j) + alpha * (a_{Lambda^*}(i, j) + 1)``."""
        leg = self.circle_star().leg_length(i, j)
        arm = self.star().arm_length(i, j)
        return leg + parameter * (arm + 1)

    def lower_hook_length(self, i: int, j: int, parameter):
        """Return ``h^lo_Lambda(i, j; alpha) = l_{Lambda^*}(i, j) + 1 + alpha * a_{Lambda^(*)}(i, j)``."""
        leg = self.star().leg_length(i, j)
        arm = self.circle_star().arm_length(i, j)
        return leg + 1 + parameter * arm

    def partition_pair(self) -> list[BosonicPartition]:
        """Return ``[Lambda^*, Lambda^(*)]``."""
        return [self.star(), self.circle_star()]

    def z_lambda(self):
        """Return unsigned ``z_{Lambda^s} = prod_k k^{n_k} n_k!`` as an element of ``QQ``."""
        part_dict = Counter(list(self[1]))
        out = prod([k**mult * factorial(mult) for k, mult in part_dict.items()])
        return QQ(out)

    def z_lambda_signed(self):
        """Return signed ``z_Lambda = (-1)^{m(m-1)/2} z_{Lambda^s}``."""
        m = self.fermionic_degree()
        sign = -1 if (((m * (m - 1)) // 2) & 1) else 1
        return sign * self.z_lambda()

    def n_lambda(self):
        """Return bosonic multiplicity factorial ``prod_k n_k!``."""
        part_dict = Counter(list(self[1]))
        return prod([factorial(mult) for mult in part_dict.values()])

    def conjugate(self) -> Superpartition:
        """Return the conjugate superpartition ``Lambda'``."""
        part_pair = self.partition_pair()
        conj_part_pair = [x.conjugate() for x in part_pair]
        return Superpartitions.partition_pair_to_spart(conj_part_pair)

    def fermionic_degree(self) -> int:
        """Return the fermionic degree ``m`` (number of circles)."""
        return len(self[0])

    def bosonic_degree(self) -> int:
        """Return the bosonic degree ``n = |Lambda^a| + |Lambda^s|``."""
        return sum(x.degree() for x in self)

    def sector(self) -> tuple[int, int]:
        """Return the sector ``(n, m)``."""
        return (self.bosonic_degree(), self.fermionic_degree())

    def get_smaller_sparts(self) -> list[Superpartition]:
        """Return all superpartitions strictly smaller in dominance order."""
        sparts = Superpartitions(*self.sector())
        smaller = [x for x in sparts if x < self]
        return Superpartitions.sort_by_dominance(smaller)

    def switch_notation(self, ordering_symbol: str = "a", add_zeros: int = 0) -> tuple:
        """Tagged row representation used by the monomial product algorithm."""
        fermionic_part = self[0]
        bosonic_part = self[1]

        fermions = [
            (fermionic_part[x], "circle", (ordering_symbol, x))
            for x in range(len(fermionic_part))
        ]
        bosons = [
            (bosonic_part[x], "box", (ordering_symbol,))
            for x in range(len(bosonic_part))
        ]
        if add_zeros > 0:
            bosons += [(0, "box", ("",)) for _ in range(add_zeros)]
        notated_spart = fermions + bosons
        notated_spart.sort(reverse=True)
        return tuple(notated_spart)

    def _richcmp_(self, other: object, op: int) -> bool:
        if not isinstance(other, Superpartition):
            if op == op_EQ:
                return False
            if op == op_NE:
                return True
            return False
        same = tuple(self[0]) == tuple(other[0]) and tuple(self[1]) == tuple(other[1])
        if op == op_EQ:
            return same
        if op == op_NE:
            return not same
        comp = Superpartitions.compare_dominance(self, other)
        if op == op_LE:
            return comp in ("<", "==")
        if op == op_LT:
            return comp == "<"
        if op == op_GE:
            return comp in (">", "==")
        if op == op_GT:
            return comp == ">"
        return False

    def diagram_str(self) -> str:
        """Return the super Young diagram formatted with Unicode boxes and circles."""
        box = chr(9632)
        circle = chr(9675)
        lines = [[box for _ in range(k)] for k in self[1]]
        lines += [[box for _ in range(k)] + [circle] for k in self[0]]
        lines.sort(reverse=True, key=len)
        return "\n".join(" ".join(line) for line in lines)

    def terminal_diagram(self) -> None:
        """Print the super Young diagram associated to this superpartition."""
        diag = self.diagram_str()
        if diag:
            print(diag)
        print("")


class Superpartitions(UniqueRepresentation, Parent):
    """Parent set of N=1 superpartitions, optionally restricted to sector ``(n, m)``."""

    def __init__(
        self,
        bosonic_degree: int | None = None,
        fermionic_degree: int | None = None,
    ) -> None:
        Parent.__init__(self, category=Sets())
        self.bosonic_degree = bosonic_degree
        self.fermionic_degree = fermionic_degree
        self.sector = [bosonic_degree, fermionic_degree]

    def _coerce_map_from_(self, S) -> bool:
        return isinstance(S, Superpartitions)

    Element = Superpartition

    def _element_constructor_(self, *args, **kwargs) -> Superpartition:
        if len(args) == 1 and isinstance(args[0], Superpartition):
            return self.element_class(self, [list(args[0][0]), list(args[0][1])])
        return self.element_class(self, *args, **kwargs)

    def __contains__(self, x: object) -> bool:
        return isinstance(x, (Superpartition, Superpartitions))

    def _an_element_(self) -> Superpartition:
        if self.bosonic_degree is None or self.fermionic_degree is None:
            return self([[3, 1, 0], [4, 2, 2]])
        spart_list = list(self)
        if not spart_list:
            raise ValueError("Empty set of superpartitions for this sector.")
        return spart_list[randint(0, len(spart_list) - 1)]

    def _repr_(self) -> str:
        n = self.bosonic_degree
        m = self.fermionic_degree
        if n is None and m is None:
            return "superpartitions"
        if n is not None and m is not None and n < (m * (m - 1)) // 2:
            return "an empty set of superpartitions (bosonic degree too small)"
        box_str = "an arbitrary number of boxes" if n is None else f"{n} boxes"
        circ_str = "an arbitrary number of circles" if m is None else f"{m} circles"
        return f"Superpartitions with {box_str} and {circ_str}"

    def __iter__(self):
        if self.bosonic_degree is None or self.fermionic_degree is None:
            raise ValueError("No iterator implemented over all superpartitions.")
        n = self.bosonic_degree
        m = self.fermionic_degree
        if n < 0 or m < 0:
            return
        min_boxes = (m * (m - 1)) // 2
        if n < min_boxes:
            return
        the_range = srange(n, min_boxes - 1, -1) if m > 0 else [0]
        for k in the_range:
            fermi_iter = iter(FermionicPartitions(k, m))
            boson_iter = iter(BosonicPartitions(n - k))
            for a_pair in itertools.product(fermi_iter, boson_iter):
                yield _Superpartitions(list(a_pair))

    @staticmethod
    def stair(steps: int) -> BosonicPartition:
        """Return the staircase partition ``(steps, steps-1, ..., 1)``."""
        if steps <= 0:
            return _BosonicPartitions([])
        return _BosonicPartitions(list(range(steps, 0, -1)))

    @staticmethod
    def partition_pair_to_spart(part_pair) -> Superpartition:
        """Reconstruct a superpartition from its partition pair ``(Lambda^*, Lambda^(*))``."""
        part_star = [int(x) for x in part_pair[0] if int(x) > 0]
        part_circ_star = [int(x) for x in part_pair[1] if int(x) > 0]
        len_diff = len(part_circ_star) - len(part_star)
        if len_diff < 0 or len_diff > 1:
            raise ValueError(
                f"Invalid partition pair ({part_star}, {part_circ_star}): incompatible lengths."
            )
        new_star = part_star + ([0] if len_diff == 1 else [])
        fermionic_parts: list[int] = []
        bosonic_parts: list[int] = []
        for c_val, s_val in zip(part_circ_star, new_star):
            diff = c_val - s_val
            if diff == 0:
                bosonic_parts.append(c_val)
            elif diff == 1:
                fermionic_parts.append(s_val)
            else:
                raise ValueError(
                    f"Invalid partition pair ({part_star}, {part_circ_star}): row difference {diff}."
                )
        return _Superpartitions([fermionic_parts, bosonic_parts])

    @staticmethod
    def sort_by_dominance(spart_list: Iterable[Superpartition]) -> list[Superpartition]:
        """Sort any iterable of superpartitions from largest to smallest in dominance order."""
        items = list(spart_list)
        scores = [
            (
                sum(1 for x in items if x >= y),
                tuple(-int(v) for v in y.circle_star()),
                tuple(-int(v) for v in y.star()),
                tuple(-int(v) for v in y[0]),
            )
            for y in items
        ]
        order = sorted(range(len(items)), key=lambda idx: scores[idx])
        return [items[idx] for idx in order]

    @classmethod
    def give_greatest_spart(cls, spart_list: Iterable[Superpartition]):
        """Return the unique greatest superpartition in ``spart_list``, or ``[]`` if incomparable."""
        items = list(spart_list)
        if not items:
            return []
        if len(items) == 1:
            return items[0]
        sorted_list = cls.sort_by_dominance(items)
        if not (sorted_list[0] > sorted_list[1]):
            print("The two largest elements are non-comparable")
            return []
        return sorted_list[0]

    @classmethod
    def switch_back(cls, alt_spart) -> Superpartition:
        """Convert the tagged row notation back to a :class:`Superpartition`."""
        fermionic: list[int] = []
        bosonic: list[int] = []
        for part in alt_spart:
            value = part[0]
            kind = part[1]
            if kind == "box" and value != 0:
                bosonic.append(value)
            elif kind == "circle":
                fermionic.append(value)
        fermionic.sort(reverse=True)
        bosonic.sort(reverse=True)
        return _Superpartitions([fermionic, bosonic])

    @staticmethod
    def compare_dominance(left: Superpartition, right: Superpartition) -> str:
        """Return ``'=='``, ``'>'``, ``'<'``, or ``'Non-comparable'``."""
        if tuple(left[0]) == tuple(right[0]) and tuple(left[1]) == tuple(right[1]):
            return "=="
        if left.sector() != right.sector():
            return "Non-comparable"
        left_pair = left._partition_pair
        right_pair = right._partition_pair
        if all(x >= y for x, y in zip(left_pair, right_pair)):
            return ">"
        if all(x <= y for x, y in zip(left_pair, right_pair)):
            return "<"
        return "Non-comparable"


@cached_function
def _compare_tuples(parta: tuple[int, ...], partb: tuple[int, ...]) -> str:
    """Cached dominance comparison on normalized integer partition tuples."""
    partial_sum_a = [sum(parta[: k + 1]) for k in range(len(parta))]
    partial_sum_b = [sum(partb[: k + 1]) for k in range(len(partb))]
    min_length = min(len(partial_sum_a), len(partial_sum_b))
    comparing = [partial_sum_a[k] - partial_sum_b[k] for k in range(min_length)]
    if all(x >= 0 for x in comparing):
        return ">"
    if all(x <= 0 for x in comparing):
        return "<"
    return "Non-comparable"


_Superpartitions = Superpartitions()
