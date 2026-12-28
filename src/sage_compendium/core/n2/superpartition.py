"""N=2 superpartitions, star quatuor, dominance orderings, hooks, and Jack norms.

Faithful Python 3 implementation of the combinatorics in:
- L. Alarie-Vézina, L. Lapointe, P. Mathieu, *N >= 2 symmetric superpolynomials* (arXiv:1511.05002)
- L. Alarie-Vézina, L. Lapointe, P. Mathieu, *The N=2 supersymmetric Calogero-Sutherland
  model and its eigenfunctions* (arXiv:1801.02421)
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from math import factorial
from typing import Iterable, Iterator

import sympy as sp

from ..n1.superpartition import (
    _distinct_partitions_with_zeros,
    _partitions_of,
    arm_length,
    compare_partition_dominance,
    leg_length,
)

ALPHA = sp.Symbol("alpha")


def _weak_partitions_with_zeros(n: int, length: int) -> Iterator[tuple[int, ...]]:
    """Generate all weakly decreasing tuples of length ``length`` with parts >= 0 summing to n."""
    if length == 0:
        if n == 0:
            yield ()
        return
    if n < 0:
        return
    # Shift by +1: ordinary partitions of (n + length) of exact length ``length``
    def _rec(rem: int, k: int, upper: int) -> Iterator[tuple[int, ...]]:
        if k == 0:
            if rem == 0:
                yield ()
            return
        if rem < k:
            return
        max_v = min(upper, rem - (k - 1))
        for v in range(max_v, 0, -1):
            for tail in _rec(rem - v, k - 1, v):
                yield (v - 1,) + tail

    yield from _rec(n + length, length, n + 1)


@dataclass(frozen=True, order=False)
class N2Superpartition:
    """An N=2 superpartition Lambda = (Lambda^{phi,theta}; Lambda^phi; Lambda^theta; Lambda^s).

    - ``phitheta`` (Lambda^{phi,theta}, slot 1): weakly decreasing integers >= 0 (bosonic degree-2 Grassmann).
    - ``phi`` (Lambda^phi, slot 2): strictly decreasing integers >= 0 (fermionic).
    - ``theta`` (Lambda^theta, slot 3): strictly decreasing integers >= 0 (fermionic).
    - ``bosonic`` (Lambda^s, slot 4): weakly decreasing integers > 0 (purely bosonic).
    """

    phitheta: tuple[int, ...]
    phi: tuple[int, ...]
    theta: tuple[int, ...]
    bosonic: tuple[int, ...]

    def __init__(
        self,
        phitheta: Iterable[int] = (),
        phi: Iterable[int] = (),
        theta: Iterable[int] = (),
        bosonic: Iterable[int] = (),
    ):
        pt = tuple(int(x) for x in phitheta)
        ph = tuple(int(x) for x in phi)
        th = tuple(int(x) for x in theta)
        bo = tuple(int(x) for x in bosonic if int(x) != 0)
        if any(x < 0 for x in (*pt, *ph, *th, *bo)):
            raise ValueError(f"All parts must be >= 0: {(pt, ph, th, bo)}")
        if any(pt[i] < pt[i + 1] for i in range(len(pt) - 1)):
            raise ValueError(f"phitheta parts must be weakly decreasing, got {pt}")
        if any(ph[i] <= ph[i + 1] for i in range(len(ph) - 1)):
            raise ValueError(f"phi parts must be strictly decreasing, got {ph}")
        if any(th[i] <= th[i + 1] for i in range(len(th) - 1)):
            raise ValueError(f"theta parts must be strictly decreasing, got {th}")
        if any(bo[i] < bo[i + 1] for i in range(len(bo) - 1)):
            raise ValueError(f"bosonic parts must be weakly decreasing, got {bo}")
        object.__setattr__(self, "phitheta", pt)
        object.__setattr__(self, "phi", ph)
        object.__setattr__(self, "theta", th)
        object.__setattr__(self, "bosonic", bo)

    def __len__(self) -> int:
        return len(self.phitheta) + len(self.phi) + len(self.theta) + len(self.bosonic)

    @property
    def degree(self) -> int:
        return sum(self.phitheta) + sum(self.phi) + sum(self.theta) + sum(self.bosonic)

    @property
    def sector(self) -> tuple[int, int, int, int]:
        """Return (n, mbar, mubar, mbarbar) matching N2-Superpolynomials Maple convention."""
        return (self.degree, len(self.phi), len(self.theta), len(self.phitheta))

    def lambda_circle(self, active: Iterable[int]) -> tuple[int, ...]:
        """Convert selected marker types (1=TC, 2=T/phi, 3=C/theta) into boxes."""
        act = set(active)
        pts = [x + 1 if 1 in act else x for x in self.phitheta]
        phis = [x + 1 if 2 in act else x for x in self.phi]
        thetas = [x + 1 if 3 in act else x for x in self.theta]
        parts = [x for x in (*pts, *phis, *thetas, *self.bosonic) if x > 0]
        parts.sort(reverse=True)
        return tuple(parts)

    def star_quatuor(self, mode: tuple[int, int, int] = (1, 2, 3)) -> tuple[tuple[int, ...], ...]:
        """Return the 4-tuple of ordinary partitions (Lambda^(0), Lambda^(1), Lambda^(2), Lambda^(3))."""
        return tuple(self.lambda_circle(mode[:k]) for k in range(4))

    def compare_dominance(
        self,
        other: N2Superpartition,
        mode: tuple[int, int, int] = (1, 2, 3),
    ) -> str:
        """Compare two N=2 superpartitions via componentwise dominance on their star quatuor."""
        if self == other:
            return "=="
        if self.sector != other.sector:
            return "Non-comparable"
        q1 = self.star_quatuor(mode)
        q2 = other.star_quatuor(mode)
        comps = [compare_partition_dominance(a, b) for a, b in zip(q1, q2)]
        if "Non-comparable" in comps:
            return "Non-comparable"
        has_gt = ">" in comps
        has_lt = "<" in comps
        if has_gt and has_lt:
            return "Non-comparable"
        if has_gt:
            return ">"
        if has_lt:
            return "<"
        return "=="

    def switched_rows(self, mode: tuple[int, int, int] = (1, 2, 3)) -> list[tuple[int, str]]:
        """Return rows [(part_size, kind), ...] ordered identically to Maple's switch_notation."""
        # Maple sorts by (value, type_rank) descending; default mode=(1,2,3) => TC > T > C > ""
        code_map = {1: "TC", 2: "T", 3: "C"}
        priority = {code_map[mode[0]]: 3, code_map[mode[1]]: 2, code_map[mode[2]]: 1, "": 0}
        rows: list[tuple[int, str]] = (
            [(x, "TC") for x in self.phitheta]
            + [(x, "T") for x in self.phi]
            + [(x, "C") for x in self.theta]
            + [(x, "") for x in self.bosonic]
        )
        rows.sort(key=lambda r: (r[0], priority[r[1]]), reverse=True)
        return rows

    def z_lambda(self) -> sp.Integer:
        """Return z_Lambda = prod_k (n_{pt}(k)!) * prod_k (k^{n_s(k)} n_s(k)!) matching basis.mpl."""
        pt_counts = Counter(self.phitheta)
        b_counts = Counter(self.bosonic)
        val = 1
        for mult in pt_counts.values():
            val *= factorial(mult)
        for k, mult in b_counts.items():
            val *= (k**mult) * factorial(mult)
        return sp.Integer(val)

    def z_lambda_alpha(self, alpha: sp.Expr = ALPHA) -> sp.Expr:
        """Alpha-deformed power-sum norm <p_Lambda, p_Lambda>_alpha = alpha^{ell(Lambda)} z_Lambda."""
        return (alpha ** len(self)) * self.z_lambda()

    def jack_norm(self, alpha: sp.Expr = ALPHA, mode: tuple[int, int, int] = (1, 2, 3)) -> sp.Expr:
        """Exact combinatorial norm of the N=2 Jack superpolynomial (sparts.mpl:Jack_norm / arXiv:1801.02421)."""
        sp0, sp1, sp2, sp3 = self.star_quatuor(mode)
        m3 = len(self.phi) + len(self.theta) + len(self.phitheta)
        rows = self.switched_rows(mode)

        b0: list[tuple[int, int]] = []
        btc: list[tuple[int, int]] = []
        bt: list[tuple[int, int]] = []
        bc: list[tuple[int, int]] = []
        phi_set = set(self.phi)
        theta_set = set(self.theta)

        for idx, (val, kind) in enumerate(rows, start=1):
            if kind == "":
                b0.extend((idx, j) for j in range(1, val + 1))
            elif kind == "TC":
                btc.extend((idx, j) for j in range(1, val + 1))
            elif kind == "T":
                bt.extend((idx, j) for j in range(1, val + 1) if (j - 1) not in phi_set)
            elif kind == "C":
                bc.extend((idx, j) for j in range(1, val + 1) if (j - 1) not in theta_set)

        by_code = {1: btc, 2: bt, 3: bc}
        b1, b2, b3 = by_code[mode[0]], by_code[mode[1]], by_code[mode[2]]

        prod_val = sp.Integer(1)
        for i, j in b0:
            prod_val *= (leg_length(sp3, i, j) + alpha * (arm_length(sp0, i, j) + 1)) / (
                leg_length(sp0, i, j) + 1 + alpha * arm_length(sp3, i, j)
            )
        for i, j in b1:
            prod_val *= (leg_length(sp0, i, j) + alpha * (arm_length(sp0, i, j) + 1)) / (
                leg_length(sp1, i, j) + 1 + alpha * arm_length(sp3, i, j)
            )
        for i, j in b2:
            prod_val *= (leg_length(sp1, i, j) + alpha * (arm_length(sp0, i, j) + 1)) / (
                leg_length(sp2, i, j) + 1 + alpha * arm_length(sp3, i, j)
            )
        for i, j in b3:
            prod_val *= (leg_length(sp2, i, j) + alpha * (arm_length(sp0, i, j) + 1)) / (
                leg_length(sp3, i, j) + 1 + alpha * arm_length(sp3, i, j)
            )

        zeta1 = 1
        for mult in Counter(self.phitheta).values():
            zeta1 *= factorial(mult)
        return sp.factor((alpha**m3) * prod_val / zeta1)

    def ascii_diagram(self, mode: tuple[int, int, int] = (1, 2, 3)) -> str:
        """Render a Unicode N=2 super Young diagram (■=box, ▲=phi, ○=theta, ◉=phi*theta)."""
        glyph = {"": "", "T": "▲", "C": "○", "TC": "◉"}
        lines = []
        for val, kind in self.switched_rows(mode):
            boxes = "■ " * val
            sym = glyph[kind]
            lines.append((boxes + sym).strip())
        return "\n".join(lines) if lines else "∅"

    def latex(self) -> str:
        def fmt(t: tuple[int, ...]) -> str:
            return ",".join(str(x) for x in t)
        return f"({fmt(self.phitheta)};\\,{fmt(self.phi)};\\,{fmt(self.theta)};\\,{fmt(self.bosonic)})"

    def __repr__(self) -> str:
        return f"[{list(self.phitheta)}, {list(self.phi)}, {list(self.theta)}, {list(self.bosonic)}]"


def sort_n2_by_dominance(
    sparts: Iterable[N2Superpartition],
    mode: tuple[int, int, int] = (1, 2, 3),
) -> list[N2Superpartition]:
    """Topological sort of N=2 superpartitions from largest to smallest in dominance order."""
    items = list(sparts)
    scores = [
        (
            sum(1 for other in items if other.compare_dominance(x, mode) == ">"),
            tuple(tuple(-v for v in p) for p in x.star_quatuor(mode)),
        )
        for x in items
    ]
    order = sorted(range(len(items)), key=lambda idx: scores[idx])
    return [items[i] for i in order]


def _py_n2_superpartitions(
    n: int,
    mbar: int,
    mubar: int,
    mbarbar: int,
    mode: tuple[int, int, int] = (1, 2, 3),
) -> tuple[N2Superpartition, ...]:
    """Pure-Python reference generator for N=2 superpartitions."""
    min_phi = (mbar * (mbar - 1)) // 2
    min_theta = (mubar * (mubar - 1)) // 2
    if n < min_phi + min_theta or mbar < 0 or mubar < 0 or mbarbar < 0:
        return ()
    res: list[N2Superpartition] = []
    for deg_pt in range(n - min_phi - min_theta, -1, -1):
        pts_list = list(_weak_partitions_with_zeros(deg_pt, mbarbar))
        for deg_phi in range(n - deg_pt - min_theta, min_phi - 1, -1):
            phi_list = list(_distinct_partitions_with_zeros(deg_phi, mbar))
            for deg_theta in range(n - deg_pt - deg_phi, min_theta - 1, -1):
                deg_z = n - deg_pt - deg_phi - deg_theta
                theta_list = list(_distinct_partitions_with_zeros(deg_theta, mubar))
                z_list = list(_partitions_of(deg_z))
                for pt in pts_list:
                    for ph in phi_list:
                        for th in theta_list:
                            for bo in z_list:
                                res.append(N2Superpartition(pt, ph, th, bo))
    return tuple(sort_n2_by_dominance(res, mode))


@lru_cache(maxsize=256)
def n2_superpartitions(
    n: int,
    mbar: int,
    mubar: int,
    mbarbar: int,
    mode: tuple[int, int, int] = (1, 2, 3),
) -> tuple[N2Superpartition, ...]:
    """Generate all N=2 superpartitions in sector (n, mbar, mubar, mbarbar) sorted by dominance.

    Uses the compiled C++20 `_native` engine when available (300x+ speedup).
    """
    from .._native_bridge import HAS_NATIVE
    from .._native_bridge import n2_superpartitions as _native_n2_sparts

    if HAS_NATIVE:
        return tuple(N2Superpartition(*t) for t in _native_n2_sparts(n, mbar, mubar, mbarbar, mode))
    return _py_n2_superpartitions(n, mbar, mubar, mbarbar, mode)
