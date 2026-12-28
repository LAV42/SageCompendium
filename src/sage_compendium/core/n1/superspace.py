"""Pure-Python N=1 superspace polynomials and Calogero-Sutherland / Hecke operators.

Represents exact elements of Q(q, t, alpha)[x_0,...,x_{N-1}; theta_0,...,theta_{N-1}]
using bitmasks for Grassmann variables (theta_0 ... theta_{N-1}) and exponent tuples
for commuting variables (x_0 ... x_{N-1}). Zero Singular / SageMath dependency.
"""

from __future__ import annotations

from dataclasses import dataclass
from itertools import permutations

import sympy as sp

from .superpartition import Superpartition, inversion_count


def _grassmann_swap_sign(mask_a: int, mask_b: int) -> int:
    """Return sign (-1)^{swaps} when multiplying theta_{mask_a} * theta_{mask_b}, or 0 if overlapping."""
    if mask_a & mask_b:
        return 0
    # Count pairs (i in a, j in b) with i > j
    swaps = 0
    b = mask_b
    while b:
        low_bit = b & -b
        j = low_bit.bit_length() - 1
        # bits strictly above j in mask_a
        swaps += (mask_a >> (j + 1)).bit_count()
        b ^= low_bit
    return -1 if (swaps & 1) else 1


def _unique_permutations(seq: list) -> list[list]:
    """Generate all distinct permutations of a list with repeated elements."""
    seen: set[tuple] = set()
    out: list[list] = []
    for p in permutations(seq):
        if p not in seen:
            seen.add(p)
            out.append(list(p))
    return out


@dataclass
class SuperspacePoly:
    """Polynomial in (x_0,...,x_{N-1}; theta_0,...,theta_{N-1}) over a SymPy ring.

    Terms map ``(theta_mask, x_exps) -> coeff`` where:
    - ``theta_mask`` has bit ``k`` set iff ``theta_k`` appears (ordered theta_0 * theta_1 * ...).
    - ``x_exps`` is an ``N``-tuple of non-negative integer exponents.
    """

    n_vars: int
    terms: dict[tuple[int, tuple[int, ...]], sp.Expr]

    def __init__(self, n_vars: int, terms: dict[tuple[int, tuple[int, ...]], sp.Expr] | None = None):
        self.n_vars = n_vars
        cleaned: dict[tuple[int, tuple[int, ...]], sp.Expr] = {}
        if terms:
            for k, v in terms.items():
                sv = sp.cancel(sp.sympify(v))
                if sv != 0:
                    cleaned[k] = sv
        self.terms = cleaned

    @classmethod
    def zero(cls, n_vars: int) -> SuperspacePoly:
        return cls(n_vars, {})

    @classmethod
    def one(cls, n_vars: int) -> SuperspacePoly:
        return cls(n_vars, {(0, (0,) * n_vars): sp.Integer(1)})

    @classmethod
    def x(cls, n_vars: int, i: int) -> SuperspacePoly:
        exps = [0] * n_vars
        exps[i] = 1
        return cls(n_vars, {(0, tuple(exps)): sp.Integer(1)})

    @classmethod
    def theta(cls, n_vars: int, i: int) -> SuperspacePoly:
        return cls(n_vars, {(1 << i, (0,) * n_vars): sp.Integer(1)})

    def is_zero(self) -> bool:
        return len(self.terms) == 0

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, SuperspacePoly):
            return False
        if self.n_vars != other.n_vars:
            return False
        return (self - other).is_zero()

    def __add__(self, other: SuperspacePoly) -> SuperspacePoly:
        assert self.n_vars == other.n_vars
        out = dict(self.terms)
        for k, v in other.terms.items():
            out[k] = out.get(k, sp.Integer(0)) + v
        return SuperspacePoly(self.n_vars, out)

    def __sub__(self, other: SuperspacePoly) -> SuperspacePoly:
        assert self.n_vars == other.n_vars
        out = dict(self.terms)
        for k, v in other.terms.items():
            out[k] = out.get(k, sp.Integer(0)) - v
        return SuperspacePoly(self.n_vars, out)

    def __neg__(self) -> SuperspacePoly:
        return SuperspacePoly(self.n_vars, {k: -v for k, v in self.terms.items()})

    def scale(self, scalar: sp.Expr) -> SuperspacePoly:
        s = sp.sympify(scalar)
        if s == 0:
            return SuperspacePoly.zero(self.n_vars)
        return SuperspacePoly(self.n_vars, {k: v * s for k, v in self.terms.items()})

    def __mul__(self, other: SuperspacePoly | sp.Expr) -> SuperspacePoly:
        if not isinstance(other, SuperspacePoly):
            return self.scale(other)
        assert self.n_vars == other.n_vars
        out: dict[tuple[int, tuple[int, ...]], sp.Expr] = {}
        for (ma, ea), ca in self.terms.items():
            for (mb, eb), cb in other.terms.items():
                sgn = _grassmann_swap_sign(ma, mb)
                if sgn == 0:
                    continue
                key = (ma | mb, tuple(a + b for a, b in zip(ea, eb)))
                out[key] = out.get(key, sp.Integer(0)) + sgn * ca * cb
        return SuperspacePoly(self.n_vars, out)

    def __rmul__(self, scalar: sp.Expr) -> SuperspacePoly:
        return self.scale(scalar)

    def diff_x(self, i: int) -> SuperspacePoly:
        """Partial derivative d/dx_i."""
        out: dict[tuple[int, tuple[int, ...]], sp.Expr] = {}
        for (mask, exps), coeff in self.terms.items():
            p = exps[i]
            if p == 0:
                continue
            new_exps = list(exps)
            new_exps[i] = p - 1
            out[(mask, tuple(new_exps))] = out.get((mask, tuple(new_exps)), sp.Integer(0)) + coeff * p
        return SuperspacePoly(self.n_vars, out)

    def diff_theta(self, i: int) -> SuperspacePoly:
        """Left Grassmann derivative d/dtheta_i."""
        bit = 1 << i
        lower_mask = bit - 1
        out: dict[tuple[int, tuple[int, ...]], sp.Expr] = {}
        for (mask, exps), coeff in self.terms.items():
            if not (mask & bit):
                continue
            swaps = (mask & lower_mask).bit_count()
            sgn = -1 if (swaps & 1) else 1
            key = (mask ^ bit, exps)
            out[key] = out.get(key, sp.Integer(0)) + sgn * coeff
        return SuperspacePoly(self.n_vars, out)

    def permute(self, perm: tuple[int, ...]) -> SuperspacePoly:
        """Apply diagonal permutation x_i -> x_{perm[i]}, theta_i -> theta_{perm[i]}."""
        out: dict[tuple[int, tuple[int, ...]], sp.Expr] = {}
        for (mask, exps), coeff in self.terms.items():
            # Map each set bit k -> perm[k], tracking Grassmann ordering inversions
            mapped_bits = [perm[k] for k in range(self.n_vars) if (mask & (1 << k))]
            inv = inversion_count(mapped_bits)
            sgn = -1 if (inv & 1) else 1
            new_mask = 0
            for b in mapped_bits:
                new_mask |= 1 << b
            new_exps = [0] * self.n_vars
            for k, e in enumerate(exps):
                new_exps[perm[k]] = e
            key = (new_mask, tuple(new_exps))
            out[key] = out.get(key, sp.Integer(0)) + sgn * coeff
        return SuperspacePoly(self.n_vars, out)

    def swap_vars(self, i: int, j: int) -> SuperspacePoly:
        """Apply diagonal transposition K_{ij} swapping (x_i, theta_i) <-> (x_j, theta_j)."""
        perm = list(range(self.n_vars))
        perm[i], perm[j] = perm[j], perm[i]
        return self.permute(tuple(perm))

    def is_symmetric(self) -> bool:
        """Check invariance under all adjacent diagonal transpositions K_{i,i+1}."""
        for i in range(self.n_vars - 1):
            if self.swap_vars(i, i + 1) != self:
                return False
        return True

    def div_by_xi_minus_xj(self, i: int, j: int) -> SuperspacePoly:
        """Exact polynomial division by (x_i - x_j) componentwise in each theta_mask."""
        # Group by (theta_mask, other exponents)
        xi, xj = sp.symbols("_xi _xj")
        groups: dict[tuple[int, tuple[int, ...]], sp.Expr] = {}
        for (mask, exps), coeff in self.terms.items():
            other = tuple(exps[k] for k in range(self.n_vars) if k not in (i, j))
            key = (mask, other)
            groups[key] = groups.get(key, sp.Integer(0)) + coeff * (xi ** exps[i]) * (xj ** exps[j])

        out: dict[tuple[int, tuple[int, ...]], sp.Expr] = {}
        for (mask, other), poly_ij in groups.items():
            q, r = sp.div(sp.expand(poly_ij), xi - xj, xi, xj)
            if sp.simplify(r) != 0:
                raise ValueError(f"Expression not divisible by (x_{i} - x_{j}): remainder {r}")
            p_obj = sp.Poly(q, xi, xj)
            for (ei, ej), c in p_obj.terms():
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
        return SuperspacePoly(self.n_vars, out)

    def to_monomial_dict(self, check_sym: bool = True) -> dict[Superpartition, sp.Expr]:
        """Extract coefficients in the monomial superfunction basis m_Lambda."""
        if check_sym and not self.is_symmetric():
            raise ValueError("Superpolynomial is not diagonally symmetric.")
        if self.is_zero():
            return {}
        # Infer fermionic degree from first term
        first_mask = next(iter(self.terms.keys()))[0]
        m = first_mask.bit_count()
        target_mask = (1 << m) - 1  # theta_0 * theta_1 * ... * theta_{m-1}
        out: dict[Superpartition, sp.Expr] = {}
        for (mask, exps), coeff in self.terms.items():
            if mask != target_mask:
                continue
            ferm = exps[:m]
            bos = exps[m:]
            if list(ferm) == sorted(ferm, reverse=True) and len(set(ferm)) == m and list(bos) == sorted(bos, reverse=True):
                spart = Superpartition(ferm, [b for b in bos if b > 0])
                out[spart] = sp.cancel(out.get(spart, sp.Integer(0)) + coeff)
        return {k: v for k, v in out.items() if v != 0}


def _py_monomial_poly(spart: Superpartition, n_vars: int) -> SuperspacePoly:
    """Pure-Python reference expansion of m_Lambda in 2*n_vars variables."""
    if len(spart) > n_vars:
        return SuperspacePoly.zero(n_vars)
    comp: list[tuple[str, int]] = (
        [("f", v) for v in spart.fermionic]
        + [("b", v) for v in spart.bosonic]
        + [("b", 0)] * (n_vars - len(spart))
    )
    perms = _unique_permutations(comp)
    terms: dict[tuple[int, tuple[int, ...]], sp.Expr] = {}
    for p in perms:
        ferm_vals = [val for tag, val in p if tag == "f"]
        m = len(ferm_vals)
        asc = sum(1 for i in range(m - 1) for j in range(i + 1, m) if ferm_vals[i] < ferm_vals[j])
        sgn = -1 if (asc & 1) else 1
        mask = 0
        exps: list[int] = []
        for idx, (tag, val) in enumerate(p):
            if tag == "f":
                mask |= 1 << idx
            exps.append(val)
        key = (mask, tuple(exps))
        terms[key] = terms.get(key, sp.Integer(0)) + sp.Integer(sgn)
    return SuperspacePoly(n_vars, terms)


def monomial_poly(spart: Superpartition, n_vars: int) -> SuperspacePoly:
    """Expand the monomial symmetric superpolynomial m_Lambda in 2*n_vars variables.

    Delegates to the compiled C++20 `_native` engine when available (35x speedup).
    """
    from .._native_bridge import HAS_NATIVE, n1_monomial_poly_terms

    if HAS_NATIVE and n_vars <= 63:
        raw = n1_monomial_poly_terms(spart.fermionic, spart.bosonic, n_vars)
        return SuperspacePoly(n_vars, {k: sp.Integer(v) for k, v in raw.items()})
    return _py_monomial_poly(spart, n_vars)


def d_jack_operator(poly: SuperspacePoly, alpha: sp.Expr) -> SuperspacePoly:
    """Apply the N=1 supersymmetric Calogero-Sutherland operator D_Jack (Eq. in arXiv:1903.07777):

    D = (alpha/2) sum_i x_i^2 d_{x_i}^2
        + sum_{i != j} (x_i x_j / (x_i - x_j)) d_{x_i}
        - sum_{i != j} (x_i x_j (theta_i - theta_j) / (x_i - x_j)^2) d_{theta_i}.
    """
    N = poly.n_vars
    xs = [SuperspacePoly.x(N, k) for k in range(N)]
    thetas = [SuperspacePoly.theta(N, k) for k in range(N)]

    term1 = SuperspacePoly.zero(N)
    for k in range(N):
        term1 = term1 + xs[k] * xs[k] * poly.diff_x(k).diff_x(k)
    term1 = (alpha / 2) * term1

    term23 = SuperspacePoly.zero(N)
    for i in range(N):
        for j in range(i + 1, N):
            # Combine (i,j) and (j,i) bosonic + fermionic poles before dividing by (x_i - x_j)^2:
            # x_i x_j [ (x_i - x_j)(d_{x_i} - d_{x_j}) - (theta_i - theta_j)(d_{theta_i} - d_{theta_j}) ] / (x_i - x_j)^2
            bos_part = (xs[i] - xs[j]) * (poly.diff_x(i) - poly.diff_x(j))
            ferm_part = (thetas[i] - thetas[j]) * (poly.diff_theta(i) - poly.diff_theta(j))
            num = xs[i] * xs[j] * (bos_part - ferm_part)
            term23 = term23 + num.div_by_xi_minus_xj(i, j).div_by_xi_minus_xj(i, j)

    return term1 + term23


def delta_jack_operator(poly: SuperspacePoly, alpha: sp.Expr) -> SuperspacePoly:
    """Apply the fermionic commuting sCMS operator Delta_Jack:

    Delta = alpha sum_i x_i theta_i d_{x_i} d_{theta_i}
            + sum_{i != j} ((x_i theta_j + x_j theta_i) / (x_i - x_j)) d_{theta_i}.
    """
    N = poly.n_vars
    xs = [SuperspacePoly.x(N, k) for k in range(N)]
    thetas = [SuperspacePoly.theta(N, k) for k in range(N)]

    term1 = SuperspacePoly.zero(N)
    for k in range(N):
        term1 = term1 + xs[k] * thetas[k] * poly.diff_theta(k).diff_x(k)
    term1 = alpha * term1

    term2 = SuperspacePoly.zero(N)
    for i in range(N):
        for j in range(i + 1, N):
            num = (xs[i] * thetas[j] + xs[j] * thetas[i]) * (poly.diff_theta(i) - poly.diff_theta(j))
            term2 = term2 + num.div_by_xi_minus_xj(i, j)

    return term1 + term2
