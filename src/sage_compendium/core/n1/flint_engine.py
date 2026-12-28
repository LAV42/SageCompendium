"""FLINT-accelerated exact symbolic algebra engine for N=1 symmetric superfunctions.

Provides:
- Immutable canonical rational-function types over Q(alpha) (``FlintRatAlpha`` using
  ``flint.fmpq_poly``) and Q(q, t) (``FlintRatQT`` using ``flint.fmpz_mpoly`` over Z[q, t]
  with exact UFD GCD and Knuth's cross-cancellation arithmetic).
- SymPy <-> FLINT exact converters.
- O(n^2) triangular linear solves, sparse-aware triangular matrix inversion, and automatic
  triangularity (including Kahn-peeling permuted triangularity) detection for basis
  transition matrices.
- Pure-FLINT Classical Gram-Schmidt with dominance pruning and exact closed-form norms for
  Jack P^{(alpha)}_Lambda and Macdonald P^{(q,t)}_Lambda superpolynomials.
"""

from __future__ import annotations

from collections import Counter
from functools import lru_cache
from math import factorial
from math import gcd as math_gcd
from typing import Any, Callable, Mapping, Sequence

import flint
import sympy as sp
from sympy.utilities.iterables import multiset_permutations

from .algebra import ALPHA, Q, T
from .superpartition import (
    Superpartition,
    arm_length,
    inversion_count,
    leg_length,
    superpartitions,
)

# ---------------------------------------------------------------------------
# FLINT contexts and constants
# ---------------------------------------------------------------------------

_ALPHA_ZERO = flint.fmpq_poly([])
_ALPHA_ONE = flint.fmpq_poly([1])
_ALPHA_GEN = flint.fmpq_poly([0, 1])
_ALPHA_PARSE_CTX = flint.fmpz_mpoly_ctx.get(("alpha",), "lex")

QT_CTX = flint.fmpz_mpoly_ctx.get(("q", "t"), "lex")
_QT_ZERO = QT_CTX.constant(0)
_QT_ONE = QT_CTX.constant(1)
_QT_Q, _QT_T = QT_CTX.gens()

_FMPQ_ZERO = flint.fmpq(0)
_FMPQ_ONE = flint.fmpq(1)
_FMPZ_ZERO = flint.fmpz(0)
_FMPZ_ONE = flint.fmpz(1)


def _to_fmpq_poly(val: Any) -> flint.fmpq_poly:
    if isinstance(val, flint.fmpq_poly):
        return val
    if isinstance(val, flint.fmpz_poly):
        return flint.fmpq_poly(val)
    if isinstance(val, (int, flint.fmpz, flint.fmpq)):
        if val == 0:
            return _ALPHA_ZERO
        return flint.fmpq_poly([val])
    raise TypeError(f"Cannot convert {type(val)!r} to fmpq_poly")


def _fmpq_mpoly_to_z_pair(p: flint.fmpq_mpoly) -> tuple[flint.fmpz_mpoly, flint.fmpz]:
    """Convert an fmpq_mpoly in Q[q, t] to (fmpz_mpoly num, fmpz den) with den > 0."""
    d = p.to_dict()
    if not d:
        return _QT_ZERO, _FMPZ_ONE
    lcm_den = 1
    for coeff in d.values():
        q_den = int(coeff.q)
        if q_den != 1:
            lcm_den = (lcm_den // math_gcd(lcm_den, q_den)) * q_den
    z_dict = {exp: int(coeff.p) * (lcm_den // int(coeff.q)) for exp, coeff in d.items()}
    return QT_CTX.from_dict(z_dict), flint.fmpz(lcm_den)


def _to_qt_z_pair(val: Any) -> tuple[flint.fmpz_mpoly, flint.fmpz_mpoly]:
    """Convert a scalar/polynomial/FlintRatQT into (fmpz_mpoly num, fmpz_mpoly den)."""
    if isinstance(val, FlintRatQT):
        return val.num, val.den
    if isinstance(val, flint.fmpz_mpoly):
        if val.context() != QT_CTX:
            val = QT_CTX.from_dict({exp: int(c) for exp, c in val.to_dict().items()})
        return val, _QT_ONE
    if isinstance(val, flint.fmpq_mpoly):
        num_z, den_z = _fmpq_mpoly_to_z_pair(val)
        return num_z, QT_CTX.constant(den_z)
    if isinstance(val, (int, flint.fmpz)):
        return QT_CTX.constant(val), _QT_ONE
    if isinstance(val, flint.fmpq):
        return QT_CTX.constant(val.p), QT_CTX.constant(val.q)
    raise TypeError(f"Cannot convert {type(val)!r} to Q(q, t)")


# ---------------------------------------------------------------------------
# FlintRatAlpha: exact immutable rational functions in Q(alpha)
# ---------------------------------------------------------------------------


class FlintRatAlpha:
    """Immutable canonical rational function in Q(alpha) backed by ``flint.fmpq_poly``.

    Invariants:
    - ``num`` and ``den`` are ``flint.fmpq_poly`` instances.
    - If zero, ``num == 0`` and ``den == 1``.
    - Otherwise ``gcd(num, den) == 1`` and ``den`` is monic (leading coefficient 1).
    """

    __slots__ = ("num", "den")
    num: flint.fmpq_poly
    den: flint.fmpq_poly

    def __init__(self, num: Any = 0, den: Any = 1) -> None:
        if isinstance(num, FlintRatAlpha) and den == 1:
            object.__setattr__(self, "num", num.num)
            object.__setattr__(self, "den", num.den)
            return
        if isinstance(num, FlintRatAlpha) or isinstance(den, FlintRatAlpha):
            a = num if isinstance(num, FlintRatAlpha) else FlintRatAlpha(num)
            b = den if isinstance(den, FlintRatAlpha) else FlintRatAlpha(den)
            q = a / b
            object.__setattr__(self, "num", q.num)
            object.__setattr__(self, "den", q.den)
            return
        n_poly = _to_fmpq_poly(num)
        d_poly = _to_fmpq_poly(den)
        if d_poly.is_zero():
            raise ZeroDivisionError("FlintRatAlpha denominator cannot be zero")
        if n_poly.is_zero():
            object.__setattr__(self, "num", _ALPHA_ZERO)
            object.__setattr__(self, "den", _ALPHA_ONE)
            return
        if d_poly.degree() > 0 and n_poly.degree() > 0:
            g = n_poly.gcd(d_poly)
            if g.degree() > 0:
                n_poly = n_poly // g
                d_poly = d_poly // g
        lc = d_poly.leading_coefficient()
        if lc != _FMPQ_ONE:
            n_poly = n_poly / lc
            d_poly = d_poly / lc
        object.__setattr__(self, "num", n_poly)
        object.__setattr__(self, "den", d_poly)

    @classmethod
    def _from_raw(cls, num: flint.fmpq_poly, den: flint.fmpq_poly) -> FlintRatAlpha:
        obj = cls.__new__(cls)
        object.__setattr__(obj, "num", num)
        object.__setattr__(obj, "den", den)
        return obj

    def __setattr__(self, name: str, value: Any) -> None:
        raise AttributeError("FlintRatAlpha is immutable")

    @classmethod
    def zero(cls) -> FlintRatAlpha:
        return _RAT_ALPHA_ZERO

    @classmethod
    def one(cls) -> FlintRatAlpha:
        return _RAT_ALPHA_ONE

    @classmethod
    def gen(cls) -> FlintRatAlpha:
        return _RAT_ALPHA_GEN

    @classmethod
    def from_int(cls, k: int | flint.fmpz) -> FlintRatAlpha:
        if k == 0:
            return _RAT_ALPHA_ZERO
        if k == 1:
            return _RAT_ALPHA_ONE
        return cls._from_raw(flint.fmpq_poly([k]), _ALPHA_ONE)

    @classmethod
    def from_fmpq(cls, q: flint.fmpq) -> FlintRatAlpha:
        if q == 0:
            return _RAT_ALPHA_ZERO
        if q == 1:
            return _RAT_ALPHA_ONE
        return cls._from_raw(flint.fmpq_poly([q]), _ALPHA_ONE)

    def is_zero(self) -> bool:
        return self.num.is_zero()

    def is_one(self) -> bool:
        return self.num == _ALPHA_ONE and self.den == _ALPHA_ONE

    def __bool__(self) -> bool:
        return not self.num.is_zero()

    def __eq__(self, other: object) -> bool:
        if isinstance(other, FlintRatAlpha):
            return self.num == other.num and self.den == other.den
        if isinstance(other, (int, flint.fmpz, flint.fmpq)):
            return self.den == _ALPHA_ONE and self.num == _to_fmpq_poly(other)
        return NotImplemented

    def __hash__(self) -> int:
        return hash((tuple(self.num.coeffs()), tuple(self.den.coeffs())))

    def __neg__(self) -> FlintRatAlpha:
        if self.num.is_zero():
            return _RAT_ALPHA_ZERO
        return FlintRatAlpha._from_raw(-self.num, self.den)

    def mul_fmpq(self, c: flint.fmpq | int | flint.fmpz) -> FlintRatAlpha:
        """Exact multiplication by a rational scalar (zero polynomial GCD!)."""
        if c == 0 or self.num.is_zero():
            return _RAT_ALPHA_ZERO
        if c == 1:
            return self
        if c == -1:
            return FlintRatAlpha._from_raw(-self.num, self.den)
        return FlintRatAlpha._from_raw(self.num * c, self.den)

    def __add__(self, other: Any) -> FlintRatAlpha:
        if not isinstance(other, FlintRatAlpha):
            other = FlintRatAlpha(other)
        if self.num.is_zero():
            return other
        if other.num.is_zero():
            return self
        d1 = self.den
        d2 = other.den
        if d1 == d2:
            num = self.num + other.num
            if num.is_zero():
                return _RAT_ALPHA_ZERO
            if d1.degree() > 0:
                g = num.gcd(d1)
                if g.degree() > 0:
                    num = num // g
                    den = d1 // g
                    lc = den.leading_coefficient()
                    if lc != _FMPQ_ONE:
                        num = num / lc
                        den = den / lc
                    return FlintRatAlpha._from_raw(num, den)
            return FlintRatAlpha._from_raw(num, d1)
        if d1.degree() == 0:
            # d1 == 1
            return FlintRatAlpha._from_raw(self.num * d2 + other.num, d2)
        if d2.degree() == 0:
            # d2 == 1
            return FlintRatAlpha._from_raw(self.num + other.num * d1, d1)
        g = d1.gcd(d2)
        if g.degree() == 0:
            # Knuth TAOCP 4.5.1: coprime denominators => num and d1*d2 are already coprime!
            num = self.num * d2 + other.num * d1
            if num.is_zero():
                return _RAT_ALPHA_ZERO
            return FlintRatAlpha._from_raw(num, d1 * d2)
        d1p = d1 // g
        d2p = d2 // g
        num = self.num * d2p + other.num * d1p
        if num.is_zero():
            return _RAT_ALPHA_ZERO
        g2 = num.gcd(g)
        if g2.degree() > 0:
            num = num // g2
            den = d1p * (d2 // g2)
        else:
            den = d1p * d2
        lc = den.leading_coefficient()
        if lc != _FMPQ_ONE:
            num = num / lc
            den = den / lc
        return FlintRatAlpha._from_raw(num, den)

    def __radd__(self, other: Any) -> FlintRatAlpha:
        return self.__add__(other)

    def __sub__(self, other: Any) -> FlintRatAlpha:
        if not isinstance(other, FlintRatAlpha):
            other = FlintRatAlpha(other)
        if other.num.is_zero():
            return self
        if self.num.is_zero():
            return -other
        return self.__add__(-other)

    def __rsub__(self, other: Any) -> FlintRatAlpha:
        return FlintRatAlpha(other).__sub__(self)

    def __mul__(self, other: Any) -> FlintRatAlpha:
        if isinstance(other, (int, flint.fmpz, flint.fmpq)):
            return self.mul_fmpq(other)
        if not isinstance(other, FlintRatAlpha):
            other = FlintRatAlpha(other)
        if self.num.is_zero() or other.num.is_zero():
            return _RAT_ALPHA_ZERO
        n1, d1 = self.num, self.den
        n2, d2 = other.num, other.den
        if n1.degree() > 0 and d2.degree() > 0:
            g1 = n1.gcd(d2)
            if g1.degree() > 0:
                n1 = n1 // g1
                d2 = d2 // g1
        if n2.degree() > 0 and d1.degree() > 0:
            g2 = n2.gcd(d1)
            if g2.degree() > 0:
                n2 = n2 // g2
                d1 = d1 // g2
        num = n1 * n2
        den = d1 * d2
        lc = den.leading_coefficient()
        if lc != _FMPQ_ONE:
            num = num / lc
            den = den / lc
        return FlintRatAlpha._from_raw(num, den)

    def __rmul__(self, other: Any) -> FlintRatAlpha:
        return self.__mul__(other)

    def inv(self) -> FlintRatAlpha:
        if self.num.is_zero():
            raise ZeroDivisionError("Cannot invert zero FlintRatAlpha")
        num = self.den
        den = self.num
        lc = den.leading_coefficient()
        if lc != _FMPQ_ONE:
            num = num / lc
            den = den / lc
        return FlintRatAlpha._from_raw(num, den)

    def __truediv__(self, other: Any) -> FlintRatAlpha:
        if isinstance(other, (int, flint.fmpz, flint.fmpq)):
            if other == 0:
                raise ZeroDivisionError("Division by zero")
            if self.num.is_zero():
                return _RAT_ALPHA_ZERO
            return FlintRatAlpha._from_raw(self.num / flint.fmpq(other), self.den)
        if not isinstance(other, FlintRatAlpha):
            other = FlintRatAlpha(other)
        if other.num.is_zero():
            raise ZeroDivisionError("Division by zero FlintRatAlpha")
        if self.num.is_zero():
            return _RAT_ALPHA_ZERO
        return self.__mul__(other.inv())

    def __rtruediv__(self, other: Any) -> FlintRatAlpha:
        return FlintRatAlpha(other).__truediv__(self)

    def __pow__(self, exp: int) -> FlintRatAlpha:
        if exp == 0:
            return _RAT_ALPHA_ONE
        if exp < 0:
            return self.inv() ** (-exp)
        if self.num.is_zero():
            return _RAT_ALPHA_ZERO
        return FlintRatAlpha._from_raw(self.num**exp, self.den**exp)

    def eval_fmpq(self, val: flint.fmpq | int) -> flint.fmpq:
        """Evaluate the rational function at alpha = val in Q."""
        v = flint.fmpq(val)
        den_v = self.den(v)
        if den_v == 0:
            raise ZeroDivisionError(f"Pole at alpha = {v}")
        return self.num(v) / den_v

    def to_sympy(self, alpha_sym: sp.Symbol = ALPHA) -> sp.Expr:
        return flint_alpha_to_sympy(self, alpha_sym=alpha_sym)

    @classmethod
    def from_sympy(cls, expr: sp.Expr, alpha_sym: sp.Symbol = ALPHA) -> FlintRatAlpha:
        return sympy_to_flint_alpha(expr, alpha_sym=alpha_sym)

    def to_str(self) -> str:
        """Exact canonical string representation using variable name ``alpha``."""
        if self.num.is_zero():
            return "0"
        # Convert to primitive integer polynomial ratio for clean human-readable output
        n_z = self.num.numer()
        n_d = self.num.denom()
        d_z = self.den.numer()
        d_d = self.den.denom()
        g = n_d.gcd(d_d)
        num_int = n_z * (d_d // g)
        den_int = d_z * (n_d // g)
        if den_int.leading_coefficient() < 0:
            num_int = -num_int
            den_int = -den_int
        n_s = _fmpz_poly_to_str(num_int, "alpha")
        if den_int == flint.fmpz_poly([1]):
            return n_s
        d_s = _fmpz_poly_to_str(den_int, "alpha")
        if num_int.degree() == 0 and den_int.degree() == 0:
            return f"{n_s}/{d_s}"
        n_wrapped = f"({n_s})" if _needs_parens(n_s) else n_s
        d_wrapped = f"({d_s})" if _needs_parens(d_s) else d_s
        return f"{n_wrapped}/{d_wrapped}"

    @classmethod
    def from_str(cls, s: str) -> FlintRatAlpha:
        """Fast direct FLINT string parser for strings in ``alpha`` (zero SymPy on canonical form)."""
        s = s.strip()
        if s == "0":
            return _RAT_ALPHA_ZERO
        if s == "1":
            return _RAT_ALPHA_ONE

        def _parse_poly(ps: str) -> flint.fmpq_poly:
            mp = flint.fmpz_mpoly(ps, _ALPHA_PARSE_CTX)
            d = mp.to_dict()
            if not d:
                return _ALPHA_ZERO
            max_deg = max(e[0] for e in d)
            coeffs = [0] * (max_deg + 1)
            for (deg,), val in d.items():
                coeffs[deg] = int(val)
            return flint.fmpq_poly(coeffs)

        split = _split_top_level_fraction(s)
        if split is not None:
            n_str, d_str = split
            try:
                return cls(_parse_poly(n_str), _parse_poly(d_str))
            except Exception:
                pass
        else:
            try:
                return cls(_parse_poly(s), _ALPHA_ONE)
            except Exception:
                pass
        return sympy_to_flint_alpha(sp.sympify(s.replace("^", "**"), locals={"alpha": ALPHA}))

    def __repr__(self) -> str:
        return f"FlintRatAlpha({self.to_str()})"

    def __str__(self) -> str:
        return self.to_str()


_RAT_ALPHA_ZERO = FlintRatAlpha._from_raw(_ALPHA_ZERO, _ALPHA_ONE)
_RAT_ALPHA_ONE = FlintRatAlpha._from_raw(_ALPHA_ONE, _ALPHA_ONE)
_RAT_ALPHA_GEN = FlintRatAlpha._from_raw(_ALPHA_GEN, _ALPHA_ONE)


# ---------------------------------------------------------------------------
# FlintRatQT: exact immutable rational functions in Q(q, t)
# ---------------------------------------------------------------------------


class FlintRatQT:
    """Immutable canonical rational function in Q(q, t) backed by ``flint.fmpz_mpoly``.

    Invariants:
    - ``num`` and ``den`` are ``flint.fmpz_mpoly`` elements in ``QT_CTX`` (Z[q, t]).
    - If zero, ``num == 0`` and ``den == 1``.
    - Otherwise ``num.gcd(den) == 1`` over Z[q, t] (including integer content) and
      ``den.leading_coefficient() > 0``.
    """

    __slots__ = ("num", "den")
    num: flint.fmpz_mpoly
    den: flint.fmpz_mpoly

    def __init__(self, num: Any = 0, den: Any = 1) -> None:
        if isinstance(num, FlintRatQT) and den == 1:
            object.__setattr__(self, "num", num.num)
            object.__setattr__(self, "den", num.den)
            return
        n_num, n_den = _to_qt_z_pair(num)
        d_num, d_den = _to_qt_z_pair(den)
        if d_num.is_zero():
            raise ZeroDivisionError("FlintRatQT denominator cannot be zero")
        if n_num.is_zero():
            object.__setattr__(self, "num", _QT_ZERO)
            object.__setattr__(self, "den", _QT_ONE)
            return
        nn = n_num if d_den.is_one() else n_num * d_den
        dd = d_num if n_den.is_one() else d_num * n_den
        if not dd.is_one():
            g = nn.gcd(dd)
            if not g.is_one():
                nn = nn / g
                dd = dd / g
        if dd.leading_coefficient() < 0:
            nn = -nn
            dd = -dd
        object.__setattr__(self, "num", nn)
        object.__setattr__(self, "den", dd)

    @classmethod
    def _from_raw(cls, num: flint.fmpz_mpoly, den: flint.fmpz_mpoly) -> FlintRatQT:
        obj = cls.__new__(cls)
        object.__setattr__(obj, "num", num)
        object.__setattr__(obj, "den", den)
        return obj

    def __setattr__(self, name: str, value: Any) -> None:
        raise AttributeError("FlintRatQT is immutable")

    @classmethod
    def zero(cls) -> FlintRatQT:
        return _RAT_QT_ZERO

    @classmethod
    def one(cls) -> FlintRatQT:
        return _RAT_QT_ONE

    @classmethod
    def q(cls) -> FlintRatQT:
        return _RAT_QT_Q

    @classmethod
    def t(cls) -> FlintRatQT:
        return _RAT_QT_T

    @classmethod
    def from_int(cls, k: int | flint.fmpz) -> FlintRatQT:
        if k == 0:
            return _RAT_QT_ZERO
        if k == 1:
            return _RAT_QT_ONE
        return cls._from_raw(QT_CTX.constant(k), _QT_ONE)

    @classmethod
    def from_fmpq(cls, c: flint.fmpq) -> FlintRatQT:
        if c == 0:
            return _RAT_QT_ZERO
        if c == 1:
            return _RAT_QT_ONE
        return cls._from_raw(QT_CTX.constant(c.p), QT_CTX.constant(c.q))

    def is_zero(self) -> bool:
        return self.num.is_zero()

    def is_one(self) -> bool:
        return self.num.is_one() and self.den.is_one()

    def __bool__(self) -> bool:
        return not self.num.is_zero()

    def __eq__(self, other: object) -> bool:
        if isinstance(other, FlintRatQT):
            return self.num == other.num and self.den == other.den
        if isinstance(other, (int, flint.fmpz)):
            return self.den.is_one() and self.num == QT_CTX.constant(other)
        if isinstance(other, flint.fmpq):
            return self.num == QT_CTX.constant(other.p) and self.den == QT_CTX.constant(other.q)
        return NotImplemented

    def __hash__(self) -> int:
        return hash((tuple(self.num.terms()), tuple(self.den.terms())))

    def __neg__(self) -> FlintRatQT:
        if self.num.is_zero():
            return _RAT_QT_ZERO
        return FlintRatQT._from_raw(-self.num, self.den)

    def mul_fmpq(self, c: flint.fmpq | int | flint.fmpz) -> FlintRatQT:
        """Exact multiplication by a rational scalar with ZERO polynomial GCD!"""
        if c == 0 or self.num.is_zero():
            return _RAT_QT_ZERO
        if c == 1:
            return self
        if c == -1:
            return FlintRatQT._from_raw(-self.num, self.den)
        if isinstance(c, flint.fmpq):
            p = c.p
            r = c.q
        else:
            p = flint.fmpz(c)
            r = _FMPZ_ONE
        num = self.num
        den = self.den
        if p != 1 and p != -1:
            g1 = abs(p).gcd(den.content())
            if g1 != 1:
                p = p // g1
                den = den / g1
        if r != 1:
            g2 = r.gcd(num.content())
            if g2 != 1:
                r = r // g2
                num = num / g2
        if p != 1:
            num = num * p
        if r != 1:
            den = den * r
        return FlintRatQT._from_raw(num, den)

    def __add__(self, other: Any) -> FlintRatQT:
        if not isinstance(other, FlintRatQT):
            other = FlintRatQT(other)
        if self.num.is_zero():
            return other
        if other.num.is_zero():
            return self
        d1 = self.den
        d2 = other.den
        if d1 == d2:
            num = self.num + other.num
            if num.is_zero():
                return _RAT_QT_ZERO
            if not d1.is_one():
                g = num.gcd(d1)
                if not g.is_one():
                    num = num / g
                    den = d1 / g
                    if den.leading_coefficient() < 0:
                        num = -num
                        den = -den
                    return FlintRatQT._from_raw(num, den)
            return FlintRatQT._from_raw(num, d1)
        if d1.is_one():
            num = self.num * d2 + other.num
            if num.is_zero():
                return _RAT_QT_ZERO
            return FlintRatQT._from_raw(num, d2)
        if d2.is_one():
            num = self.num + other.num * d1
            if num.is_zero():
                return _RAT_QT_ZERO
            return FlintRatQT._from_raw(num, d1)
        g = d1.gcd(d2)
        if g.is_one():
            # Knuth UFD theorem: coprime denominators => num and d1*d2 are already coprime!
            num = self.num * d2 + other.num * d1
            if num.is_zero():
                return _RAT_QT_ZERO
            return FlintRatQT._from_raw(num, d1 * d2)
        d1p = d1 / g
        d2p = d2 / g
        num = self.num * d2p + other.num * d1p
        if num.is_zero():
            return _RAT_QT_ZERO
        g2 = num.gcd(g)
        if not g2.is_one():
            num = num / g2
            den = d1p * (d2 / g2)
        else:
            den = d1p * d2
        if den.leading_coefficient() < 0:
            num = -num
            den = -den
        return FlintRatQT._from_raw(num, den)

    def __radd__(self, other: Any) -> FlintRatQT:
        return self.__add__(other)

    def __sub__(self, other: Any) -> FlintRatQT:
        if not isinstance(other, FlintRatQT):
            other = FlintRatQT(other)
        if other.num.is_zero():
            return self
        if self.num.is_zero():
            return -other
        return self.__add__(-other)

    def __rsub__(self, other: Any) -> FlintRatQT:
        return FlintRatQT(other).__sub__(self)

    def __mul__(self, other: Any) -> FlintRatQT:
        if isinstance(other, (int, flint.fmpz, flint.fmpq)):
            return self.mul_fmpq(other)
        if not isinstance(other, FlintRatQT):
            other = FlintRatQT(other)
        if self.num.is_zero() or other.num.is_zero():
            return _RAT_QT_ZERO
        n1, d1 = self.num, self.den
        n2, d2 = other.num, other.den
        if not d2.is_one() and not n1.is_one():
            g1 = n1.gcd(d2)
            if not g1.is_one():
                n1 = n1 / g1
                d2 = d2 / g1
        if not d1.is_one() and not n2.is_one():
            g2 = n2.gcd(d1)
            if not g2.is_one():
                n2 = n2 / g2
                d1 = d1 / g2
        num = n1 * n2
        den = d1 * d2
        if den.leading_coefficient() < 0:
            num = -num
            den = -den
        return FlintRatQT._from_raw(num, den)

    def __rmul__(self, other: Any) -> FlintRatQT:
        return self.__mul__(other)

    def inv(self) -> FlintRatQT:
        if self.num.is_zero():
            raise ZeroDivisionError("Cannot invert zero FlintRatQT")
        num = self.den
        den = self.num
        if den.leading_coefficient() < 0:
            num = -num
            den = -den
        return FlintRatQT._from_raw(num, den)

    def __truediv__(self, other: Any) -> FlintRatQT:
        if isinstance(other, (int, flint.fmpz, flint.fmpq)):
            if other == 0:
                raise ZeroDivisionError("Division by zero")
            if self.num.is_zero():
                return _RAT_QT_ZERO
            return self.mul_fmpq(_FMPQ_ONE / flint.fmpq(other))
        if not isinstance(other, FlintRatQT):
            other = FlintRatQT(other)
        if other.num.is_zero():
            raise ZeroDivisionError("Division by zero FlintRatQT")
        if self.num.is_zero():
            return _RAT_QT_ZERO
        return self.__mul__(other.inv())

    def __rtruediv__(self, other: Any) -> FlintRatQT:
        return FlintRatQT(other).__truediv__(self)

    def __pow__(self, exp: int) -> FlintRatQT:
        if exp == 0:
            return _RAT_QT_ONE
        if exp < 0:
            return self.inv() ** (-exp)
        if self.num.is_zero():
            return _RAT_QT_ZERO
        return FlintRatQT._from_raw(self.num**exp, self.den**exp)

    def limit_q_eq_t(self, target: str = "0") -> flint.fmpq:
        """Exact limit along q = t as t -> 0 (target='0') or t -> oo (target='oo')."""
        if self.num.is_zero():
            return _FMPQ_ZERO
        num_t = self.num.compose(_QT_T, _QT_T)
        den_t = self.den.compose(_QT_T, _QT_T)
        if den_t.is_zero():
            raise ZeroDivisionError("Pole along q = t")
        if num_t.is_zero():
            return _FMPQ_ZERO
        nd = {e[1]: int(c) for e, c in num_t.to_dict().items()}
        dd = {e[1]: int(c) for e, c in den_t.to_dict().items()}
        if target == "0":
            n_min = min(nd)
            d_min = min(dd)
            if n_min > d_min:
                return _FMPQ_ZERO
            if n_min < d_min:
                raise ZeroDivisionError("Pole at q = t = 0")
            return flint.fmpq(nd[n_min], dd[d_min])
        if target in ("oo", "inf"):
            n_max = max(nd)
            d_max = max(dd)
            if n_max < d_max:
                return _FMPQ_ZERO
            if n_max > d_max:
                raise ZeroDivisionError("Pole at q = t = oo")
            return flint.fmpq(nd[n_max], dd[d_max])
        raise ValueError(f"Unknown target {target!r}; expected '0' or 'oo'")

    def to_sympy(self, q_sym: sp.Symbol = Q, t_sym: sp.Symbol = T) -> sp.Expr:
        return flint_qt_to_sympy(self, q_sym=q_sym, t_sym=t_sym)

    @classmethod
    def from_sympy(cls, expr: sp.Expr, q_sym: sp.Symbol = Q, t_sym: sp.Symbol = T) -> FlintRatQT:
        return sympy_to_flint_qt(expr, q_sym=q_sym, t_sym=t_sym)

    def to_str(self) -> str:
        """Exact canonical string representation using variables ``q, t``."""
        if self.num.is_zero():
            return "0"
        n_s = str(self.num)
        if self.den.is_one():
            return n_s
        d_s = str(self.den)
        if self.num.is_constant() and self.den.is_constant():
            return f"{n_s}/{d_s}"
        n_wrapped = f"({n_s})" if _needs_parens(n_s) else n_s
        d_wrapped = f"({d_s})" if _needs_parens(d_s) else d_s
        return f"{n_wrapped}/{d_wrapped}"

    @classmethod
    def from_str(cls, s: str) -> FlintRatQT:
        """Fast direct FLINT string parser for strings emitted by ``to_str()``."""
        s = s.strip()
        if s == "0":
            return _RAT_QT_ZERO
        if s == "1":
            return _RAT_QT_ONE
        split = _split_top_level_fraction(s)
        if split is not None:
            n_str, d_str = split
            try:
                return cls(flint.fmpz_mpoly(n_str, QT_CTX), flint.fmpz_mpoly(d_str, QT_CTX))
            except Exception:
                pass
        else:
            try:
                return cls(flint.fmpz_mpoly(s, QT_CTX), _QT_ONE)
            except Exception:
                pass
        return sympy_to_flint_qt(sp.sympify(s.replace("^", "**"), locals={"q": Q, "t": T}))

    def __repr__(self) -> str:
        return f"FlintRatQT({self.to_str()})"

    def __str__(self) -> str:
        return self.to_str()


_RAT_QT_ZERO = FlintRatQT._from_raw(_QT_ZERO, _QT_ONE)
_RAT_QT_ONE = FlintRatQT._from_raw(_QT_ONE, _QT_ONE)
_RAT_QT_Q = FlintRatQT._from_raw(_QT_Q, _QT_ONE)
_RAT_QT_T = FlintRatQT._from_raw(_QT_T, _QT_ONE)


# ---------------------------------------------------------------------------
# String formatting & parsing helpers
# ---------------------------------------------------------------------------


def _needs_parens(s: str) -> bool:
    if not s:
        return False
    # Wrap if there is a binary + or - (not just a leading unary -) or space
    body = s[1:] if s[0] == "-" else s
    return ("+" in body) or ("-" in body) or (" " in body)


def _fmpz_poly_to_str(poly: flint.fmpz_poly, var: str) -> str:
    if poly.is_zero():
        return "0"
    coeffs = poly.coeffs()
    deg = len(coeffs) - 1
    parts: list[str] = []
    for k in range(deg, -1, -1):
        c = int(coeffs[k])
        if c == 0:
            continue
        sign = "-" if c < 0 else "+"
        ac = abs(c)
        if k == 0:
            term = str(ac)
        elif k == 1:
            term = var if ac == 1 else f"{ac}*{var}"
        else:
            term = f"{var}^{k}" if ac == 1 else f"{ac}*{var}^{k}"
        if not parts:
            parts.append(f"-{term}" if sign == "-" else term)
        else:
            parts.append(f" {sign} {term}")
    return "".join(parts)


def _strip_outer_parens(s: str) -> str:
    s = s.strip()
    while len(s) >= 2 and s[0] == "(" and s[-1] == ")":
        depth = 0
        matched = True
        for i, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and i < len(s) - 1:
                    matched = False
                    break
        if matched and depth == 0:
            s = s[1:-1].strip()
        else:
            break
    return s


def _split_top_level_fraction(s: str) -> tuple[str, str] | None:
    depth = 0
    slash_pos = -1
    for i, ch in enumerate(s):
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        elif ch == "/" and depth == 0:
            if slash_pos != -1:
                return None
            slash_pos = i
    if slash_pos == -1:
        return None
    return _strip_outer_parens(s[:slash_pos]), _strip_outer_parens(s[slash_pos + 1 :])


# ---------------------------------------------------------------------------
# SymPy <-> FLINT exact converters
# ---------------------------------------------------------------------------


def fmpq_to_sympy(val: flint.fmpq | flint.fmpz | int) -> sp.Rational:
    if isinstance(val, flint.fmpq):
        return sp.Rational(int(val.p), int(val.q))
    return sp.Integer(int(val))


def sympy_to_fmpq(expr: Any) -> flint.fmpq:
    if isinstance(expr, flint.fmpq):
        return expr
    if isinstance(expr, (int, flint.fmpz)):
        return flint.fmpq(int(expr))
    rat = sp.Rational(sp.nsimplify(expr) if not isinstance(expr, (sp.Rational, sp.Integer)) else expr)
    return flint.fmpq(int(rat.p), int(rat.q))


def flint_alpha_to_sympy(val: FlintRatAlpha, alpha_sym: sp.Symbol = ALPHA) -> sp.Expr:
    if val.num.is_zero():
        return sp.Integer(0)
    n_z = val.num.numer()
    n_d = val.num.denom()
    d_z = val.den.numer()
    d_d = val.den.denom()
    g = n_d.gcd(d_d)
    num_int = n_z * (d_d // g)
    den_int = d_z * (n_d // g)
    if den_int.leading_coefficient() < 0:
        num_int = -num_int
        den_int = -den_int

    def _poly_expr(p: flint.fmpz_poly) -> sp.Expr:
        terms = []
        for k, c in enumerate(p.coeffs()):
            ci = int(c)
            if ci == 0:
                continue
            if k == 0:
                terms.append(sp.Integer(ci))
            elif k == 1:
                terms.append(sp.Integer(ci) * alpha_sym if ci != 1 else alpha_sym)
            else:
                terms.append(sp.Integer(ci) * (alpha_sym**k) if ci != 1 else (alpha_sym**k))
        return sp.Add(*terms) if terms else sp.Integer(0)

    n_expr = _poly_expr(num_int)
    if den_int == flint.fmpz_poly([1]):
        return n_expr
    d_expr = _poly_expr(den_int)
    if den_int.degree() == 0 and num_int.degree() == 0:
        return sp.Rational(int(num_int[0]), int(den_int[0]))
    return n_expr / d_expr


def sympy_to_flint_alpha(expr: Any, alpha_sym: sp.Symbol = ALPHA) -> FlintRatAlpha:
    if isinstance(expr, FlintRatAlpha):
        return expr
    if isinstance(expr, (int, flint.fmpz)):
        return FlintRatAlpha.from_int(expr)
    if isinstance(expr, flint.fmpq):
        return FlintRatAlpha.from_fmpq(expr)
    sexpr = sp.together(sp.sympify(expr))
    if sexpr == 0:
        return _RAT_ALPHA_ZERO
    num_s, den_s = sp.fraction(sexpr)

    def _to_poly(p_expr: sp.Expr) -> flint.fmpq_poly:
        p = sp.Poly(p_expr, alpha_sym, domain="QQ")
        coeffs = [flint.fmpq(int(c.numerator), int(c.denominator)) for c in reversed(p.all_coeffs())]
        return flint.fmpq_poly(coeffs)

    return FlintRatAlpha(_to_poly(num_s), _to_poly(den_s))


def _fmpz_mpoly_to_sympy(p: flint.fmpz_mpoly, q_sym: sp.Symbol, t_sym: sp.Symbol) -> sp.Expr:
    if p.is_zero():
        return sp.Integer(0)
    terms: list[sp.Expr] = []
    for (eq, et), c in p.to_dict().items():
        ci = int(c)
        factors: list[sp.Expr] = []
        if ci != 1 or (eq == 0 and et == 0):
            factors.append(sp.Integer(ci))
        if eq == 1:
            factors.append(q_sym)
        elif eq > 1:
            factors.append(q_sym**eq)
        if et == 1:
            factors.append(t_sym)
        elif et > 1:
            factors.append(t_sym**et)
        terms.append(factors[0] if len(factors) == 1 else sp.Mul(*factors))
    return terms[0] if len(terms) == 1 else sp.Add(*terms)


def flint_qt_to_sympy(val: FlintRatQT, q_sym: sp.Symbol = Q, t_sym: sp.Symbol = T) -> sp.Expr:
    if val.num.is_zero():
        return sp.Integer(0)
    if val.num.is_constant() and val.den.is_constant():
        return sp.Rational(int(val.num.leading_coefficient()), int(val.den.leading_coefficient()))
    n_expr = _fmpz_mpoly_to_sympy(val.num, q_sym, t_sym)
    if val.den.is_one():
        return n_expr
    d_expr = _fmpz_mpoly_to_sympy(val.den, q_sym, t_sym)
    return n_expr / d_expr


def sympy_to_flint_qt(expr: Any, q_sym: sp.Symbol = Q, t_sym: sp.Symbol = T) -> FlintRatQT:
    if isinstance(expr, FlintRatQT):
        return expr
    if isinstance(expr, (int, flint.fmpz)):
        return FlintRatQT.from_int(expr)
    if isinstance(expr, flint.fmpq):
        return FlintRatQT.from_fmpq(expr)
    sexpr = sp.together(sp.sympify(expr))
    if sexpr == 0:
        return _RAT_QT_ZERO
    num_s, den_s = sp.fraction(sexpr)

    def _to_z_pair(p_expr: sp.Expr) -> tuple[flint.fmpz_mpoly, flint.fmpz]:
        p = sp.Poly(p_expr, q_sym, t_sym, domain="QQ")
        terms = p.terms()
        if not terms:
            return _QT_ZERO, _FMPZ_ONE
        lcm_den = 1
        for _, coeff in terms:
            cd = int(coeff.denominator)
            if cd != 1:
                lcm_den = (lcm_den // math_gcd(lcm_den, cd)) * cd
        z_dict = {
            (int(e[0]), int(e[1])): int(c.numerator) * (lcm_den // int(c.denominator))
            for e, c in terms
        }
        return QT_CTX.from_dict(z_dict), flint.fmpz(lcm_den)

    n_poly, n_den = _to_z_pair(num_s)
    d_poly, d_den = _to_z_pair(den_s)
    return FlintRatQT(n_poly * d_den, d_poly * n_den)


# ---------------------------------------------------------------------------
# O(n^2) triangular solves, sparse-aware triangular inversion, auto-detection
# ---------------------------------------------------------------------------


def _field_zero_one(field: str) -> tuple[Any, Any]:
    if field == "q":
        return _FMPQ_ZERO, _FMPQ_ONE
    if field == "z":
        return 0, 1
    if field == "alpha":
        return _RAT_ALPHA_ZERO, _RAT_ALPHA_ONE
    if field == "qt":
        return _RAT_QT_ZERO, _RAT_QT_ONE
    raise ValueError(f"Unknown field {field!r}; expected 'q', 'z', 'alpha', or 'qt'")


def _is_zero_elem(val: Any) -> bool:
    if isinstance(val, (FlintRatAlpha, FlintRatQT)):
        return val.is_zero()
    return val == 0


def _is_one_elem(val: Any) -> bool:
    if isinstance(val, (FlintRatAlpha, FlintRatQT)):
        return val.is_one()
    return val == 1


def solve_lower_triangular(
    L: Sequence[Sequence[Any]],
    b: Sequence[Any],
    zero: Any = _FMPQ_ZERO,
) -> list[Any]:
    """Solve L * x = b for lower-triangular L in O(n^2) exact field operations."""
    n = len(L)
    x = [zero] * n
    for i in range(n):
        row = L[i]
        acc = b[i]
        for j in range(i):
            lij = row[j]
            if not _is_zero_elem(lij):
                xj = x[j]
                if not _is_zero_elem(xj):
                    acc = acc - lij * xj
        diag = row[i]
        if _is_zero_elem(diag):
            raise ZeroDivisionError(f"Singular lower-triangular matrix at row {i}")
        if _is_zero_elem(acc):
            x[i] = zero
        elif _is_one_elem(diag):
            x[i] = acc
        else:
            x[i] = acc / diag
    return x


def solve_upper_triangular(
    U: Sequence[Sequence[Any]],
    b: Sequence[Any],
    zero: Any = _FMPQ_ZERO,
) -> list[Any]:
    """Solve U * x = b for upper-triangular U in O(n^2) exact field operations."""
    n = len(U)
    x = [zero] * n
    for i in range(n - 1, -1, -1):
        row = U[i]
        acc = b[i]
        for j in range(i + 1, n):
            uij = row[j]
            if not _is_zero_elem(uij):
                xj = x[j]
                if not _is_zero_elem(xj):
                    acc = acc - uij * xj
        diag = row[i]
        if _is_zero_elem(diag):
            raise ZeroDivisionError(f"Singular upper-triangular matrix at row {i}")
        if _is_zero_elem(acc):
            x[i] = zero
        elif _is_one_elem(diag):
            x[i] = acc
        else:
            x[i] = acc / diag
    return x


def invert_lower_triangular(
    L: Sequence[Sequence[Any]],
    zero: Any = _FMPQ_ZERO,
    one: Any = _FMPQ_ONE,
) -> list[list[Any]]:
    """Invert a lower-triangular matrix via sparse-aware forward substitution.

    Each column j (or row i) uses exact forward substitution, skipping all zero entries
    and avoiding division whenever diagonal entries equal 1.
    """
    n = len(L)
    inv: list[list[Any]] = [[zero] * n for _ in range(n)]
    # Pre-extract nonzero off-diagonal entries per row for sparse inner loop
    row_nz: list[list[tuple[int, Any]]] = [
        [(k, L[i][k]) for k in range(i) if not _is_zero_elem(L[i][k])]
        for i in range(n)
    ]
    diag_inv: list[Any] = []
    diag_is_one: list[bool] = []
    for i in range(n):
        d = L[i][i]
        if _is_zero_elem(d):
            raise ZeroDivisionError(f"Singular lower-triangular matrix at row {i}")
        is1 = _is_one_elem(d)
        diag_is_one.append(is1)
        diag_inv.append(one if is1 else (one / d))
        inv[i][i] = diag_inv[i]

    for i in range(1, n):
        nz = row_nz[i]
        if not nz:
            continue
        inv_i = inv[i]
        di = diag_inv[i]
        is1 = diag_is_one[i]
        # Compute row i of L^{-1}: for j < i, inv[i][j] = -(1/L[i][i]) * sum_{j <= k < i} L[i][k] * inv[k][j]
        for j in range(i):
            acc = zero
            for k, lik in nz:
                if k < j:
                    continue
                vkj = inv[k][j]
                if not _is_zero_elem(vkj):
                    acc = acc + lik * vkj
            if not _is_zero_elem(acc):
                inv_i[j] = -acc if is1 else -(acc * di)
    return inv


def invert_upper_triangular(
    U: Sequence[Sequence[Any]],
    zero: Any = _FMPQ_ZERO,
    one: Any = _FMPQ_ONE,
) -> list[list[Any]]:
    """Invert an upper-triangular matrix via sparse-aware back substitution."""
    n = len(U)
    inv: list[list[Any]] = [[zero] * n for _ in range(n)]
    row_nz: list[list[tuple[int, Any]]] = [
        [(k, U[i][k]) for k in range(i + 1, n) if not _is_zero_elem(U[i][k])]
        for i in range(n)
    ]
    diag_inv: list[Any] = []
    diag_is_one: list[bool] = []
    for i in range(n):
        d = U[i][i]
        if _is_zero_elem(d):
            raise ZeroDivisionError(f"Singular upper-triangular matrix at row {i}")
        is1 = _is_one_elem(d)
        diag_is_one.append(is1)
        diag_inv.append(one if is1 else (one / d))
        inv[i][i] = diag_inv[i]

    for i in range(n - 2, -1, -1):
        nz = row_nz[i]
        if not nz:
            continue
        inv_i = inv[i]
        di = diag_inv[i]
        is1 = diag_is_one[i]
        # inv[i][j] = -(1/U[i][i]) * sum_{i < k <= j} U[i][k] * inv[k][j]
        for j in range(i + 1, n):
            acc = zero
            for k, uik in nz:
                if k > j:
                    break
                vkj = inv[k][j]
                if not _is_zero_elem(vkj):
                    acc = acc + uik * vkj
            if not _is_zero_elem(acc):
                inv_i[j] = -acc if is1 else -(acc * di)
    return inv


def detect_triangularity(
    mat: Sequence[Sequence[Any]],
) -> tuple[str, tuple[list[int], list[int]] | None]:
    """Detect matrix structure: 'diagonal', 'lower', 'upper', 'permuted_lower', or 'dense'.

    If 'permuted_lower', returns ``('permuted_lower', (row_perm, col_perm))`` such that
    ``L[a][b] = mat[row_perm[a]][col_perm[b]]`` is lower triangular with nonzero diagonal.
    Uses O(nnz) Kahn peeling to detect permuted triangularity (e.g. ``e -> m``).
    """
    n = len(mat)
    if n == 0:
        return "diagonal", None
    is_lower = True
    is_upper = True
    for i in range(n):
        row = mat[i]
        for j in range(n):
            if not _is_zero_elem(row[j]):
                if j > i:
                    is_lower = False
                elif j < i:
                    is_upper = False
        if not is_lower and not is_upper:
            break
    if is_lower and is_upper:
        return "diagonal", None
    if is_lower:
        return "lower", None
    if is_upper:
        return "upper", None

    # Kahn's peeling algorithm: repeatedly find a row with exactly 1 active nonzero column.
    row_cols: list[set[int]] = []
    col_rows: list[list[int]] = [[] for _ in range(n)]
    for i in range(n):
        cols_i: set[int] = set()
        row = mat[i]
        for j in range(n):
            if not _is_zero_elem(row[j]):
                cols_i.add(j)
                col_rows[j].append(i)
        row_cols.append(cols_i)

    queue = [i for i in range(n) if len(row_cols[i]) == 1]
    row_perm: list[int] = []
    col_perm: list[int] = []
    used_rows = [False] * n
    used_cols = [False] * n

    while queue:
        r = queue.pop()
        if used_rows[r] or len(row_cols[r]) != 1:
            continue
        c = next(iter(row_cols[r]))
        if used_cols[c]:
            continue
        used_rows[r] = True
        used_cols[c] = True
        row_perm.append(r)
        col_perm.append(c)
        for rr in col_rows[c]:
            if not used_rows[rr]:
                row_cols[rr].discard(c)
                if len(row_cols[rr]) == 1:
                    queue.append(rr)

    if len(row_perm) == n:
        return "permuted_lower", (row_perm, col_perm)
    return "dense", None


def _invert_dense_field(
    mat: Sequence[Sequence[Any]],
    zero: Any,
    one: Any,
) -> list[list[Any]]:
    """Exact Gauss-Jordan elimination over an arbitrary field."""
    n = len(mat)
    aug = [list(mat[i]) + [one if j == i else zero for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if not _is_zero_elem(aug[r][col]):
                piv = r
                break
        if piv == -1:
            raise ZeroDivisionError(f"Singular matrix at column {col}")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        if not _is_one_elem(pv):
            inv_pv = one / pv
            row_c = aug[col]
            for j in range(col, 2 * n):
                if not _is_zero_elem(row_c[j]):
                    row_c[j] = row_c[j] * inv_pv
        row_c = aug[col]
        for r in range(n):
            if r == col:
                continue
            fac = aug[r][col]
            if _is_zero_elem(fac):
                continue
            row_r = aug[r]
            row_r[col] = zero
            for j in range(col + 1, 2 * n):
                if not _is_zero_elem(row_c[j]):
                    row_r[j] = row_r[j] - fac * row_c[j]
    return [row[n:] for row in aug]


def invert_matrix(
    mat: Sequence[Sequence[Any]],
    field: str = "q",
) -> tuple[list[list[Any]], str]:
    """Invert an n x n matrix using automatic triangularity detection.

    Returns ``(inverse_matrix, detected_kind)`` where ``detected_kind`` is one of
    ``'diagonal'``, ``'lower'``, ``'upper'``, ``'permuted_lower'``, or ``'dense'``.
    """
    n = len(mat)
    zero, one = _field_zero_one(field)
    if n == 0:
        return [], "diagonal"

    kind, perms = detect_triangularity(mat)
    if kind == "diagonal":
        inv = [[zero] * n for _ in range(n)]
        for i in range(n):
            d = mat[i][i]
            if _is_zero_elem(d):
                raise ZeroDivisionError(f"Singular diagonal matrix at {i}")
            inv[i][i] = one if _is_one_elem(d) else (one / d)
        return inv, kind

    if kind == "lower":
        return invert_lower_triangular(mat, zero=zero, one=one), kind

    if kind == "upper":
        return invert_upper_triangular(mat, zero=zero, one=one), kind

    if kind == "permuted_lower":
        assert perms is not None
        row_perm, col_perm = perms
        L = [[mat[row_perm[i]][col_perm[j]] for j in range(n)] for i in range(n)]
        L_inv = invert_lower_triangular(L, zero=zero, one=one)
        # P_r * A * P_c = L  ==>  A^{-1} = P_c * L^{-1} * P_r
        # i.e. inv[col_perm[i]][row_perm[j]] = L_inv[i][j]
        inv = [[zero] * n for _ in range(n)]
        for i in range(n):
            ci = col_perm[i]
            l_row = L_inv[i]
            inv_row = inv[ci]
            for j in range(n):
                val = l_row[j]
                if not _is_zero_elem(val):
                    inv_row[row_perm[j]] = val
        return inv, kind

    # Dense fallback
    if field == "q":
        M = flint.fmpq_mat([[mat[i][j] for j in range(n)] for i in range(n)])
        Minv = M.inv()
        return [[Minv[i, j] for j in range(n)] for i in range(n)], kind
    if field == "z":
        M = flint.fmpq_mat([[flint.fmpq(mat[i][j]) for j in range(n)] for i in range(n)])
        Minv = M.inv()
        return [[Minv[i, j] for j in range(n)] for i in range(n)], kind
    return _invert_dense_field(mat, zero=zero, one=one), kind


# ---------------------------------------------------------------------------
# Pure-integer monomial product & classical FLINT basis transitions
# ---------------------------------------------------------------------------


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
    circ_indices = [tag for _, _, _, pair in alt_spart for tag in pair if len(tag) == 2]
    nb_a = sum(1 for tag in circ_indices if tag[0] == "a")
    perm = [tag[1] if tag[0] == "a" else tag[1] + nb_a for tag in circ_indices]
    sign = -1 if (inversion_count(perm) & 1) else 1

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


@lru_cache(maxsize=16384)
def monomial_product_int(left: Superpartition, right: Superpartition) -> dict[Superpartition, int]:
    """Pure-integer product m_left * m_right in the monomial basis (C++20 accelerated)."""
    if len(left) == 0:
        return {right: 1}
    if len(right) == 0:
        return {left: 1}
    from .._native_bridge import HAS_NATIVE, n1_monomial_product

    if HAS_NATIVE:
        raw = n1_monomial_product(left.fermionic, left.bosonic, right.fermionic, right.bosonic)
        return {Superpartition(f, b): c for (f, b), c in raw.items()}
    alt_a = _switch_notation(left, "a", len(right))
    alt_b = _switch_notation(right, "b", len(left))
    seen: set[tuple[tuple[int, str, tuple, tuple], ...]] = set()
    for perm_b in multiset_permutations(list(alt_b)):
        added = _add_alt_sparts(alt_a, tuple(perm_b))
        if added is not None:
            seen.add(added)
    res: dict[Superpartition, int] = {}
    for alt in seen:
        c = _prod_coeff(alt)
        if c == 0:
            continue
        spart = _switch_back(alt)
        res[spart] = res.get(spart, 0) + c
    return {k: v for k, v in res.items() if v != 0}


def _mul_monomial_int_dicts(
    d1: Mapping[Superpartition, int],
    d2: Mapping[Superpartition, int],
) -> dict[Superpartition, int]:
    out: dict[Superpartition, int] = {}
    for sp1, c1 in d1.items():
        for sp2, c2 in d2.items():
            c12 = c1 * c2
            for sp3, c3 in monomial_product_int(sp1, sp2).items():
                out[sp3] = out.get(sp3, 0) + c12 * c3
    return {k: v for k, v in out.items() if v != 0}


def _mul_multiplicative_field_dicts(
    d1: Mapping[Superpartition, Any],
    d2: Mapping[Superpartition, Any],
) -> dict[Superpartition, Any]:
    out: dict[Superpartition, Any] = {}
    for sp1, c1 in d1.items():
        for sp2, c2 in d2.items():
            sgn, sp3 = sp1.multiply_multiplicative(sp2)
            if sgn == 0:
                continue
            prod = c1 * c2
            if sgn < 0:
                prod = -prod
            if sp3 in out:
                out[sp3] = out[sp3] + prod
            else:
                out[sp3] = prod
    return {k: v for k, v in out.items() if not _is_zero_elem(v)}


@lru_cache(maxsize=4096)
def _flint_p_to_m_on_basis(spart: Superpartition) -> dict[Superpartition, int]:
    if len(spart) == 0:
        return {Superpartition((), ()): 1}
    from .._native_bridge import HAS_NATIVE, n1_p_to_m

    if HAS_NATIVE:
        return {Superpartition(f, b): c for (f, b), c in n1_p_to_m(spart.fermionic, spart.bosonic).items()}
    acc: dict[Superpartition, int] = {Superpartition((), ()): 1}
    for k in spart.fermionic:
        acc = _mul_monomial_int_dicts(acc, {Superpartition((k,), ()): 1})
    for k in spart.bosonic:
        acc = _mul_monomial_int_dicts(acc, {Superpartition((), (k,)): 1})
    return acc


@lru_cache(maxsize=4096)
def _flint_e_to_m_on_basis(spart: Superpartition) -> dict[Superpartition, int]:
    if len(spart) == 0:
        return {Superpartition((), ()): 1}
    from .._native_bridge import HAS_NATIVE, n1_e_to_m

    if HAS_NATIVE:
        return {Superpartition(f, b): c for (f, b), c in n1_e_to_m(spart.fermionic, spart.bosonic).items()}
    acc: dict[Superpartition, int] = {Superpartition((), ()): 1}
    for k in spart.fermionic:
        acc = _mul_monomial_int_dicts(acc, {Superpartition((0,), (1,) * k): 1})
    for k in spart.bosonic:
        acc = _mul_monomial_int_dicts(acc, {Superpartition((), (1,) * k): 1})
    return acc


@lru_cache(maxsize=4096)
def _flint_h_to_m_on_basis(spart: Superpartition) -> dict[Superpartition, int]:
    if len(spart) == 0:
        return {Superpartition((), ()): 1}
    from .._native_bridge import HAS_NATIVE, n1_h_to_m

    if HAS_NATIVE:
        return {Superpartition(f, b): c for (f, b), c in n1_h_to_m(spart.fermionic, spart.bosonic).items()}
    acc: dict[Superpartition, int] = {Superpartition((), ()): 1}
    for k in spart.fermionic:
        h_tilde_k = {sp_i: sp_i.fermionic[0] + 1 for sp_i in superpartitions(k, 1)}
        acc = _mul_monomial_int_dicts(acc, h_tilde_k)
    for k in spart.bosonic:
        h_k = {sp_i: 1 for sp_i in superpartitions(k, 0)}
        acc = _mul_monomial_int_dicts(acc, h_k)
    return acc


# ---------------------------------------------------------------------------
# FLINT scalar product weights z_Lambda and closed-form norms
# ---------------------------------------------------------------------------


def flint_z_lambda(spart: Superpartition) -> flint.fmpq:
    """Classical z_Lambda = (-1)^{m(m-1)/2} * prod_k k^{n_k} n_k! as fmpq."""
    m = spart.fermionic_degree
    sign = -1 if ((m * (m - 1)) // 2) & 1 else 1
    counts = Counter(spart.bosonic)
    val = 1
    for k, mult in counts.items():
        val *= (k**mult) * factorial(mult)
    return flint.fmpq(sign * val)


def flint_z_lambda_alpha(spart: Superpartition) -> FlintRatAlpha:
    """Alpha-deformed scalar product weight <p_Lambda, p_Lambda>_alpha in Q(alpha)."""
    z = flint_z_lambda(spart)
    ell = len(spart)
    coeffs = [_FMPQ_ZERO] * ell + [z]
    return FlintRatAlpha._from_raw(flint.fmpq_poly(coeffs), _ALPHA_ONE)


@lru_cache(maxsize=256)
def _one_minus_q_pow(k: int) -> flint.fmpz_mpoly:
    return _QT_ONE - (_QT_Q**k)


@lru_cache(maxsize=256)
def _one_minus_t_pow(k: int) -> flint.fmpz_mpoly:
    return _QT_ONE - (_QT_T**k)


def flint_z_lambda_qt(spart: Superpartition) -> FlintRatQT:
    """(q, t)-deformed scalar product weight <p_Lambda, p_Lambda>_{q,t} in Q(q, t)."""
    z_int = int(flint_z_lambda(spart).p)
    f_sum = sum(spart.fermionic)
    num = QT_CTX.constant(z_int) * (_QT_Q**f_sum) if f_sum > 0 else QT_CTX.constant(z_int)
    den = _QT_ONE
    for part in spart.bosonic:
        num = num * _one_minus_q_pow(part)
        den = den * _one_minus_t_pow(part)
    return FlintRatQT(num, den)


def flint_jack_norm(spart: Superpartition) -> FlintRatAlpha:
    """Exact closed-form norm <P^{(alpha)}_Lambda, P^{(alpha)}_Lambda>_alpha in FLINT."""
    m = spart.fermionic_degree
    sign = -1 if ((m * (m - 1)) // 2) & 1 else 1
    num = flint.fmpq_poly([_FMPQ_ZERO] * m + [flint.fmpq(sign)])
    den = _ALPHA_ONE
    star = spart.star()
    cstar = spart.circle_star()
    for i, j in spart.bosonic_cells():
        # h^up = l_{cstar}(i, j) + alpha * (a_{star}(i, j) + 1)
        u_const = leg_length(cstar, i, j)
        u_alpha = arm_length(star, i, j) + 1
        # h_down = l_{star}(i, j) + 1 + alpha * a_{cstar}(i, j)
        l_const = leg_length(star, i, j) + 1
        l_alpha = arm_length(cstar, i, j)
        num = num * flint.fmpq_poly([u_const, u_alpha])
        den = den * flint.fmpq_poly([l_const, l_alpha])
    return FlintRatAlpha(num, den)


def flint_macdonald_norm(spart: Superpartition) -> FlintRatQT:
    """Exact closed-form norm <P^{(q,t)}_Lambda, P^{(q,t)}_Lambda>_{q,t} in FLINT."""
    m = spart.fermionic_degree
    sign = -1 if ((m * (m - 1)) // 2) & 1 else 1
    f_sum = sum(spart.fermionic)
    num = QT_CTX.constant(sign) * (_QT_Q**f_sum) if f_sum > 0 else QT_CTX.constant(sign)
    den = _QT_ONE
    star = spart.star()
    cstar = spart.circle_star()
    for i, j in spart.bosonic_cells():
        a_s = arm_length(star, i, j) + 1
        l_cs = leg_length(cstar, i, j)
        a_cs = arm_length(cstar, i, j)
        l_s = leg_length(star, i, j) + 1
        num = num * (_QT_ONE - (_QT_Q**a_s) * (_QT_T**l_cs))
        den = den * (_QT_ONE - (_QT_Q**a_cs) * (_QT_T**l_s))
    return FlintRatQT(num, den)


# ---------------------------------------------------------------------------
# Sector transition matrices with automatic triangular inversion
# ---------------------------------------------------------------------------


def _invert_sector_transition(
    sparts: tuple[Superpartition, ...],
    fwd_fn: Callable[[Superpartition], Mapping[Superpartition, Any]],
    field: str,
) -> tuple[
    dict[Superpartition, dict[Superpartition, Any]],
    dict[Superpartition, dict[Superpartition, Any]],
    str,
]:
    zero, _ = _field_zero_one(field)
    n = len(sparts)
    idx = {s: i for i, s in enumerate(sparts)}
    mat = [[zero] * n for _ in range(n)]
    fwd: dict[Superpartition, dict[Superpartition, Any]] = {}
    for r, s in enumerate(sparts):
        raw = fwd_fn(s)
        row_d: dict[Superpartition, Any] = {}
        for t, c in raw.items():
            val = flint.fmpq(c) if (field == "q" and not isinstance(c, flint.fmpq)) else c
            if not _is_zero_elem(val):
                row_d[t] = val
                mat[r][idx[t]] = val
        fwd[s] = row_d
    inv_mat, kind = invert_matrix(mat, field=field)
    inv: dict[Superpartition, dict[Superpartition, Any]] = {}
    for r, s in enumerate(sparts):
        inv_row = inv_mat[r]
        inv[s] = {sparts[c]: val for c, val in enumerate(inv_row) if not _is_zero_elem(val)}
    return fwd, inv, kind


@lru_cache(maxsize=128)
def flint_p_m_sector(
    n: int, m: int
) -> tuple[dict[Superpartition, dict[Superpartition, flint.fmpq]], dict[Superpartition, dict[Superpartition, flint.fmpq]]]:
    """Compute (p -> m, m -> p) transition dicts over Q (lower-triangular inversion)."""
    fwd, inv, _ = _invert_sector_transition(superpartitions(n, m), _flint_p_to_m_on_basis, field="q")
    return fwd, inv


@lru_cache(maxsize=128)
def flint_e_m_sector(
    n: int, m: int
) -> tuple[dict[Superpartition, dict[Superpartition, flint.fmpq]], dict[Superpartition, dict[Superpartition, flint.fmpq]]]:
    """Compute (e -> m, m -> e) transition dicts over Q (permuted lower-triangular inversion)."""
    fwd, inv, _ = _invert_sector_transition(superpartitions(n, m), _flint_e_to_m_on_basis, field="q")
    return fwd, inv


@lru_cache(maxsize=128)
def flint_h_m_sector(
    n: int, m: int
) -> tuple[dict[Superpartition, dict[Superpartition, flint.fmpq]], dict[Superpartition, dict[Superpartition, flint.fmpq]]]:
    """Compute (h -> m, m -> h) transition dicts over Q."""
    fwd, inv, _ = _invert_sector_transition(superpartitions(n, m), _flint_h_to_m_on_basis, field="q")
    return fwd, inv


@lru_cache(maxsize=4096)
def _flint_g_alpha_to_p_on_basis(spart: Superpartition) -> dict[Superpartition, FlintRatAlpha]:
    if len(spart) == 0:
        return {Superpartition((), ()): _RAT_ALPHA_ONE}
    acc: dict[Superpartition, FlintRatAlpha] = {Superpartition((), ()): _RAT_ALPHA_ONE}
    for k in spart.fermionic:
        g_tilde = {sp_i: flint_z_lambda_alpha(sp_i).inv() for sp_i in superpartitions(k, 1)}
        acc = _mul_multiplicative_field_dicts(acc, g_tilde)
    for k in spart.bosonic:
        g_k = {sp_i: flint_z_lambda_alpha(sp_i).inv() for sp_i in superpartitions(k, 0)}
        acc = _mul_multiplicative_field_dicts(acc, g_k)
    return acc


@lru_cache(maxsize=4096)
def _flint_g_qt_to_p_on_basis(spart: Superpartition) -> dict[Superpartition, FlintRatQT]:
    if len(spart) == 0:
        return {Superpartition((), ()): _RAT_QT_ONE}
    acc: dict[Superpartition, FlintRatQT] = {Superpartition((), ()): _RAT_QT_ONE}
    for k in spart.fermionic:
        g_tilde = {sp_i: flint_z_lambda_qt(sp_i).inv() for sp_i in superpartitions(k, 1)}
        acc = _mul_multiplicative_field_dicts(acc, g_tilde)
    for k in spart.bosonic:
        g_k = {sp_i: flint_z_lambda_qt(sp_i).inv() for sp_i in superpartitions(k, 0)}
        acc = _mul_multiplicative_field_dicts(acc, g_k)
    m = spart.fermionic_degree
    if ((m * (m - 1)) // 2) & 1:
        return {k: -v for k, v in acc.items()}
    return acc


@lru_cache(maxsize=128)
def flint_g_alpha_p_sector(
    n: int, m: int
) -> tuple[
    dict[Superpartition, dict[Superpartition, FlintRatAlpha]],
    dict[Superpartition, dict[Superpartition, FlintRatAlpha]],
]:
    """Compute (g_alpha -> p, p -> g_alpha) over Q(alpha) (upper-triangular inversion)."""
    fwd, inv, _ = _invert_sector_transition(superpartitions(n, m), _flint_g_alpha_to_p_on_basis, field="alpha")
    return fwd, inv


@lru_cache(maxsize=128)
def flint_g_qt_p_sector(
    n: int, m: int
) -> tuple[
    dict[Superpartition, dict[Superpartition, FlintRatQT]],
    dict[Superpartition, dict[Superpartition, FlintRatQT]],
]:
    """Compute (g_qt -> p, p -> g_qt) over Q(q, t) (upper-triangular inversion)."""
    fwd, inv, _ = _invert_sector_transition(superpartitions(n, m), _flint_g_qt_to_p_on_basis, field="qt")
    return fwd, inv


@lru_cache(maxsize=128)
def flint_omega_m_sector(n: int, m: int) -> dict[Superpartition, dict[Superpartition, flint.fmpq]]:
    """Compute hat{omega}(m_Lambda) expanded in the monomial basis over Q."""
    sparts = superpartitions(n, m)
    p_to_m, m_to_p = flint_p_m_sector(n, m)
    out: dict[Superpartition, dict[Superpartition, flint.fmpq]] = {}
    for sp_k in sparts:
        acc: dict[Superpartition, flint.fmpq] = {}
        for pk, pc in m_to_p[sp_k].items():
            sgn = -1 if ((pk.bosonic_degree + len(pk.bosonic)) & 1) else 1
            coeff = -pc if sgn < 0 else pc
            for mk, mc in p_to_m[pk].items():
                val = coeff * mc
                acc[mk] = acc.get(mk, _FMPQ_ZERO) + val
        out[sp_k] = {mk: v for mk, v in acc.items() if v != 0}
    return out


# ---------------------------------------------------------------------------
# Pure-FLINT Gram-Schmidt for Jack P^{(alpha)}_Lambda and Macdonald P^{(q,t)}_Lambda
# ---------------------------------------------------------------------------


def _flint_gram_schmidt_sector(
    n: int,
    m: int,
    zero: Any,
    one: Any,
    z_fn: Callable[[Superpartition], Any],
    norm_fn: Callable[[Superpartition], Any],
) -> dict[Superpartition, dict[Superpartition, Any]]:
    """Pure-FLINT Classical Gram-Schmidt with dominance pruning and exact norms.

    Exploits three exact structural theorems for N=1 Jack/Macdonald superpolynomials:
    1. Dominance pruning: since P_Lambda = m_Lambda + sum_{Omega < Lambda} u_{Lambda,Omega} m_Omega,
       we have <m_Lambda, P_Omega> == 0 whenever Omega is NOT strictly dominated by Lambda.
    2. Pure-fmpq m_to_p weights: in Classical Gram-Schmidt, <m_Lambda, P_Omega> =
       sum_kappa (m_Lambda -> p)_kappa * (P_Omega -> p)_kappa * z_kappa, where
       (m_Lambda -> p)_kappa is a sparse rational number in Q (zero polynomial multiplications!).
    3. Exact closed-form norm <P_Omega, P_Omega> (arXiv:1104.3260 / arXiv:1202.3922).
    """
    sparts_desc = superpartitions(n, m)
    dim = len(sparts_desc)
    if dim == 0:
        return {}

    sparts = list(reversed(sparts_desc))  # smallest -> largest in dominance
    _, m_to_p = flint_p_m_sector(n, m)

    # Precompute dominance relations and which elements have strict dominators
    strict_sub: list[list[int]] = [[] for _ in range(dim)]
    has_dominator = [False] * dim
    for i in range(dim):
        si = sparts[i]
        subs_i = strict_sub[i]
        for j in range(i):
            if si.compare_dominance(sparts[j]) == ">":
                subs_i.append(j)
                has_dominator[j] = True

    # Precompute z_kappa for all kappa in the sector
    z_map = {s: z_fn(s) for s in sparts}

    # Precompute m_to_p[s] as list of (kappa, fmpq) pairs for tight inner loops
    m_to_p_items = [list(m_to_p[s].items()) for s in sparts]

    basis_m: list[dict[Superpartition, Any]] = []
    basis_pz: list[dict[Superpartition, Any]] = []
    basis_norm_inv: list[Any] = []
    result: dict[Superpartition, dict[Superpartition, Any]] = {}

    for i, sp_i in enumerate(sparts):
        cur_m: dict[Superpartition, Any] = {sp_i: one}
        mp_i = m_to_p_items[i]

        for j in strict_sub[i]:
            prev_pz = basis_pz[j]
            ip = zero
            for pk, cq in mp_i:
                val = prev_pz.get(pk)
                if val is not None:
                    term = val.mul_fmpq(cq)
                    ip = term if ip.is_zero() else (ip + term)
            if ip.is_zero():
                continue
            coeff = ip * basis_norm_inv[j]
            for mk, mv in basis_m[j].items():
                sub_val = coeff * mv
                old = cur_m.get(mk)
                if old is None:
                    cur_m[mk] = -sub_val
                else:
                    nv = old - sub_val
                    if nv.is_zero():
                        del cur_m[mk]
                    else:
                        cur_m[mk] = nv

        basis_m.append(cur_m)
        result[sp_i] = cur_m

        if has_dominator[i]:
            # Compute P_i in p-basis via pure-fmpq scalar multiplications, then multiply by z_kappa
            cur_p: dict[Superpartition, Any] = {}
            for mk, mv in cur_m.items():
                for pk, cq in m_to_p[mk].items():
                    term = mv.mul_fmpq(cq)
                    old = cur_p.get(pk)
                    if old is None:
                        cur_p[pk] = term
                    else:
                        nv = old + term
                        if nv.is_zero():
                            del cur_p[pk]
                        else:
                            cur_p[pk] = nv
            cur_pz = {pk: pv * z_map[pk] for pk, pv in cur_p.items()}
            basis_pz.append(cur_pz)
            basis_norm_inv.append(norm_fn(sp_i).inv())
        else:
            basis_pz.append({})
            basis_norm_inv.append(zero)

    return result


@lru_cache(maxsize=64)
def flint_jack_sector_raw(
    n: int, m: int
) -> tuple[
    dict[Superpartition, dict[Superpartition, FlintRatAlpha]],
    dict[Superpartition, dict[Superpartition, FlintRatAlpha]],
]:
    """Compute (P_alpha -> m, m -> P_alpha) in FLINT ``FlintRatAlpha``."""
    fwd = _flint_gram_schmidt_sector(
        n,
        m,
        zero=_RAT_ALPHA_ZERO,
        one=_RAT_ALPHA_ONE,
        z_fn=flint_z_lambda_alpha,
        norm_fn=flint_jack_norm,
    )
    _, inv, _ = _invert_sector_transition(superpartitions(n, m), lambda s: fwd[s], field="alpha")
    return fwd, inv


def flint_jack_sector(
    n: int,
    m: int,
    as_sympy: bool = True,
    alpha_sym: sp.Symbol = ALPHA,
) -> tuple[dict[Superpartition, dict[Superpartition, Any]], dict[Superpartition, dict[Superpartition, Any]]]:
    """Compute Jack superpolynomials P^{(alpha)}_Lambda <-> m_Lambda on sector (n, m).

    Runs Gram-Schmidt and upper-triangular inversion 100% in FLINT; converts to SymPy
    only at the boundary when ``as_sympy=True``.
    """
    fwd, inv = flint_jack_sector_raw(n, m)
    if not as_sympy:
        return fwd, inv
    fwd_sp = {s: {t: flint_alpha_to_sympy(c, alpha_sym=alpha_sym) for t, c in d.items()} for s, d in fwd.items()}
    inv_sp = {s: {t: flint_alpha_to_sympy(c, alpha_sym=alpha_sym) for t, c in d.items()} for s, d in inv.items()}
    return fwd_sp, inv_sp


@lru_cache(maxsize=64)
def flint_macdonald_sector_raw(
    n: int, m: int
) -> tuple[
    dict[Superpartition, dict[Superpartition, FlintRatQT]],
    dict[Superpartition, dict[Superpartition, FlintRatQT]],
]:
    """Compute (P_qt -> m, m -> P_qt) in FLINT ``FlintRatQT``."""
    fwd = _flint_gram_schmidt_sector(
        n,
        m,
        zero=_RAT_QT_ZERO,
        one=_RAT_QT_ONE,
        z_fn=flint_z_lambda_qt,
        norm_fn=flint_macdonald_norm,
    )
    _, inv, _ = _invert_sector_transition(superpartitions(n, m), lambda s: fwd[s], field="qt")
    return fwd, inv


def flint_macdonald_sector(
    n: int,
    m: int,
    as_sympy: bool = True,
    q_sym: sp.Symbol = Q,
    t_sym: sp.Symbol = T,
) -> tuple[dict[Superpartition, dict[Superpartition, Any]], dict[Superpartition, dict[Superpartition, Any]]]:
    """Compute Macdonald superpolynomials P^{(q,t)}_Lambda <-> m_Lambda on sector (n, m).

    Runs Gram-Schmidt and upper-triangular inversion 100% in FLINT; converts to SymPy
    only at the boundary when ``as_sympy=True``.
    """
    fwd, inv = flint_macdonald_sector_raw(n, m)
    if not as_sympy:
        return fwd, inv
    fwd_sp = {
        s: {t: flint_qt_to_sympy(c, q_sym=q_sym, t_sym=t_sym) for t, c in d.items()}
        for s, d in fwd.items()
    }
    inv_sp = {
        s: {t: flint_qt_to_sympy(c, q_sym=q_sym, t_sym=t_sym) for t, c in d.items()}
        for s, d in inv.items()
    }
    return fwd_sp, inv_sp


def flint_macdonald_schur_limits_raw(
    n: int, m: int, target: str = "0"
) -> dict[Superpartition, dict[Superpartition, flint.fmpq]]:
    """Fast FLINT q = t -> 0 or oo limit of P^{(q,t)}_Lambda (for cross-validation)."""
    fwd, _ = flint_macdonald_sector_raw(n, m)
    out: dict[Superpartition, dict[Superpartition, flint.fmpq]] = {}
    for s, md in fwd.items():
        row: dict[Superpartition, flint.fmpq] = {}
        for mk, c in md.items():
            lv = c.limit_q_eq_t(target)
            if lv != 0:
                row[mk] = lv
        out[s] = row
    return out


__all__ = [
    "QT_CTX",
    "FlintRatAlpha",
    "FlintRatQT",
    "detect_triangularity",
    "flint_alpha_to_sympy",
    "flint_e_m_sector",
    "flint_g_alpha_p_sector",
    "flint_g_qt_p_sector",
    "flint_h_m_sector",
    "flint_jack_norm",
    "flint_jack_sector",
    "flint_jack_sector_raw",
    "flint_macdonald_norm",
    "flint_macdonald_schur_limits_raw",
    "flint_macdonald_sector",
    "flint_macdonald_sector_raw",
    "flint_omega_m_sector",
    "flint_p_m_sector",
    "flint_qt_to_sympy",
    "flint_z_lambda",
    "flint_z_lambda_alpha",
    "flint_z_lambda_qt",
    "fmpq_to_sympy",
    "invert_lower_triangular",
    "invert_matrix",
    "invert_upper_triangular",
    "monomial_product_int",
    "solve_lower_triangular",
    "solve_upper_triangular",
    "sympy_to_flint_alpha",
    "sympy_to_flint_qt",
    "sympy_to_fmpq",
]
