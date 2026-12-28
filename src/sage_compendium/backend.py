"""Built-in core adapter connecting SageMath realizations with ``sage_compendium.core``.

Delegates heavy sector computations (monomial products, Jack/Macdonald expansions,
FLINT/C++20 accelerators, portable caches, and pure-Python superspace operators)
directly to the bundled :mod:`sage_compendium.core` engine and coerces exact
rational-function results into Sage's ``QQ['q', 't', 'alpha'].fraction_field()``
without touching ``SR``.

Calling :func:`use_core_backend(False)` (or its backwards-compatible alias
:func:`use_superpoly_backend(False)`) forces pure-SageMath fallback.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Any, Callable, Mapping

from . import core

HAS_CORE: bool = True
HAS_SUPERPOLY: bool = True  # backwards-compatible alias
_USE_CORE: bool = True


def core_available() -> bool:
    """Return ``True`` (the pure-Python/FLINT core is bundled in v3.0+)."""
    return HAS_CORE


def superpoly_available() -> bool:
    """Backwards-compatible alias for :func:`core_available`."""
    return core_available()


def use_core_backend(enabled: bool | None = None) -> bool:
    """Query or toggle automatic delegation to the built-in ``sage_compendium.core`` engine."""
    global _USE_CORE
    if enabled is None:
        return _USE_CORE
    _USE_CORE = bool(enabled)
    return _USE_CORE


def use_superpoly_backend(enabled: bool | None = None) -> bool:
    """Backwards-compatible alias for :func:`use_core_backend`."""
    return use_core_backend(enabled)


def to_core_spart(spart: Any) -> Any:
    """Convert any superpartition representation to ``sage_compendium.core.n1.Superpartition``."""
    from .core.n1 import Superpartition as CoreSuperpartition

    if isinstance(spart, CoreSuperpartition):
        return spart
    if hasattr(spart, "fermionic") and hasattr(spart, "bosonic"):
        return CoreSuperpartition(spart.fermionic, spart.bosonic)
    return CoreSuperpartition(tuple(int(x) for x in spart[0]), tuple(int(x) for x in spart[1]))


to_superpoly_spart = to_core_spart


def from_core_spart(
    core_spart: Any,
    spart_factory: Callable[[list[int], list[int]], Any] | None = None,
) -> Any:
    """Convert a ``sage_compendium.core.n1.Superpartition`` back to a target representation."""
    ferm = list(core_spart.fermionic)
    bos = list(core_spart.bosonic)
    if spart_factory is None:
        return (tuple(ferm), tuple(bos))
    return spart_factory(ferm, bos)


from_superpoly_spart = from_core_spart


def _eval_sympy_poly_in_ring(poly_expr: Any, base_ring: Any, gens_map: Mapping[str, Any]) -> Any:
    """Evaluate a SymPy polynomial expression directly in ``base_ring`` (zero ``SR``!)."""
    import sympy as sp

    expr = sp.expand(poly_expr)
    free = sorted(expr.free_symbols, key=lambda s: s.name)
    if not free:
        rat = sp.Rational(expr)
        return base_ring(int(rat.p)) / base_ring(int(rat.q)) if rat.q != 1 else base_ring(int(rat.p))

    missing = [s.name for s in free if s.name not in gens_map]
    if missing:
        raise ValueError(
            f"Base ring {base_ring} is missing generators required by expression {expr}: {missing}"
        )

    poly = sp.Poly(expr, *free, domain="QQ")
    ring_gens = [gens_map[s.name] for s in free]
    acc = base_ring(0)
    for exps, coeff in poly.terms():
        rat = sp.Rational(coeff)
        term = base_ring(int(rat.p)) / base_ring(int(rat.q)) if rat.q != 1 else base_ring(int(rat.p))
        for gen, power in zip(ring_gens, exps):
            if power:
                term = term * (gen**power)
        acc = acc + term
    return acc


def sympy_expr_to_sage(expr: Any, base_ring: Any) -> Any:
    """Coerce a SymPy/Fraction/int exact rational expression into a Sage base ring.

    Performs direct multivariate polynomial evaluation in ``base_ring``'s
    generators (e.g. ``QQ['q', 't', 'alpha'].fraction_field()``), completely
    avoiding slow ``BR(SR(...))`` symbolic-ring round-trips.
    """
    if isinstance(expr, int):
        return base_ring(expr)
    if isinstance(expr, Fraction):
        return base_ring(expr.numerator) / base_ring(expr.denominator)

    import sympy as sp

    sym = sp.cancel(sp.sympify(expr))
    if sym.is_Integer:
        return base_ring(int(sym))
    if sym.is_Rational:
        return base_ring(int(sym.p)) / base_ring(int(sym.q))

    gens_map = base_ring.gens_dict() if hasattr(base_ring, "gens_dict") else {}
    num, den = sp.fraction(sym)
    num_val = _eval_sympy_poly_in_ring(num, base_ring, gens_map)
    if den == 1:
        return num_val
    den_val = _eval_sympy_poly_in_ring(den, base_ring, gens_map)
    return num_val / den_val


def sage_expr_to_sympy(expr: Any) -> Any:
    """Convert a Sage rational function or Python number into a SymPy ``Expr``."""
    import sympy as sp

    if isinstance(expr, (int, Fraction)):
        return sp.sympify(expr)
    if isinstance(expr, sp.Basic):
        return expr
    locals_map = {
        "q": sp.Symbol("q"),
        "t": sp.Symbol("t"),
        "alpha": sp.Symbol("alpha"),
    }
    return sp.cancel(sp.sympify(str(expr), locals=locals_map))


class CoreBackend:
    """Unified adapter delegating heavy N=1 & N=2 operations to ``sage_compendium.core``."""

    @property
    def is_active(self) -> bool:
        return HAS_CORE and _USE_CORE

    def capabilities(self) -> dict[str, bool]:
        """Report detected core and optional native/FLINT accelerators."""
        return {
            "core": True,
            "superpoly": True,  # backwards-compatible key
            "active": _USE_CORE,
            "native": bool(core.HAS_NATIVE),
            "flint_engine": True,
            "pieri": True,
            "cache": True,
            "n2": True,
        }

    def monomial_product(
        self,
        left: Any,
        right: Any,
        spart_factory: Callable[[list[int], list[int]], Any] | None = None,
    ) -> dict[Any, int]:
        """Compute ``m_left * m_right`` via C++20 native bridge or pure-Python ``core.n1``."""
        sp_l = to_core_spart(left)
        sp_r = to_core_spart(right)
        if core.HAS_NATIVE:
            raw = core._native_bridge.n1_monomial_product(
                sp_l.fermionic,
                sp_l.bosonic,
                sp_r.fermionic,
                sp_r.bosonic,
            )
            return {
                (
                    (tuple(k[0]), tuple(k[1]))
                    if spart_factory is None
                    else spart_factory(list(k[0]), list(k[1]))
                ): int(v)
                for k, v in raw.items()
                if int(v) != 0
            }

        from .core.n1 import monomial_product_on_basis

        raw = monomial_product_on_basis(sp_l, sp_r)
        return {
            from_core_spart(k, spart_factory): int(v)
            for k, v in raw.items()
            if int(v) != 0
        }

    def jack_sector(
        self,
        n: int,
        m: int,
        spart_factory: Callable[[list[int], list[int]], Any] | None = None,
        base_ring: Any = None,
    ) -> dict[Any, dict[Any, Any]]:
        """Compute the N=1 Jack superpolynomial sector ``(n, m)`` via FLINT over ``Q(alpha)``."""
        from .core.n1 import flint_engine

        fwd_raw, _ = flint_engine.flint_jack_sector_raw(int(n), int(m))
        fwd = {
            outer_sp: {
                inner_sp: flint_engine.flint_alpha_to_sympy(val)
                for inner_sp, val in inner_map.items()
            }
            for outer_sp, inner_map in fwd_raw.items()
        }
        return self._convert_sector_dict(fwd, spart_factory=spart_factory, base_ring=base_ring)

    def macdonald_sector(
        self,
        n: int,
        m: int,
        spart_factory: Callable[[list[int], list[int]], Any] | None = None,
        base_ring: Any = None,
    ) -> dict[Any, dict[Any, Any]]:
        """Compute the N=1 Macdonald superpolynomial sector ``(n, m)`` via FLINT over ``Q(q, t)``."""
        from .core.n1 import flint_engine

        fwd_raw, _ = flint_engine.flint_macdonald_sector_raw(int(n), int(m))
        fwd = {
            outer_sp: {
                inner_sp: flint_engine.flint_qt_to_sympy(val)
                for inner_sp, val in inner_map.items()
            }
            for outer_sp, inner_map in fwd_raw.items()
        }
        return self._convert_sector_dict(fwd, spart_factory=spart_factory, base_ring=base_ring)

    def schur_sector_in_m(
        self,
        n: int,
        m: int,
        kind: str = "s",
        spart_factory: Callable[[list[int], list[int]], Any] | None = None,
        base_ring: Any = None,
    ) -> dict[Any, dict[Any, Any]]:
        """Compute a super-Schur sector in the monomial basis via Direct FLINT Pieri."""
        from .core.n1 import flint_engine
        from .core.n1 import pieri as core_pieri

        flint_fn_map = {
            "s": "pieri_s_m_sector_raw",
            "sbar": "pieri_sbar_m_sector_raw",
            "s*": "pieri_sstar_m_sector_raw",
            "sbar*": "pieri_sbarstar_m_sector_raw",
        }
        if kind not in flint_fn_map:
            raise ValueError(f"Unknown Schur kind {kind!r}; expected one of {tuple(flint_fn_map)}")

        fwd_raw, _ = getattr(core_pieri, flint_fn_map[kind])(int(n), int(m))
        fwd = {
            outer_sp: {
                inner_sp: flint_engine.fmpq_to_sympy(val)
                for inner_sp, val in inner_map.items()
            }
            for outer_sp, inner_map in fwd_raw.items()
        }
        return self._convert_sector_dict(fwd, spart_factory=spart_factory, base_ring=base_ring)

    def n2_jack_sector(
        self,
        n: int,
        mbar: int,
        mubar: int,
        mbarbar: int,
        mode: tuple[int, int, int] = (1, 2, 3),
        base_ring: Any = None,
    ) -> dict[Any, dict[Any, Any]]:
        """Compute an N=2 Jack superpolynomial sector via FLINT over ``Q(alpha)``."""
        from .core.n2 import flint_n2_jack_sector

        fwd = flint_n2_jack_sector(int(n), int(mbar), int(mubar), int(mbarbar), mode=mode)
        if base_ring is None:
            return fwd
        return {
            outer_sp: {
                inner_sp: sympy_expr_to_sage(val, base_ring)
                for inner_sp, val in inner_map.items()
            }
            for outer_sp, inner_map in fwd.items()
        }

    @staticmethod
    def _convert_sector_dict(
        raw_sector: Mapping[Any, Mapping[Any, Any]],
        spart_factory: Callable[[list[int], list[int]], Any] | None = None,
        base_ring: Any = None,
    ) -> dict[Any, dict[Any, Any]]:
        out: dict[Any, dict[Any, Any]] = {}
        for outer_sp, inner_map in raw_sector.items():
            o_key = from_core_spart(outer_sp, spart_factory)
            if base_ring is None:
                out[o_key] = {
                    from_core_spart(k, spart_factory): v
                    for k, v in inner_map.items()
                }
            else:
                out[o_key] = {
                    from_core_spart(k, spart_factory): sympy_expr_to_sage(v, base_ring)
                    for k, v in inner_map.items()
                }
        return out

    def expand_monomial_poly(self, spart: Any, n_vars: int) -> Any:
        """Expand ``m_spart`` in explicit variables using ``sage_compendium.core.n1.superspace``."""
        from .core.n1.superspace import monomial_poly

        return monomial_poly(to_core_spart(spart), int(n_vars))

    def d_jack(self, poly: Any, alpha: Any = None) -> Any:
        """Apply the Calogero-Sutherland operator ``D_Jack``."""
        from .core.n1 import ALPHA, d_jack_operator

        a = ALPHA if alpha is None else sage_expr_to_sympy(alpha)
        return d_jack_operator(poly, a)

    def delta_jack(self, poly: Any, alpha: Any = None) -> Any:
        """Apply the fermionic operator ``Delta_Jack``."""
        from .core.n1 import ALPHA, delta_jack_operator

        a = ALPHA if alpha is None else sage_expr_to_sympy(alpha)
        return delta_jack_operator(poly, a)


SuperpolyBackend = CoreBackend
_DEFAULT_BACKEND = CoreBackend()


def get_backend() -> CoreBackend:
    """Return the shared singleton :class:`CoreBackend` adapter."""
    return _DEFAULT_BACKEND
