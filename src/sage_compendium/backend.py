"""Shared-machinery adapter connecting ``SageCompendium`` with ``superpoly``.

When ``superpoly`` is installed in the active Python / SageMath environment,
``SageCompendium`` can transparently delegate heavy sector computations
(monomial products, Jack/Macdonald expansions, FLINT/C++ accelerators when
available, portable caches, and pure-Python superspace operators) to
``superpoly`` and coerce exact rational-function results directly into Sage's
``QQ['q', 't', 'alpha'].fraction_field()`` without touching ``SR``.

When ``superpoly`` is absent (or explicitly disabled via
:func:`use_superpoly_backend`), all callers fall back cleanly to pure SageMath.
"""

from __future__ import annotations

import importlib
import importlib.util
from fractions import Fraction
from typing import Any, Callable, Mapping

HAS_SUPERPOLY: bool = importlib.util.find_spec("superpoly") is not None
_USE_SUPERPOLY: bool = HAS_SUPERPOLY


def superpoly_available() -> bool:
    """Return ``True`` if the ``superpoly`` package is importable."""
    return HAS_SUPERPOLY


def use_superpoly_backend(enabled: bool | None = None) -> bool:
    """Query or toggle automatic delegation to the ``superpoly`` backend.

    Parameters
    ----------
    enabled:
        If ``None``, returns the current state without changing it.
        If ``True``, enables ``superpoly`` delegation (raises ``ImportError``
        if ``superpoly`` is not installed).
        If ``False``, forces pure-SageMath fallback.
    """
    global _USE_SUPERPOLY
    if enabled is None:
        return _USE_SUPERPOLY
    if enabled and not HAS_SUPERPOLY:
        raise ImportError(
            "Cannot enable superpoly backend because 'superpoly' is not installed."
        )
    _USE_SUPERPOLY = bool(enabled)
    return _USE_SUPERPOLY


def _optional_module(name: str) -> Any | None:
    """Import an optional submodule if present, else return ``None``."""
    try:
        if importlib.util.find_spec(name) is None:
            return None
        return importlib.import_module(name)
    except Exception:
        return None


def to_superpoly_spart(spart: Any) -> Any:
    """Convert any superpartition representation to ``superpoly.n1.Superpartition``."""
    from superpoly.n1 import Superpartition as SpSuperpartition

    if isinstance(spart, SpSuperpartition):
        return spart
    if hasattr(spart, "fermionic") and hasattr(spart, "bosonic"):
        return SpSuperpartition(spart.fermionic, spart.bosonic)
    return SpSuperpartition(tuple(int(x) for x in spart[0]), tuple(int(x) for x in spart[1]))


def from_superpoly_spart(
    sp_spart: Any,
    spart_factory: Callable[[list[int], list[int]], Any] | None = None,
) -> Any:
    """Convert a ``superpoly.n1.Superpartition`` back to a target representation."""
    ferm = list(sp_spart.fermionic)
    bos = list(sp_spart.bosonic)
    if spart_factory is None:
        return (tuple(ferm), tuple(bos))
    return spart_factory(ferm, bos)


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
    # Parse exact string representation with standard Compendium symbols
    locals_map = {
        "q": sp.Symbol("q"),
        "t": sp.Symbol("t"),
        "alpha": sp.Symbol("alpha"),
    }
    return sp.cancel(sp.sympify(str(expr), locals=locals_map))


class SuperpolyBackend:
    """Unified adapter delegating heavy N=1 operations to ``superpoly``."""

    @property
    def is_active(self) -> bool:
        return HAS_SUPERPOLY and _USE_SUPERPOLY

    def capabilities(self) -> dict[str, bool]:
        """Report detected ``superpoly`` core and optional accelerator modules."""
        if not HAS_SUPERPOLY:
            return {
                "superpoly": False,
                "active": False,
                "native": False,
                "flint_engine": False,
                "pieri": False,
                "cache": False,
            }
        native_mod = _optional_module("superpoly._native_bridge")
        return {
            "superpoly": True,
            "active": _USE_SUPERPOLY,
            "native": bool(getattr(native_mod, "HAS_NATIVE", False)) if native_mod is not None else False,
            "flint_engine": _optional_module("superpoly.n1.flint_engine") is not None
            or _optional_module("superpoly.flint_engine") is not None,
            "pieri": _optional_module("superpoly.n1.pieri") is not None
            or _optional_module("superpoly.pieri") is not None,
            "cache": _optional_module("superpoly.cache") is not None
            or _optional_module("superpoly.n1.cache") is not None,
        }

    def monomial_product(
        self,
        left: Any,
        right: Any,
        spart_factory: Callable[[list[int], list[int]], Any] | None = None,
    ) -> dict[Any, int]:
        """Compute ``m_left * m_right`` via C++ native bridge or ``superpoly.n1``."""
        sp_l = to_superpoly_spart(left)
        sp_r = to_superpoly_spart(right)
        native_mod = _optional_module("superpoly._native_bridge")
        if native_mod is not None and getattr(native_mod, "HAS_NATIVE", False):
            raw = native_mod.n1_monomial_product(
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

        from superpoly.n1 import monomial_product_on_basis

        raw = monomial_product_on_basis(sp_l, sp_r)
        return {
            from_superpoly_spart(k, spart_factory): int(v)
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
        """Compute the Jack superpolynomial sector ``(n, m)`` in the monomial basis.

        Uses ``superpoly.n1.flint_engine.flint_jack_sector_raw`` when available
        (FLINT-accelerated exact arithmetic over ``Q(alpha)``), falling back to
        ``superpoly.n1.algebra._jack_m_sector``. Coerces coefficients directly
        into ``base_ring`` if provided.
        """
        flint_mod = _optional_module("superpoly.n1.flint_engine")
        if flint_mod is not None and hasattr(flint_mod, "flint_jack_sector_raw"):
            fwd_raw, _ = flint_mod.flint_jack_sector_raw(int(n), int(m))
            fwd = {
                outer_sp: {
                    inner_sp: flint_mod.flint_alpha_to_sympy(val)
                    for inner_sp, val in inner_map.items()
                }
                for outer_sp, inner_map in fwd_raw.items()
            }
            return self._convert_sector_dict(fwd, spart_factory=spart_factory, base_ring=base_ring)

        from superpoly.n1.algebra import _jack_m_sector

        fwd, _ = _jack_m_sector(int(n), int(m))
        return self._convert_sector_dict(fwd, spart_factory=spart_factory, base_ring=base_ring)

    def macdonald_sector(
        self,
        n: int,
        m: int,
        spart_factory: Callable[[list[int], list[int]], Any] | None = None,
        base_ring: Any = None,
    ) -> dict[Any, dict[Any, Any]]:
        """Compute the Macdonald superpolynomial sector ``(n, m)`` in the monomial basis.

        Uses ``superpoly.n1.flint_engine.flint_macdonald_sector_raw`` when
        available (FLINT-accelerated over ``Q(q, t)``), falling back to
        ``superpoly.n1.algebra._macdonald_m_sector``.
        """
        flint_mod = _optional_module("superpoly.n1.flint_engine")
        if flint_mod is not None and hasattr(flint_mod, "flint_macdonald_sector_raw"):
            fwd_raw, _ = flint_mod.flint_macdonald_sector_raw(int(n), int(m))
            fwd = {
                outer_sp: {
                    inner_sp: flint_mod.flint_qt_to_sympy(val)
                    for inner_sp, val in inner_map.items()
                }
                for outer_sp, inner_map in fwd_raw.items()
            }
            return self._convert_sector_dict(fwd, spart_factory=spart_factory, base_ring=base_ring)

        from superpoly.n1.algebra import _macdonald_m_sector

        fwd, _ = _macdonald_m_sector(int(n), int(m))
        return self._convert_sector_dict(fwd, spart_factory=spart_factory, base_ring=base_ring)

    def schur_sector_in_m(
        self,
        n: int,
        m: int,
        kind: str = "s",
        spart_factory: Callable[[list[int], list[int]], Any] | None = None,
        base_ring: Any = None,
    ) -> dict[Any, dict[Any, Any]]:
        """Compute a super-Schur sector in the monomial basis via FLINT Pieri or local Pieri."""
        pieri_mod = _optional_module("superpoly.n1.pieri")
        flint_mod = _optional_module("superpoly.n1.flint_engine")
        flint_fn_map = {
            "s": "pieri_s_m_sector_raw",
            "sbar": "pieri_sbar_m_sector_raw",
            "s*": "pieri_sstar_m_sector_raw",
            "sbar*": "pieri_sbarstar_m_sector_raw",
        }
        if kind not in flint_fn_map:
            raise ValueError(f"Unknown Schur kind {kind!r}; expected one of {tuple(flint_fn_map)}")

        if (
            pieri_mod is not None
            and flint_mod is not None
            and hasattr(pieri_mod, flint_fn_map[kind])
        ):
            fwd_raw, _ = getattr(pieri_mod, flint_fn_map[kind])(int(n), int(m))
            fwd = {
                outer_sp: {
                    inner_sp: flint_mod.fmpq_to_sympy(val)
                    for inner_sp, val in inner_map.items()
                }
                for outer_sp, inner_map in fwd_raw.items()
            }
            return self._convert_sector_dict(fwd, spart_factory=spart_factory, base_ring=base_ring)

        from superpoly.n1 import superpartitions as sp_superpartitions
        from superpoly.n1.algebra import _basis_to_m_dict

        from .pieri import build_pieri_sector_transitions

        kind_map = {
            "s": ("p_to_s", "p"),
            "sbar": ("e_to_sbar", "e"),
            "s*": ("h_to_sstar", "h"),
            "sbar*": ("p_to_sbarstar", "p"),
        }
        pieri_kind, classical = kind_map[kind]
        sparts = sp_superpartitions(int(n), int(m))
        _, schur_to_classical = build_pieri_sector_transitions(sparts, pieri_kind)
        import sympy as sp

        fwd_m: dict[Any, dict[Any, Any]] = {}
        for sp_k in sparts:
            c_terms = {k: sp.Rational(v.numerator, v.denominator) for k, v in schur_to_classical[sp_k].items()}
            fwd_m[sp_k] = _basis_to_m_dict(classical, c_terms)
        return self._convert_sector_dict(fwd_m, spart_factory=spart_factory, base_ring=base_ring)

    @staticmethod
    def _convert_sector_dict(
        raw_sector: Mapping[Any, Mapping[Any, Any]],
        spart_factory: Callable[[list[int], list[int]], Any] | None = None,
        base_ring: Any = None,
    ) -> dict[Any, dict[Any, Any]]:
        out: dict[Any, dict[Any, Any]] = {}
        for outer_sp, inner_map in raw_sector.items():
            o_key = from_superpoly_spart(outer_sp, spart_factory)
            if base_ring is None:
                out[o_key] = {
                    from_superpoly_spart(k, spart_factory): v
                    for k, v in inner_map.items()
                }
            else:
                out[o_key] = {
                    from_superpoly_spart(k, spart_factory): sympy_expr_to_sage(v, base_ring)
                    for k, v in inner_map.items()
                }
        return out

    def expand_monomial_poly(self, spart: Any, n_vars: int) -> Any:
        """Expand ``m_spart`` in explicit variables using ``superpoly.n1.superspace``."""
        from superpoly.n1.superspace import monomial_poly

        return monomial_poly(to_superpoly_spart(spart), int(n_vars))

    def d_jack(self, poly: Any, alpha: Any = None) -> Any:
        """Apply the Calogero-Sutherland operator ``D_Jack`` via ``superpoly.n1.superspace``."""
        from superpoly.n1 import ALPHA, d_jack_operator

        a = ALPHA if alpha is None else sage_expr_to_sympy(alpha)
        return d_jack_operator(poly, a)

    def delta_jack(self, poly: Any, alpha: Any = None) -> Any:
        """Apply the fermionic operator ``Delta_Jack`` via ``superpoly.n1.superspace``."""
        from superpoly.n1 import ALPHA, delta_jack_operator

        a = ALPHA if alpha is None else sage_expr_to_sympy(alpha)
        return delta_jack_operator(poly, a)


_DEFAULT_BACKEND = SuperpolyBackend()


def get_backend() -> SuperpolyBackend:
    """Return the shared singleton :class:`SuperpolyBackend` adapter."""
    return _DEFAULT_BACKEND
