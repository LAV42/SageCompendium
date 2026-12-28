"""SageMath 9-10+ ``CombinatorialFreeModule`` algebra for published N=2 symmetric superfunctions.

Wraps the bundled FLINT-accelerated :mod:`sage_compendium.core.n2` engine for:
- L. Alarie-Vézina, L. Lapointe, P. Mathieu, *N >= 2 symmetric superpolynomials*
  (arXiv:1511.05002)
- L. Alarie-Vézina, P. Desrosiers, P. Mathieu, *N=2 symmetric superpolynomials
  and the supersymmetric Calogero-Moser-Sutherland model* (arXiv:1801.02421)

Supports all 6 ``S_3`` ordering modes ``mode`` (default ``(1, 2, 3)``), exact
monomial/power-sum/elementary/homogeneous/Jack realizations, and zero ``SR``
symbolic-ring round-trips.
"""

from __future__ import annotations

from typing import Any, Sequence

from sage.categories.algebras import Algebras
from sage.categories.realizations import Category_realization_of_parent
from sage.categories.sets_cat import Sets
from sage.combinat.free_module import CombinatorialFreeModule
from sage.misc.bindable_class import BindableClass
from sage.misc.cachefunc import cached_method
from sage.structure.parent import Parent
from sage.structure.unique_representation import UniqueRepresentation

from ..backend import sympy_expr_to_sage
from ..core.n2 import (
    N2Superpartition,
    flint_n2_jack_sector,
    n2_e_to_m,
    n2_h_to_m,
    n2_jack_evaluation,
    n2_m_to_p,
    n2_monomial_product,
    n2_p_to_m_on_basis,
    n2_superpartitions,
)

_VALID_MODES: tuple[tuple[int, int, int], ...] = (
    (1, 2, 3),
    (1, 3, 2),
    (2, 1, 3),
    (2, 3, 1),
    (3, 1, 2),
    (3, 2, 1),
)


def _as_n2_spart(key: Any) -> N2Superpartition:
    """Normalize a 4-part sequence or :class:`N2Superpartition` to ``N2Superpartition``."""
    if isinstance(key, N2Superpartition):
        return key
    if isinstance(key, (tuple, list)) and len(key) == 4:
        return N2Superpartition(key[0], key[1], key[2], key[3])
    raise TypeError(
        f"Expected an N2Superpartition or 4-tuple (phitheta, phi, theta, bosonic), got {key!r}"
    )


class N2Superpartitions(UniqueRepresentation, Parent):
    """Index set of all N=2 superpartitions for SageMath ``CombinatorialFreeModule``."""

    def __init__(self) -> None:
        Parent.__init__(self, category=Sets())

    def __contains__(self, x: Any) -> bool:
        return isinstance(x, N2Superpartition)

    def _element_constructor_(self, x: Any) -> N2Superpartition:
        return _as_n2_spart(x)

    def _repr_(self) -> str:
        return "N=2 superpartitions"


class N2Bases(Category_realization_of_parent):
    """Category of basis realizations for :class:`N2SymSuperfunctionsAlgebra`."""

    def super_categories(self):
        A = self.base()
        category = Algebras(A.base_ring())
        return [A.Realizations(), category.Realizations().WithBasis()]

    class ParentMethods:
        """Shared methods on every N=2 basis parent."""

        def __getitem__(self, args: Sequence[Any]):
            return self.monomial(_as_n2_spart(args))

        def one(self):
            return self(N2Superpartition((), (), (), ()))

        def _repr_(self) -> str:
            A = self.realization_of()
            return f"{A} in the {self._realization_name()} basis"

        def linear_from_dict(self, dic: dict[N2Superpartition, Any]):
            BR = self.base_ring()
            return self._from_dict(
                {
                    sp_k: sympy_expr_to_sage(coeff, BR)
                    for sp_k, coeff in dic.items()
                    if coeff != 0
                },
                remove_zeros=True,
            )


class N2Basis(CombinatorialFreeModule, BindableClass):
    """Base realization class for :class:`N2SymSuperfunctionsAlgebra`."""

    def __init__(self, A, **kwargs) -> None:
        CombinatorialFreeModule.__init__(
            self, A.base_ring(), N2Superpartitions(), category=A.Bases(), bracket="", **kwargs
        )

    def one(self):
        return self(N2Superpartition((), (), (), ()))

    def one_basis(self):
        return N2Superpartition((), (), (), ())


class N2Monomial(N2Basis):
    """N=2 monomial symmetric superpolynomial basis ``m_Lambda``."""

    def __init__(self, A) -> None:
        N2Basis.__init__(self, A, prefix="m2")

    @cached_method
    def product_on_basis(self, left: N2Superpartition, right: N2Superpartition):
        raw = n2_monomial_product(left, right)
        if not raw:
            return self.zero()
        return self.linear_from_dict(raw)


class N2Powersum(N2Basis):
    """N=2 power-sum symmetric superpolynomial basis ``p_Lambda``."""

    def __init__(self, A) -> None:
        N2Basis.__init__(self, A, prefix="p2")


class N2Elementary(N2Basis):
    """N=2 elementary symmetric superpolynomial basis ``e_Lambda``."""

    def __init__(self, A) -> None:
        N2Basis.__init__(self, A, prefix="e2")


class N2Homogeneous(N2Basis):
    """N=2 homogeneous symmetric superpolynomial basis ``h_Lambda``."""

    def __init__(self, A) -> None:
        N2Basis.__init__(self, A, prefix="h2")


class N2Jack(N2Basis):
    """N=2 Jack superpolynomial basis ``P^{(alpha)}_{Lambda; mode}`` (arXiv:1801.02421)."""

    def __init__(self, A) -> None:
        N2Basis.__init__(self, A, prefix="P2alpha")

    def calc_norm(self, spart: Any, alpha: Any = None):
        """Return the exact combinatorial N=2 Jack norm ``<P_Lambda, P_Lambda>_alpha``."""
        sp_obj = _as_n2_spart(spart)
        BR = self.base_ring()
        mode = self.realization_of().mode
        raw = sp_obj.jack_norm(mode=mode)
        if alpha is None:
            return sympy_expr_to_sage(raw, BR)
        val = sympy_expr_to_sage(raw, BR)
        alpha_gen = BR.gens_dict().get("alpha")
        return val.subs({alpha_gen: alpha}) if alpha_gen is not None else val

    def evaluation(self, spart: Any, n_vars: int):
        """Return the N=2 Jack evaluation formula in ``n_vars`` variables."""
        sp_obj = _as_n2_spart(spart)
        BR = self.base_ring()
        mode = self.realization_of().mode
        raw = n2_jack_evaluation(sp_obj, int(n_vars), mode=mode)
        return sympy_expr_to_sage(raw, BR)


class N2SymSuperfunctionsAlgebra(UniqueRepresentation, Parent):
    """Algebra of published N=2 symmetric superfunctions over a ``QQ``-algebra.

    Parameters
    ----------
    some_ring:
        Base ring (e.g. ``QQ['alpha'].fraction_field()``).
    mode:
        Ordering permutation in ``S_3`` (default ``(1, 2, 3)`` = ``(phitheta, phi, theta)``).
    """

    Bases = N2Bases
    Basis = N2Basis
    Monomial = N2Monomial
    m = N2Monomial
    Powersum = N2Powersum
    p = N2Powersum
    Elementary = N2Elementary
    e = N2Elementary
    Homogeneous = N2Homogeneous
    h = N2Homogeneous
    Jack = N2Jack

    def __init__(self, some_ring, mode: tuple[int, int, int] = (1, 2, 3)) -> None:
        mode_t = tuple(int(x) for x in mode)
        if mode_t not in _VALID_MODES:
            raise ValueError(f"mode must be a permutation of (1, 2, 3), got {mode!r}")
        self._base = some_ring
        self._mode = mode_t
        self._jack_cache: dict[tuple[int, int, int, int], dict[N2Superpartition, dict[N2Superpartition, Any]]] = {}
        self._jack_inv_cache: dict[tuple[int, int, int, int], dict[N2Superpartition, dict[N2Superpartition, Any]]] = {}

        my_cat = Algebras(some_ring)
        Parent.__init__(self, category=my_cat.WithRealizations())

        self._M = self.Monomial()
        self._P = self.Powersum()
        self._E = self.Elementary()
        self._H = self.Homogeneous()

        category = self.Bases()
        self._p_to_m = self._P.module_morphism(self.morph_p_to_m, codomain=self._M, category=category)
        self._m_to_p = self._M.module_morphism(self.morph_m_to_p, codomain=self._P, category=category)
        self._e_to_m = self._E.module_morphism(self.morph_e_to_m, codomain=self._M, category=category)
        self._h_to_m = self._H.module_morphism(self.morph_h_to_m, codomain=self._M, category=category)

        self._p_to_m.register_as_coercion()
        self._m_to_p.register_as_coercion()
        self._e_to_m.register_as_coercion()
        self._h_to_m.register_as_coercion()

        var_names = some_ring.variable_names() if hasattr(some_ring, "variable_names") else ()
        if "alpha" in var_names:
            self._Jack = self.Jack()
            self._Jack_to_m = self._Jack.module_morphism(
                self.morph_Jack_to_m,
                codomain=self._M,
                category=category,
            )
            self._m_to_Jack = self._M.module_morphism(
                self.morph_m_to_Jack,
                codomain=self._Jack,
                category=category,
            )
            self._Jack_to_m.register_as_coercion()
            self._m_to_Jack.register_as_coercion()

    @property
    def mode(self) -> tuple[int, int, int]:
        return self._mode

    def sector_superpartitions(
        self, n: int, mbar: int, mubar: int, mbarbar: int
    ) -> list[N2Superpartition]:
        """List all N=2 superpartitions in sector ``(n | mbar, mubar, mbarbar)``."""
        return n2_superpartitions(n, mbar, mubar, mbarbar, mode=self._mode)

    @cached_method
    def morph_p_to_m(self, spart: N2Superpartition):
        return self._M.linear_from_dict(n2_p_to_m_on_basis(spart))

    @cached_method
    def morph_m_to_p(self, spart: N2Superpartition):
        return self._P.linear_from_dict(n2_m_to_p({spart: 1}))

    @cached_method
    def morph_e_to_m(self, spart: N2Superpartition):
        return self._M.linear_from_dict(n2_e_to_m(spart))

    @cached_method
    def morph_h_to_m(self, spart: N2Superpartition):
        return self._M.linear_from_dict(n2_h_to_m(spart))

    def _ensure_jack_sector(self, sector: tuple[int, int, int, int]) -> None:
        if sector not in self._jack_cache:
            fwd = flint_n2_jack_sector(*sector, mode=self._mode)
            self._jack_cache[sector] = fwd
            # Invert unitriangular transition matrix in mode dominance order
            import sympy as sp

            ordered = n2_superpartitions(*sector, mode=self._mode)
            inv: dict[N2Superpartition, dict[N2Superpartition, Any]] = {}
            for lam in reversed(ordered):
                row: dict[N2Superpartition, Any] = {lam: sp.Integer(1)}
                for mu, coeff in fwd[lam].items():
                    if mu == lam or coeff == 0:
                        continue
                    for nu, inv_c in inv[mu].items():
                        val = sp.cancel(row.get(nu, sp.Integer(0)) - coeff * inv_c)
                        if val == 0:
                            row.pop(nu, None)
                        else:
                            row[nu] = val
                inv[lam] = row
            self._jack_inv_cache[sector] = inv

    def morph_Jack_to_m(self, spart: N2Superpartition):
        sector = spart.sector
        self._ensure_jack_sector(sector)
        return self._M.linear_from_dict(self._jack_cache[sector][spart])

    def morph_m_to_Jack(self, spart: N2Superpartition):
        sector = spart.sector
        self._ensure_jack_sector(sector)
        return self._Jack.linear_from_dict(self._jack_inv_cache[sector][spart])

    def a_realization(self):
        return self._M

    def _repr_(self) -> str:
        return f"N=2 symmetric superfunctions over {self.base_ring()} (mode={self._mode})"


__all__ = [
    "N2Bases",
    "N2Basis",
    "N2Elementary",
    "N2Homogeneous",
    "N2Jack",
    "N2Monomial",
    "N2Powersum",
    "N2Superpartitions",
    "N2SymSuperfunctionsAlgebra",
]
