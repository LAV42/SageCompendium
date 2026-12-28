"""Ring of N=1 symmetric superfunctions for SageMath 9-10+ (arXiv:1903.07777).

Composes :class:`SymSuperfunctionsAlgebra` cleanly from modular realizations in:
- :mod:`sage_compendium.sage.bases_common`
- :mod:`sage_compendium.sage.bases_classical`
- :mod:`sage_compendium.sage.bases_schur`
- :mod:`sage_compendium.sage.bases_orthogonal`
- :mod:`sage_compendium.sage.morphisms`
"""

from __future__ import annotations

from sage.categories.algebras import Algebras
from sage.combinat.sf.sf import SymmetricFunctions
from sage.rings.rational_field import QQ
from sage.structure.parent import Parent
from sage.structure.unique_representation import UniqueRepresentation

from ..cache import DEFAULT_CACHE_DIR, SuperCache
from .bases_classical import Elementary, Galpha, Gqt, Homogeneous, Monomial, Powersum
from .bases_common import (
    Bases,
    Basis,
    MultiplicativeBasis,
    _multinomial_count,
    normalize_coefficients,
    part_scalar_jack,
    unique_perm_list_elements,
    unique_permutations,
)
from .bases_orthogonal import Jack, Macdonald
from .bases_schur import Schur, SchurBar, SchurBarStar, SchurStar
from .morphisms import MorphismsMixin

_CACHE_DIR = DEFAULT_CACHE_DIR


class SymSuperfunctionsAlgebra(MorphismsMixin, UniqueRepresentation, Parent):
    """Algebra of N=1 symmetric superfunctions over a ``QQ``-algebra ``some_ring``."""

    # Realization category & bound basis classes (accessible as Sym.Monomial(), etc.)
    Bases = Bases
    Basis = Basis
    MultiplicativeBasis = MultiplicativeBasis

    Monomial = Monomial
    m = Monomial
    Powersum = Powersum
    p = Powersum
    Elementary = Elementary
    e = Elementary
    Homogeneous = Homogeneous
    h = Homogeneous
    Galpha = Galpha
    galpha = Galpha
    Gqt = Gqt
    gqt = Gqt

    Schur = Schur
    SchurBar = SchurBar
    SchurStar = SchurStar
    SchurBarStar = SchurBarStar

    Jack = Jack
    Macdonald = Macdonald

    _shorthands = ["m", "h", "p", "e"]

    def __init__(self, some_ring, cache_dir=None, use_superpoly: bool | None = None) -> None:
        self._base = some_ring
        self._cache = SuperCache(cache_dir=cache_dir)
        self._use_superpoly_override = use_superpoly
        my_cat = Algebras(some_ring)
        Parent.__init__(self, category=my_cat.WithRealizations())

        self._Jack_m_cache: dict = {}
        self._Macdo_m_cache: dict = {}
        self._Schur_m_cache: dict = {}
        self._SchurBar_m_cache: dict = {}

        # Realizations
        self._M = self.Monomial()
        self._P = self.Powersum()
        self._H = self.Homogeneous()
        self._E = self.Elementary()
        self._Schur = self.Schur()
        self._SchurBar = self.SchurBar()
        self._SchurStar = self.SchurStar()
        self._SchurBarStar = self.SchurBarStar()

        # Standard bosonic SymmetricFunctions(QQ) for fast m=0 Pieri seeds
        self._SFQQ = SymmetricFunctions(QQ)
        self._stdSchur = self._SFQQ.schur()
        self._stdP = self._SFQQ.powersum()
        self._stdH = self._SFQQ.homogeneous()
        self._stdE = self._SFQQ.elementary()

        category = self.Bases()

        # Classical basis coercions
        self._p_to_m = self._P.module_morphism(
            self.morph_p_to_m,
            triangular="lower",
            codomain=self._M,
            category=category,
        )
        self._m_to_p = ~(self._p_to_m)

        self._h_to_m = self._H.module_morphism(
            self.morph_h_to_m, codomain=self._M, category=category
        )
        self._h_to_p = self._H.module_morphism(
            self.morph_h_to_p,
            triangular="upper",
            invertible=True,
            codomain=self._P,
            category=category,
        )
        self._p_to_h = ~(self._h_to_p)

        self._e_to_m = self._E.module_morphism(
            self.morph_e_to_m,
            codomain=self._M,
            category=category,
            triangular="upper",
            invertible=True,
            inverse_on_support=lambda spart: spart.conjugate(),
        )
        self._m_to_e = ~(self._e_to_m)

        self._p_to_m.register_as_coercion()
        self._m_to_p.register_as_coercion()
        self._h_to_m.register_as_coercion()
        self._h_to_p.register_as_coercion()
        self._p_to_h.register_as_coercion()
        self._e_to_m.register_as_coercion()
        self._m_to_e.register_as_coercion()

        # Fast Pieri-based super-Schur coercions (no Macdonald limits, no triangularity bug!)
        self._p_to_Schur = self._P.module_morphism(
            self.morph_p_to_Schur, codomain=self._Schur, category=category
        )
        self._Schur_to_p = self._Schur.module_morphism(
            self.morph_Schur_to_p, codomain=self._P, category=category
        )
        self._h_to_SchurStar = self._H.module_morphism(
            self.morph_h_to_SchurStar, codomain=self._SchurStar, category=category
        )
        self._SchurStar_to_h = self._SchurStar.module_morphism(
            self.morph_SchurStar_to_h, codomain=self._H, category=category
        )
        self._e_to_SchurBar = self._E.module_morphism(
            self.morph_e_to_SchurBar, codomain=self._SchurBar, category=category
        )
        self._SchurBar_to_e = self._SchurBar.module_morphism(
            self.morph_SchurBar_to_e, codomain=self._E, category=category
        )
        self._p_to_SchurBarStar = self._P.module_morphism(
            self.morph_p_to_SchurBarStar, codomain=self._SchurBarStar, category=category
        )
        self._SchurBarStar_to_p = self._SchurBarStar.module_morphism(
            self.morph_SchurBarStar_to_p, codomain=self._P, category=category
        )

        # Direct omega-duality morphisms between Schur pairs
        self._SchurStar_to_SchurBar = self._SchurStar.module_morphism(
            self.morph_SchurStar_to_SchurBar, codomain=self._SchurBar, category=category
        )
        self._SchurBar_to_SchurStar = self._SchurBar.module_morphism(
            self.morph_SchurBar_to_SchurStar, codomain=self._SchurStar, category=category
        )
        self._SchurBarStar_to_Schur = self._SchurBarStar.module_morphism(
            self.morph_SchurBarStar_to_Schur, codomain=self._Schur, category=category
        )
        self._Schur_to_SchurBarStar = self._Schur.module_morphism(
            self.morph_Schur_to_SchurBarStar, codomain=self._SchurBarStar, category=category
        )

        self._p_to_Schur.register_as_coercion()
        self._Schur_to_p.register_as_coercion()
        self._h_to_SchurStar.register_as_coercion()
        self._SchurStar_to_h.register_as_coercion()
        self._e_to_SchurBar.register_as_coercion()
        self._SchurBar_to_e.register_as_coercion()
        self._p_to_SchurBarStar.register_as_coercion()
        self._SchurBarStar_to_p.register_as_coercion()

        self._Schur_m_cache = self._load_cache("Schur_m")
        self._SchurBar_m_cache = self._load_cache("SchurBar_m")

        # One-parameter bases (alpha)
        var_names = some_ring.variable_names()
        if "alpha" in var_names:
            self._Galpha = self.Galpha()
            self._galpha_to_p = self._Galpha.module_morphism(
                self.morph_galpha_to_p,
                triangular="upper",
                invertible=True,
                codomain=self._P,
                category=category,
            )
            self._p_to_galpha = ~(self._galpha_to_p)
            self._galpha_to_p.register_as_coercion()
            self._p_to_galpha.register_as_coercion()

            self._Jack_m_cache = self._load_cache("Jack_m")
            self._Jack = self.Jack()
            self._Jack_to_m = self._Jack.module_morphism(
                self.morph_Jack_to_m,
                triangular="upper",
                invertible=True,
                codomain=self._M,
                category=category,
            )
            self._m_to_Jack = ~(self._Jack_to_m)
            self._Jack_to_m.register_as_coercion()
            self._m_to_Jack.register_as_coercion()

        # Two-parameter bases (q, t)
        self._Macdo_m_cache = self._load_cache("Macdo_m")
        if "q" in var_names and "t" in var_names:
            self._Macdo = self.Macdonald()
            self._Macdo_to_m = self._Macdo.module_morphism(
                self.morph_Macdo_to_m,
                triangular="upper",
                invertible=True,
                codomain=self._M,
                category=category,
            )
            self._m_to_Macdo = ~(self._Macdo_to_m)
            self._Macdo_to_m.register_as_coercion()
            self._m_to_Macdo.register_as_coercion()

            self._Gqt = self.Gqt()
            self._gqt_to_p = self._Gqt.module_morphism(
                self.morph_gqt_to_p,
                triangular="upper",
                invertible=True,
                codomain=self._P,
                category=category,
            )
            self._p_to_gqt = ~(self._gqt_to_p)
            self._gqt_to_p.register_as_coercion()
            self._p_to_gqt.register_as_coercion()

    def a_realization(self):
        return self._M

    def _repr_(self) -> str:
        return f"Symmetric superfunctions over {self.base_ring()}"


__all__ = [
    "SymSuperfunctionsAlgebra",
    "Bases",
    "Basis",
    "MultiplicativeBasis",
    "Monomial",
    "Powersum",
    "Elementary",
    "Homogeneous",
    "Galpha",
    "Gqt",
    "Schur",
    "SchurBar",
    "SchurStar",
    "SchurBarStar",
    "Jack",
    "Macdonald",
    "MorphismsMixin",
    "_CACHE_DIR",
    "_multinomial_count",
    "normalize_coefficients",
    "part_scalar_jack",
    "unique_permutations",
    "unique_perm_list_elements",
]
