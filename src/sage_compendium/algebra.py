"""Ring of N=1 symmetric superfunctions for SageMath 9-10+ (arXiv:1903.07777).

Implements :class:`SymSuperfunctionsAlgebra` with all 12 realizations:
- Classical bases: ``Monomial`` (``m``), ``Powersum`` (``p``),
  ``Elementary`` (``e``), ``Homogeneous`` (``h``).
- Four super-Schur bases: ``Schur`` (``s``), ``SchurBar`` (``sbar``),
  ``SchurStar`` (``sStar``), ``SchurBarStar`` (``sbarStar``) with fast
  Pieri-based coercions (fixing the ``sbar`` triangularity bug from commit
  ``9062893`` and ``morph_Schur_to_SchurBarStar``).
- One-parameter bases: ``Galpha`` (``galpha``), ``Jack`` (``Palpha``).
- Two-parameter bases: ``Gqt`` (``gqt``), ``Macdonald`` (``Pqt``).

Key modernizations:
- Zero ``BR(SR(...))`` symbolic-ring round-trips: all Gram-Schmidt,
  automorphism, and Schur limit computations run natively in rational
  function fields (or via the optional ``superpoly`` shared backend).
- Fixes the monomial product bosonic summand-pair multiplicity bug.
- Portable JSON caching via :class:`sage_compendium.cache.SuperCache` with
  graceful fallback to legacy ``.sobj`` files.
"""

from __future__ import annotations

import operator
from collections import Counter
from functools import reduce
from math import factorial as py_factorial
from typing import Any, Callable, Iterable, Sequence

from sage.arith.misc import gcd, lcm
from sage.categories.all import Algebras
from sage.categories.realizations import Category_realization_of_parent
from sage.combinat.free_module import CombinatorialFreeModule
from sage.combinat.partition import Partition
from sage.combinat.sf.sf import SymmetricFunctions
from sage.functions.other import factorial
from sage.matrix.constructor import Matrix
from sage.misc.bindable_class import BindableClass
from sage.misc.cachefunc import cached_method
from sage.misc.misc_c import prod
from sage.rings.infinity import Infinity
from sage.rings.integer import Integer
from sage.rings.rational_field import QQ
from sage.structure.parent import Parent
from sage.structure.unique_representation import UniqueRepresentation

from . import pieri
from .backend import get_backend
from .cache import DEFAULT_CACHE_DIR, SuperCache
from .superpartition import FermionicPartition, Superpartitions, _Superpartitions

_CACHE_DIR = DEFAULT_CACHE_DIR


def unique_permutations(seq: Sequence[Any]):
    """Yield all distinct permutations of ``seq`` (Knuth's Algorithm L)."""
    items = sorted(seq)
    n = len(items)
    if n == 0:
        yield []
        return
    i_indices = range(n - 1, -1, -1)
    k_indices = range(n - 2, -1, -1)

    while True:
        yield list(items)
        for k in k_indices:
            if items[k] < items[k + 1]:
                break
        else:
            return
        k_val = items[k]
        for i in i_indices:
            if k_val < items[i]:
                break
        items[k], items[i] = items[i], items[k]
        items[k + 1 :] = items[-1:k:-1]


def unique_perm_list_elements(lst: Sequence[Any]) -> list[list[Any]]:
    """Return all distinct permutations of ``lst`` (supports unorderable items)."""
    unique_lst: list[Any] = []
    for item in lst:
        if item not in unique_lst:
            unique_lst.append(item)
    my_map = {item: idx for idx, item in enumerate(unique_lst)}
    int_lst = [my_map[item] for item in lst]
    return [[unique_lst[idx] for idx in perm] for perm in unique_permutations(int_lst)]


def _multinomial_count(items: Sequence[Any]) -> int:
    """Return the exact number of distinct permutations of ``items``."""
    counts = Counter(items)
    val = py_factorial(len(items))
    for mult in counts.values():
        val //= py_factorial(mult)
    return val


class SymSuperfunctionsAlgebra(UniqueRepresentation, Parent):
    """Algebra of N=1 symmetric superfunctions over a ``QQ``-algebra ``some_ring``."""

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

        # Direct omega-duality morphisms between Schur pairs (kept available as attributes)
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

    _shorthands = ["m", "h", "p", "e"]

    def _should_use_superpoly(self) -> bool:
        if self._use_superpoly_override is not None:
            return bool(self._use_superpoly_override) and get_backend().is_active
        return get_backend().is_active

    def _load_cache(self, name: str) -> dict:
        BR = self.base_ring()
        return self._cache.load_basis_cache(
            name,
            spart_builder=lambda f, b: _Superpartitions([list(f), list(b)]),
            coeff_parser=lambda s: BR(s),
            allow_legacy_sobj=True,
        )

    def _bosonic_schur_expand(self, basis_name: str, bos_parts: Sequence[int]) -> dict[tuple[int, ...], int]:
        """Expand an ordinary bosonic ``p_mu``, ``h_mu``, or ``e_mu`` in standard Schur ``s``."""
        std_map = {"p": self._stdP, "h": self._stdH, "e": self._stdE}
        part = Partition(list(bos_parts))
        expr = self._stdSchur(std_map[basis_name](part))
        return {tuple(int(x) for x in mu): int(c) for mu, c in expr.monomial_coefficients().items()}

    @cached_method
    def morph_p_to_m(self, spart):
        """Return the monomial expansion of ``p_spart``."""
        if spart == _Superpartitions([[], []]):
            return self._M(1)
        all_sparts = [_Superpartitions([[k], []]) for k in spart[0]] + [
            _Superpartitions([[], [k]]) for k in spart[1]
        ]
        all_monos = [self._M(a_spart) for a_spart in all_sparts]
        return reduce(operator.mul, all_monos, self._M(1))

    @cached_method
    def morph_h_to_m(self, spart):
        """Return the monomial expansion of ``h_spart``."""
        M = self._M
        if spart == _Superpartitions([[], []]):
            return M(1)
        homos_tilde_n = [
            M.linear_combination((M(sp_i), sp_i[0][0] + 1) for sp_i in Superpartitions(k, 1))
            for k in spart[0]
        ]
        homos_n = [
            M.linear_combination((M(sp_i), 1) for sp_i in Superpartitions(k, 0))
            for k in spart[1]
        ]
        return reduce(operator.mul, homos_tilde_n + homos_n, M(1))

    @cached_method
    def morph_e_to_m(self, spart):
        """Return the monomial expansion of ``e_spart``."""
        M = self._M
        if spart == _Superpartitions([[], []]):
            return M(1)
        spart_list = [_Superpartitions([[0], [1] * part]) for part in spart[0]] + [
            _Superpartitions([[], [1] * part]) for part in spart[1]
        ]
        return reduce(operator.mul, [M(a_spart) for a_spart in spart_list], M(1))

    @cached_method
    def morph_h_to_p(self, spart):
        """Convert ``h_Lambda`` to power sums (Corollary 36 of math/0412306)."""
        P = self._P
        if spart == _Superpartitions([[], []]):
            return P(1)
        spart_sets_list = [list(Superpartitions(k, 1)) for k in spart[0]] + [
            list(Superpartitions(k, 0)) for k in spart[1]
        ]
        hns_plambda = [
            P.linear_combination((P(sp_i), QQ(P.z_lambda(sp_i) ** (-1))) for sp_i in sparts)
            for sparts in spart_sets_list
        ]
        return reduce(operator.mul, hns_plambda, P(1))

    def morph_galpha_to_p(self, spart):
        """Convert ``g^{(alpha)}_Lambda`` to power sums."""
        P = self._P
        if spart == _Superpartitions([[], []]):
            return P(1)
        spart_sets_list = [list(Superpartitions(k, 1)) for k in spart[0]] + [
            list(Superpartitions(k, 0)) for k in spart[1]
        ]
        BR = P.base_ring()
        alpha = BR.gens_dict()["alpha"]
        gns_plambda = [
            P.linear_combination(
                (P(sp_i), BR(1 / P.z_lambda_alpha(sp_i, alpha))) for sp_i in sparts
            )
            for sparts in spart_sets_list
        ]
        return reduce(operator.mul, gns_plambda, P(1))

    def morph_gqt_to_p(self, spart):
        """Convert ``g^{(q,t)}_Lambda`` to power sums."""
        P = self._P
        BR = P.base_ring()
        if spart == _Superpartitions([[], []]):
            return P(1)
        spart_sets_list = [list(Superpartitions(k, 1)) for k in spart[0]] + [
            list(Superpartitions(k, 0)) for k in spart[1]
        ]
        gens = BR.gens_dict()
        qt_params = (gens["q"], gens["t"])
        gns_plambda = [
            P.linear_combination(
                (P(sp_i), BR(1 / P.z_lambda_qt(sp_i, parameters=qt_params)))
                for sp_i in sparts
            )
            for sparts in spart_sets_list
        ]
        the_prod = reduce(operator.mul, gns_plambda, P(1))
        ferm_deg = spart.fermionic_degree()
        sign = (-1) ** ((ferm_deg * (ferm_deg - 1)) // 2)
        return sign * the_prod

    def morph_Jack_to_m(self, spart):
        """Return the monomial expansion of the Jack superpolynomial ``P^{(alpha)}_spart``."""
        if spart == _Superpartitions([[], []]):
            return self._M(1)
        sector = spart.sector()
        M = self._M
        BR = M.base_ring()
        if sector in self._Jack_m_cache:
            the_dict = self._Jack_m_cache[sector][spart]
        else:
            sect_dict = self._Jack._gram_sector(*sector)
            self._update_cache(sector, sect_dict, which_cache="Jack_m")
            the_dict = sect_dict[spart]
        return M.linear_combination(
            (M(a_spart), BR(coeff) if coeff in BR else BR(str(coeff)))
            for a_spart, coeff in the_dict.items()
        )

    def morph_Macdo_to_m(self, spart):
        """Return the monomial expansion of the Macdonald superpolynomial ``P^{(q,t)}_spart``."""
        if spart == _Superpartitions([[], []]):
            return self._M(1)
        sector = spart.sector()
        M = self._M
        BR = M.base_ring()
        if sector in self._Macdo_m_cache:
            the_dict = self._Macdo_m_cache[sector][spart]
        else:
            sect_dict = self._Macdo._gram_sector(*sector)
            self._update_cache(sector, sect_dict, which_cache="Macdo_m")
            the_dict = sect_dict[spart]
        return M.linear_combination(
            (M(a_spart), BR(coeff) if coeff in BR else BR(str(coeff)))
            for a_spart, coeff in the_dict.items()
        )

    @staticmethod
    def _schur_qt_limit(coeff, lim):
        """Compute exact limit ``q = t -> 0`` or ``q = t -> Infinity`` in ``QQ(t)`` (zero ``SR``!)."""
        if coeff in QQ:
            return QQ(coeff)
        BR = coeff.parent()
        gens = BR.gens_dict()
        q = gens["q"]
        t = gens["t"]

        Qt = QQ["t"]
        t_uni = Qt.gen()
        sub_map = {q: t_uni, t: t_uni}
        num = coeff.numerator().subs(sub_map)
        den = coeff.denominator().subs(sub_map)
        num_uni = Qt(num)
        den_uni = Qt(den)
        g = gcd(num_uni, den_uni)
        if g != 0:
            num_uni = num_uni // g
            den_uni = den_uni // g
        if lim == 0:
            if den_uni(0) == 0:
                raise ValueError(f"Coefficient {coeff} has a pole at q = t = 0.")
            return QQ(num_uni(0)) / QQ(den_uni(0))
        if lim == Infinity:
            deg_n = num_uni.degree()
            deg_d = den_uni.degree()
            if deg_n < deg_d:
                return QQ(0)
            if deg_n == deg_d:
                return QQ(num_uni.leading_coefficient()) / QQ(den_uni.leading_coefficient())
            raise ValueError(f"Coefficient {coeff} diverges as q = t -> Infinity.")
        raise ValueError(f"Unsupported Schur limit target {lim!r}; expected 0 or Infinity.")

    # ------------------------------------------------------------------
    # Direct Pieri-based Super-Schur Morphisms & Transition Matrices
    # ------------------------------------------------------------------

    @cached_method
    def morph_p_to_Schur(self, spart):
        """Expand ``p_spart`` in ``s`` using type-I row Pieri rules (RMI)."""
        S = self._Schur
        raw = pieri.expand_p_in_s(
            spart,
            sector_generator=lambda n, m: list(Superpartitions(n, m)),
            bosonic_p_to_s=lambda mu: self._bosonic_schur_expand("p", mu),
        )
        return S.linear_from_dict(raw)

    @cached_method
    def morph_h_to_SchurStar(self, spart):
        """Expand ``h_spart`` in ``s^*`` using type-II row Pieri rules (RMII)."""
        SStar = self._SchurStar
        raw = pieri.expand_h_in_sstar(
            spart,
            sector_generator=lambda n, m: list(Superpartitions(n, m)),
            bosonic_h_to_s=lambda mu: self._bosonic_schur_expand("h", mu),
        )
        return SStar.linear_from_dict(raw)

    @cached_method
    def morph_e_to_SchurBar(self, spart):
        """Expand ``e_spart`` in ``sbar`` via RMII + conjugation (exact ``(-1)^m`` sign)."""
        Sbar = self._SchurBar
        raw = pieri.expand_e_in_sbar(
            spart,
            sector_generator=lambda n, m: list(Superpartitions(n, m)),
            bosonic_e_to_s=lambda mu: self._bosonic_schur_expand("e", mu),
        )
        return Sbar.linear_from_dict(raw)

    @cached_method
    def morph_p_to_SchurBarStar(self, spart):
        """Expand ``p_spart`` in ``sbar^*`` via RMI + conjugation (exact ``(-1)^{m+r}`` sign)."""
        SbarStar = self._SchurBarStar
        raw = pieri.expand_p_in_sbarstar(
            spart,
            sector_generator=lambda n, m: list(Superpartitions(n, m)),
            bosonic_p_to_s=lambda mu: self._bosonic_schur_expand("p", mu),
        )
        return SbarStar.linear_from_dict(raw)

    @cached_method
    def TM_p_to_Schur(self, sector):
        sparts = list(Superpartitions(*sector))
        exprs = [self.morph_p_to_Schur(sp_k) for sp_k in sparts]
        return Matrix(QQ, [[expr.coefficient(sp_k) for sp_k in sparts] for expr in exprs])

    @cached_method
    def TM_Schur_to_p(self, sector):
        return self.TM_p_to_Schur(sector).inverse()

    @cached_method
    def TM_h_to_SchurStar(self, sector):
        sparts = list(Superpartitions(*sector))
        exprs = [self.morph_h_to_SchurStar(sp_k) for sp_k in sparts]
        return Matrix(QQ, [[expr.coefficient(sp_k) for sp_k in sparts] for expr in exprs])

    @cached_method
    def TM_SchurStar_to_h(self, sector):
        return self.TM_h_to_SchurStar(sector).inverse()

    @cached_method
    def TM_e_to_SchurBar(self, sector):
        sparts = list(Superpartitions(*sector))
        exprs = [self.morph_e_to_SchurBar(sp_k) for sp_k in sparts]
        return Matrix(QQ, [[expr.coefficient(sp_k) for sp_k in sparts] for expr in exprs])

    @cached_method
    def TM_SchurBar_to_e(self, sector):
        return self.TM_e_to_SchurBar(sector).inverse()

    @cached_method
    def TM_p_to_SchurBarStar(self, sector):
        sparts = list(Superpartitions(*sector))
        exprs = [self.morph_p_to_SchurBarStar(sp_k) for sp_k in sparts]
        return Matrix(QQ, [[expr.coefficient(sp_k) for sp_k in sparts] for expr in exprs])

    @cached_method
    def TM_SchurBarStar_to_p(self, sector):
        return self.TM_p_to_SchurBarStar(sector).inverse()

    def morph_Schur_to_p(self, spart):
        p = self._P
        sector = spart.sector()
        sparts = list(Superpartitions(*sector))
        sp_line = self.TM_Schur_to_p(sector)[sparts.index(spart)]
        return p.linear_combination((p(sparts[i]), sp_line[i]) for i in range(len(sparts)))

    def morph_SchurStar_to_h(self, spart):
        h = self._H
        sector = spart.sector()
        sparts = list(Superpartitions(*sector))
        sp_line = self.TM_SchurStar_to_h(sector)[sparts.index(spart)]
        return h.linear_combination((h(sparts[i]), sp_line[i]) for i in range(len(sparts)))

    def morph_SchurBar_to_e(self, spart):
        e = self._E
        sector = spart.sector()
        sparts = list(Superpartitions(*sector))
        sp_line = self.TM_SchurBar_to_e(sector)[sparts.index(spart)]
        return e.linear_combination((e(sparts[i]), sp_line[i]) for i in range(len(sparts)))

    def morph_SchurBarStar_to_p(self, spart):
        p = self._P
        sector = spart.sector()
        sparts = list(Superpartitions(*sector))
        sp_line = self.TM_SchurBarStar_to_p(sector)[sparts.index(spart)]
        return p.linear_combination((p(sparts[i]), sp_line[i]) for i in range(len(sparts)))

    def morph_Schur_to_m(self, spart):
        """Return the monomial expansion of ``s_spart`` (cached or via fast Pieri coercion)."""
        if spart == _Superpartitions([[], []]):
            return self._M(1)
        sector = spart.sector()
        M = self._M
        BR = M.base_ring()
        if sector in self._Schur_m_cache:
            the_dict = self._Schur_m_cache[sector][spart]
            return M.linear_combination((M(a_sp), BR(c)) for a_sp, c in the_dict.items())
        return M(self.morph_Schur_to_p(spart))

    def morph_SchurBar_to_m(self, spart):
        """Return the monomial expansion of ``sbar_spart`` (cached or via fast Pieri coercion)."""
        if spart == _Superpartitions([[], []]):
            return self._M(1)
        sector = spart.sector()
        M = self._M
        BR = M.base_ring()
        if sector in self._SchurBar_m_cache:
            the_dict = self._SchurBar_m_cache[sector][spart]
            return M.linear_combination((M(a_sp), BR(c)) for a_sp, c in the_dict.items())
        return M(self.morph_SchurBar_to_e(spart))

    def morph_SchurStar_to_SchurBar(self, spart):
        """Return ``s^*_Lambda = (-1)^{m(m-1)/2} omega(sbar_{Lambda'})`` in ``sbar``."""
        ferm_deg = spart.fermionic_degree()
        sign = (-1) ** ((ferm_deg * (ferm_deg - 1)) // 2)
        return sign * self._SchurBar(spart.conjugate()).omega()

    def morph_SchurBar_to_SchurStar(self, spart):
        """Return ``sbar_Lambda = (-1)^{m(m-1)/2} omega(s^*_{Lambda'})`` in ``s^*``."""
        ferm_deg = spart.fermionic_degree()
        sign = (-1) ** ((ferm_deg * (ferm_deg - 1)) // 2)
        return sign * self._SchurStar(spart.conjugate()).omega()

    def morph_SchurBarStar_to_Schur(self, spart):
        """Return ``sbar^*_Lambda = (-1)^{m(m-1)/2} omega(s_{Lambda'})`` in ``s``."""
        ferm_deg = spart.fermionic_degree()
        sign = (-1) ** ((ferm_deg * (ferm_deg - 1)) // 2)
        return sign * self._Schur(spart.conjugate()).omega()

    def morph_Schur_to_SchurBarStar(self, spart):
        """Return ``s_Lambda = (-1)^{m(m-1)/2} omega(sbar^*_{Lambda'})`` in ``sbar^*``."""
        ferm_deg = spart.fermionic_degree()
        sign = (-1) ** ((ferm_deg * (ferm_deg - 1)) // 2)
        return sign * self._SchurBarStar(spart.conjugate()).omega()

    @cached_method
    def TM_SchurBarStar_Schur(self, sector):
        sparts = list(Superpartitions(*sector))
        exprs = [self._Schur(self._SchurBarStar(sp_k)) for sp_k in sparts]
        return Matrix(QQ, [[expr.coefficient(sp_k) for sp_k in sparts] for expr in exprs])

    @cached_method
    def TM_Schur_SchurBarStar(self, sector):
        return self.TM_SchurBarStar_Schur(sector).inverse()

    @cached_method
    def TM_SchurStar_SchurBar(self, sector):
        sparts = list(Superpartitions(*sector))
        exprs = [self._SchurBar(self._SchurStar(sp_k)) for sp_k in sparts]
        return Matrix(QQ, [[expr.coefficient(sp_k) for sp_k in sparts] for expr in exprs])

    @cached_method
    def TM_SchurBar_SchurStar(self, sector):
        return self.TM_SchurStar_SchurBar(sector).inverse()

    def _update_cache(self, sector, cache_extension, which_cache=None) -> None:
        """Update in-memory cache and write portable JSON cache to disk."""
        cache_map = {
            "Jack_m": self._Jack_m_cache,
            "Macdo_m": self._Macdo_m_cache,
            "Schur_m": self._Schur_m_cache,
            "SchurBar_m": self._SchurBar_m_cache,
        }
        if which_cache in cache_map:
            cache_map[which_cache][sector] = cache_extension
            self._cache.update_sector(which_cache, sector, cache_extension)

    def a_realization(self):
        return self._M

    def _repr_(self) -> str:
        return f"Symmetric superfunctions over {self.base_ring()}"

    def _gram_schmidt(
        self,
        n: int,
        m: int,
        source,
        scalar: Callable,
        leading_coeff=None,
        upper_triangular: bool = True,
    ) -> dict:
        """Exact Gram-Schmidt orthogonalization in ``self.base_ring()`` (zero ``SR``!)."""
        BR = self.base_ring()
        one = BR.one()
        p = source.realization_of().Powersum()

        if leading_coeff is None:
            leading_coeff = lambda _x: one

        sp_list = _Superpartitions.sort_by_dominance(list(Superpartitions(n, m)))
        if upper_triangular:
            sp_list.reverse()

        if not sp_list:
            return {}

        precomputed_m = []
        precomputed_p = []
        precomputed_norms = []
        cache: dict = {}

        first = leading_coeff(sp_list[0]) * source(sp_list[0])
        first_p = p(first)
        first_norm = p._apply_multi_module_morphism(
            first_p, first_p, lambda a, _b: scalar(a), orthogonal=True
        )
        cache[sp_list[0]] = {sp_list[0]: leading_coeff(sp_list[0])}
        precomputed_m.append(first)
        precomputed_p.append(first_p)
        precomputed_norms.append(first_norm)

        for i in range(1, len(sp_list)):
            start = leading_coeff(sp_list[i]) * source(sp_list[i])
            start_p = p(start)
            sub_m = source.zero()
            sub_p = p.zero()
            for j in range(i):
                ip = p._apply_multi_module_morphism(
                    start_p, precomputed_p[j], lambda a, _b: scalar(a), orthogonal=True
                )
                if ip != 0:
                    coeff = BR(ip / precomputed_norms[j])
                    sub_m += coeff * precomputed_m[j]
                    sub_p += coeff * precomputed_p[j]
            res = start - sub_m
            res_p = start_p - sub_p
            if hasattr(self, "_normalize_coefficients"):
                res = res.map_coefficients(self._normalize_coefficients)
            res_norm = p._apply_multi_module_morphism(
                res_p, res_p, lambda a, _b: scalar(a), orthogonal=True
            )
            precomputed_m.append(res)
            precomputed_p.append(res_p)
            precomputed_norms.append(res_norm)
            cache[sp_list[i]] = {
                sp_list[j]: res.coefficient(sp_list[j])
                for j in range(i + 1)
                if res.coefficient(sp_list[j]) != 0
            }
        return cache

    class Bases(Category_realization_of_parent):
        """Category of bases of :class:`SymSuperfunctionsAlgebra`."""

        def super_categories(self):
            A = self.base()
            category = Algebras(A.base_ring())
            return [A.Realizations(), category.Realizations().WithBasis()]

        class ParentMethods:
            """Common methods on every basis parent."""

            def __getitem__(self, args):
                return self.monomial(_Superpartitions(list(args)))

            def one(self):
                return self(_Superpartitions([[], []]))

            def is_multiplicative(self) -> bool:
                return isinstance(self, SymSuperfunctionsAlgebra.MultiplicativeBasis)

            def _repr_(self) -> str:
                return f"{self.realization_of()} in the {self._realization_name()} basis"

            def linear_from_dict(self, dic: dict):
                """Construct a basis element from a ``{spart: coeff}`` dictionary."""
                return self.linear_combination((self(sp_k), coeff) for sp_k, coeff in dic.items())

            def _apply_multi_module_morphism(
                self, x, y, f, orthogonal: bool = False, parameters=None
            ):
                if orthogonal:
                    coeffx = x.monomial_coefficients()
                    coeffy = y.monomial_coefficients()
                    shared = set(coeffx.keys()).intersection(coeffy.keys())
                    return sum(
                        coeffx[sp_k] * coeffy[sp_k] * f(sp_k, parameters)
                        for sp_k in shared
                    )
                res = 0
                for mono_x, coeff_x in x.monomial_coefficients().items():
                    for mono_y, coeff_y in y.monomial_coefficients().items():
                        res += coeff_x * coeff_y * f(mono_x, mono_y, parameters)
                return res

            @staticmethod
            def z_lambda(spart, parameters=None):
                """Signed power-sum norm ``z_Lambda = (-1)^{m(m-1)/2} z_{Lambda^s}``."""
                part_dict = Counter(list(spart[1]))
                ferm_degree = spart.fermionic_degree()
                sign = (-1) ** ((ferm_degree * (ferm_degree - 1)) // 2)
                return sign * prod(
                    k**mult * factorial(mult) for k, mult in part_dict.items()
                )

            @classmethod
            def z_lambda_alpha(cls, spart, alpha):
                """Alpha-deformed scalar product norm ``alpha^{ell(Lambda)} z_Lambda``."""
                return alpha ** len(spart) * cls.z_lambda(spart)

            @classmethod
            def z_lambda_qt(cls, spart, parameters=None):
                """``(q, t)``-deformed scalar product norm ``<p_Lambda, p_Lambda>_{q,t}``."""
                q, t = parameters
                term1 = q ** (spart[0].degree())
                term2 = prod((1 - q**a_part) / (1 - t**a_part) for a_part in spart[1])
                return term1 * term2 * cls.z_lambda(spart)

            def from_polynomial(self, expr, superspace):
                """Convert an explicit superspace polynomial into this basis."""
                mono = self.realization_of().Monomial()
                return self(mono._pol_to_mono(expr, superspace))

        class ElementMethods:
            """Common methods on elements of every basis."""

            def collect(self):
                """Normalize rational coefficients cleanly within ``self.base_ring()``."""
                parent = self.parent()
                BR = self.base_ring()
                return parent.linear_combination(
                    (parent(sp_k), BR(coeff))
                    for sp_k, coeff in self.monomial_coefficients().items()
                )

            def subs_coeff(self, sub_dict):
                """Substitute parameter values into coefficients."""
                return self.map_coefficients(lambda x: x.subs(sub_dict))

            def omega(self):
                """Apply the standard involution ``hat{omega}``."""
                P = self.parent().realization_of().Powersum()
                return self.parent(P(self).omega())

            def phi_t(self):
                """Apply the ``phi_t`` automorphism."""
                P = self.parent().realization_of().Powersum()
                return self.parent(P(self).phi_t())

            def expand(self, superspace):
                """Expand this superfunction in explicit superspace variables."""
                mono = self.parent().realization_of().Monomial()
                return mono(self)._mono_expand(superspace)

            def omega_alpha(self, in_alpha=None):
                """Apply the ``alpha``-deformed automorphism ``hat{omega}_alpha`` (zero ``SR``!)."""
                parent = self.parent()
                BR = parent.base_ring()
                P = parent.realization_of().Powersum()
                self_p = P(self)
                alpha = BR.gens_dict()["alpha"] if in_alpha is None else BR(in_alpha)
                one = BR.one()
                out = P._from_dict(
                    {
                        spart: BR(
                            coeff
                            * (alpha ** len(spart))
                            * ((-one) ** (spart.bosonic_degree() - len(spart[1])))
                        )
                        for spart, coeff in self_p
                    }
                )
                return parent(out)

            def omega_qt(self, in_alpha=None):
                """Apply the ``(q, t)``-deformed automorphism ``hat{omega}_{q,t}`` (zero ``SR``!)."""
                parent = self.parent()
                BR = parent.base_ring()
                P = parent.realization_of().Powersum()
                self_p = P(self)
                params = BR.gens_dict()
                q = params["q"]
                t = params["t"]
                one = BR.one()
                out = P._from_dict(
                    {
                        spart: BR(
                            coeff
                            * (q ** spart[0].degree())
                            * ((-one) ** (spart.bosonic_degree() - len(spart[1])))
                            * prod((1 - q**a_part) / (1 - t**a_part) for a_part in spart[1])
                        )
                        for spart, coeff in self_p
                    }
                )
                return parent(out)

            def rho_qt(self):
                """Apply the second ``(q, t)``-automorphism ``hat{rho}_{q,t}``."""
                P = self.parent().realization_of().Powersum()
                return self.parent(P(self).rho_qt())

            @cached_method
            def scalar_product(self, other):
                """Compute standard scalar product ``<self, other>``."""
                P = self.parent().realization_of().Powersum()
                return P(self).scalar_product(other)

            def scalar_alpha(self, other, in_alpha=None):
                """Compute ``alpha``-deformed scalar product ``<self, other>_alpha``."""
                parent = self.parent()
                BR = parent.base_ring()
                P = parent.realization_of().Powersum()
                alpha = BR.gens_dict()["alpha"] if in_alpha is None else in_alpha
                return P._apply_multi_module_morphism(
                    P(self), P(other), P.z_lambda_alpha, orthogonal=True, parameters=alpha
                )

            def scalar_qt(self, other):
                """Compute ``(q, t)``-deformed scalar product ``<self, other>_{q,t}``."""
                parent = self.parent()
                BR = parent.base_ring()
                P = parent.realization_of().Powersum()
                if hasattr(parent, "q") and hasattr(parent, "t"):
                    q, t = parent.q, parent.t
                else:
                    params = BR.gens_dict()
                    q, t = params["q"], params["t"]
                return P._apply_multi_module_morphism(
                    P(self), P(other), P.z_lambda_qt, orthogonal=True, parameters=(q, t)
                )

            def zero(self):
                return 0

            def one(self):
                return self.parent(_Superpartitions([[], []]))

    class Basis(CombinatorialFreeModule, BindableClass):
        """Base class for all realizations of :class:`SymSuperfunctionsAlgebra`."""

        def __init__(self, A, **kwargs) -> None:
            CombinatorialFreeModule.__init__(
                self, A.base_ring(), Superpartitions(), category=A.Bases(), bracket="", **kwargs
            )
            self._is_multiplicative = False

        def one(self):
            return self(_Superpartitions([[], []]))

        def one_basis(self):
            return _Superpartitions([[], []])

    class Monomial(Basis):
        """Monomial symmetric superfunction basis ``m_Lambda``."""

        def __init__(self, A) -> None:
            SymSuperfunctionsAlgebra.Basis.__init__(self, A, prefix="m")

        def one_basis(self):
            return _Superpartitions([[], []])

        def _pol_to_mono(self, expr, superspace):
            spart_coef = superspace.var_to_monomials(expr)
            BR = self.base_ring()
            return self.linear_combination(
                (self(spart), BR(coeff)) for spart, coeff in spart_coef.items()
            )

        @cached_method
        def product_on_basis(self, left, right):
            """Compute ``m_left * m_right`` in the monomial basis.

            Delegates to ``superpoly`` when active; otherwise uses the fixed
            Appendix B monomial product algorithm (with exact summand-pair
            multiplicity tracking).
            """
            A = self.realization_of()
            if A._should_use_superpoly():
                prod_dict = get_backend().monomial_product(
                    left, right, spart_factory=lambda f, b: _Superpartitions([f, b])
                )
                if not prod_dict:
                    return self.zero()
                return self.linear_from_dict(prod_dict)

            if len(left) == 0:
                return self(right)
            if len(right) == 0:
                return self(left)

            alt_a = left.switch_notation("a", len(right))
            alt_b = right.switch_notation("b", len(left))
            permutation_b = unique_perm_list_elements(alt_b)

            sums_a_b = {
                added
                for x in permutation_b
                if x
                and (added := self.add_altnota_sparts(alt_a, x)) != ()
            }
            if not sums_a_b:
                return self.zero()
            return self.linear_combination(
                (self(Superpartitions.switch_back(x)), self.give_prod_coeff(x))
                for x in sums_a_b
            )

        @staticmethod
        def add_altnota_sparts(alt_sparta, alt_spartb):
            """Element-wise addition of two tagged superpartitions.

            Preserves the exact summand signature ``(val_a, kind_a, val_b, kind_b)``
            so distinct bosonic decompositions summing to the same part (such as
            ``3+1`` and ``2+2`` in ``m[[],[3,2]] * m[[],[2,1]]`` at ``m[[],[4,4]]``)
            are never falsely collapsed when computing multiplicities.
            """
            out = []
            for parta, partb in zip(alt_sparta, alt_spartb):
                value = parta[0] + partb[0]
                if parta[1] == "box" and partb[1] == "box":
                    the_type = "box"
                elif parta[1] == "circle" and partb[1] == "circle":
                    return ()
                else:
                    the_type = "circle"
                summand_sig = (parta[0], parta[1], partb[0], partb[1])
                ordering = (parta[2], partb[2])
                out.append((value, the_type, summand_sig, ordering))
            out.sort(reverse=True)
            fermions = [x[0] for x in out if x[1] == "circle"]
            if len(fermions) != len(set(fermions)):
                return ()
            return tuple(x for x in out if x[0:2] != (0, "box"))

        @staticmethod
        def give_prod_coeff(alt_spart) -> int:
            """Return the signed multiplicity for a merged tagged superpartition."""
            # Support both 4-tuples (val, kind, summand_sig, ordering) and legacy 3-tuples
            circ_indices = [
                tag
                for row in alt_spart
                for tag in row[-1]
                if len(tag) == 2
            ]
            nb_a = sum(1 for tag in circ_indices if tag[0] == "a")
            new_indices = [
                tag[1] if tag[0] == "a" else tag[1] + nb_a
                for tag in circ_indices
            ]
            the_sign = -1 if (FermionicPartition.inversion(new_indices) & 1) else 1

            grouped: dict[tuple[int, str], list[Any]] = {}
            for row in alt_spart:
                key = (row[0], row[1])
                # Use full summand_sig (index 2) for 4-tuples, else full row for legacy 3-tuples
                sig = row[2] if len(row) == 4 else row
                grouped.setdefault(key, []).append(sig)

            mult = 1
            for sigs in grouped.values():
                mult *= _multinomial_count(sigs)
            return the_sign * mult

        class Element(CombinatorialFreeModule.Element):
            """Element methods for the monomial basis."""

            def _mono_expand(self, superspace):
                spart_coef = self.monomial_coefficients()
                if not spart_coef:
                    return 0
                max_len = max(len(spart) for spart in spart_coef)
                if max_len > superspace._N:
                    print(
                        "Warning: the number of variables of this superspace is less "
                        "than the length of the longest superpartition; monomials with "
                        "len(lambda) > N will be set to 0."
                    )
                if getattr(superspace, "backend", "singular") == "superpoly":
                    from .backend import sage_expr_to_sympy
                    from superpoly.n1.superspace import SuperspacePoly

                    acc = SuperspacePoly.zero(superspace._N)
                    for spart, coeff in spart_coef.items():
                        acc = acc + superspace.monomial(spart).scale(sage_expr_to_sympy(coeff))
                    return acc

                from sage.interfaces.singular import singular

                return sum(
                    singular(coeff) * superspace.monomial(spart)
                    for spart, coeff in spart_coef.items()
                )

    m = Monomial

    class Schur(Basis):
        """Type-I super-Schur basis ``s_Lambda`` (Pieri rules RMI / CMI)."""

        def __init__(self, A) -> None:
            SymSuperfunctionsAlgebra.Basis.__init__(self, A, prefix="s")

        @staticmethod
        def is_RMI(omega, lam, ferm: bool = True):
            return pieri.is_RMI(omega, lam, ferm=ferm)

        @staticmethod
        def is_CMI(omega, lam, ferm: bool = True):
            return pieri.is_CMI(omega, lam, ferm=ferm)

        def spart_row_mult(self, spart, row: int, ferm: int | bool = 0):
            return pieri.row_mult_RMI(
                spart,
                row,
                ferm=bool(ferm),
                sector_generator=lambda n, m: list(Superpartitions(n, m)),
            )

        def spart_col_mult(self, spart, col: int, ferm: int | bool = 0):
            return pieri.col_mult_CMI(
                spart,
                col,
                ferm=bool(ferm),
                sector_generator=lambda n, m: list(Superpartitions(n, m)),
            )

        class Element(CombinatorialFreeModule.Element):
            """Pieri right-multiplication methods on ``s`` elements."""

            def _ptilde_rmul(self, n: int):
                S = self.parent()
                return sum(
                    (
                        coeff * S.linear_from_dict(S.spart_row_mult(sp_k, n, ferm=1))
                        for sp_k, coeff in self.monomial_coefficients().items()
                    ),
                    S.zero(),
                )

            def _h_rmul(self, n: int):
                S = self.parent()
                return sum(
                    (
                        coeff * S.linear_from_dict(S.spart_row_mult(sp_k, n, ferm=0))
                        for sp_k, coeff in self.monomial_coefficients().items()
                    ),
                    S.zero(),
                )

            def _etilde_rmul(self, n: int):
                S = self.parent()
                return sum(
                    (
                        coeff * S.linear_from_dict(S.spart_col_mult(sp_k, n, ferm=1))
                        for sp_k, coeff in self.monomial_coefficients().items()
                    ),
                    S.zero(),
                )

            def _e_rmul(self, n: int):
                S = self.parent()
                return sum(
                    (
                        coeff * S.linear_from_dict(S.spart_col_mult(sp_k, n, ferm=0))
                        for sp_k, coeff in self.monomial_coefficients().items()
                    ),
                    S.zero(),
                )

    class SchurBar(Basis):
        """Type-II super-Schur basis ``sbar_Lambda``."""

        def __init__(self, A) -> None:
            SymSuperfunctionsAlgebra.Basis.__init__(self, A, prefix="sbar")

        def spart_col_mult(self, spart, row: int, ferm: int | bool = 0):
            gen = lambda n, m: list(Superpartitions(n, m))
            if ferm:
                return pieri.sbar_etilde_rmul(spart, row, sector_generator=gen)
            return pieri.sbar_e_rmul(spart, row, sector_generator=gen)

        class Element(CombinatorialFreeModule.Element):
            """Pieri right-multiplication methods on ``sbar`` elements."""

            def _etilde_rmul(self, n: int):
                sbar = self.parent()
                return sum(
                    (
                        coeff * sbar.linear_from_dict(sbar.spart_col_mult(sp_k, n, ferm=1))
                        for sp_k, coeff in self.monomial_coefficients().items()
                    ),
                    sbar.zero(),
                )

            def _e_rmul(self, n: int):
                sbar = self.parent()
                return sum(
                    (
                        coeff * sbar.linear_from_dict(sbar.spart_col_mult(sp_k, n, ferm=0))
                        for sp_k, coeff in self.monomial_coefficients().items()
                    ),
                    sbar.zero(),
                )

    class SchurStar(Basis):
        """Type-I dual super-Schur basis ``s^*_Lambda`` (Pieri rules RMII / CMII)."""

        def __init__(self, A) -> None:
            SymSuperfunctionsAlgebra.Basis.__init__(self, A, prefix="sStar")

        @staticmethod
        def is_RMII(omega, lam, ferm: bool = True):
            return pieri.is_RMII(omega, lam, ferm=ferm)

        @staticmethod
        def is_CMII(omega, lam, ferm: bool = True):
            return pieri.is_CMII(omega, lam, ferm=ferm)

        def spart_row_mult(self, spart, row: int, ferm: int | bool = 0):
            return pieri.row_mult_RMII(
                spart,
                row,
                ferm=bool(ferm),
                sector_generator=lambda n, m: list(Superpartitions(n, m)),
            )

        def spart_col_mult(self, spart, col: int, ferm: int | bool = 0):
            return pieri.col_mult_CMII(
                spart,
                col,
                ferm=bool(ferm),
                sector_generator=lambda n, m: list(Superpartitions(n, m)),
            )

        class Element(CombinatorialFreeModule.Element):
            """Pieri right-multiplication methods on ``s^*`` elements."""

            def _htilde_rmul(self, n: int):
                SStar = self.parent()
                return sum(
                    (
                        coeff * SStar.linear_from_dict(SStar.spart_row_mult(sp_k, n, ferm=1))
                        for sp_k, coeff in self.monomial_coefficients().items()
                    ),
                    SStar.zero(),
                )

            def _h_rmul(self, n: int):
                SStar = self.parent()
                return sum(
                    (
                        coeff * SStar.linear_from_dict(SStar.spart_row_mult(sp_k, n, ferm=0))
                        for sp_k, coeff in self.monomial_coefficients().items()
                    ),
                    SStar.zero(),
                )

            def _e_rmul(self, n: int):
                SStar = self.parent()
                return sum(
                    (
                        coeff * SStar.linear_from_dict(SStar.spart_col_mult(sp_k, n, ferm=0))
                        for sp_k, coeff in self.monomial_coefficients().items()
                    ),
                    SStar.zero(),
                )

            def _etilde0_e_rmul(self, n: int):
                SStar = self.parent()
                return sum(
                    (
                        coeff * SStar.linear_from_dict(SStar.spart_col_mult(sp_k, n, ferm=1))
                        for sp_k, coeff in self.monomial_coefficients().items()
                    ),
                    SStar.zero(),
                )

    class SchurBarStar(Basis):
        """Type-II dual super-Schur basis ``sbar^*_Lambda``."""

        def __init__(self, A) -> None:
            SymSuperfunctionsAlgebra.Basis.__init__(self, A, prefix="sbarStar")

        def spart_col_mult(self, spart, row: int, ferm: int | bool = 0):
            gen = lambda n, m: list(Superpartitions(n, m))
            if ferm:
                return pieri.sbarstar_ptilde_rmul(spart, row, sector_generator=gen)
            return pieri.sbarstar_e_rmul(spart, row, sector_generator=gen)

        class Element(CombinatorialFreeModule.Element):
            """Pieri right-multiplication methods on ``sbar^*`` elements."""

            def _ptilde_rmul(self, n: int):
                sbarstar = self.parent()
                return sum(
                    (
                        coeff * sbarstar.linear_from_dict(sbarstar.spart_col_mult(sp_k, n, ferm=1))
                        for sp_k, coeff in self.monomial_coefficients().items()
                    ),
                    sbarstar.zero(),
                )

            def _e_rmul(self, n: int):
                sbarstar = self.parent()
                return sum(
                    (
                        coeff * sbarstar.linear_from_dict(sbarstar.spart_col_mult(sp_k, n, ferm=0))
                        for sp_k, coeff in self.monomial_coefficients().items()
                    ),
                    sbarstar.zero(),
                )

    class MultiplicativeBasis(Basis):
        """Generic multiplicative basis with graded-commutative concatenation."""

        def __init__(self, A, **kwargs) -> None:
            SymSuperfunctionsAlgebra.Basis.__init__(self, A, **kwargs)

        def product_on_basis(self, left, right):
            the_sign, the_spart = left + right
            return the_sign * self(the_spart)

    class Powersum(MultiplicativeBasis):
        """Power-sum basis ``p_Lambda = p~_{Lambda^a} p_{Lambda^s}``."""

        def __init__(self, A) -> None:
            SymSuperfunctionsAlgebra.MultiplicativeBasis.__init__(self, A, prefix="p")

        def _rho_qt_spart(self, spart):
            BR = self.base_ring()
            P = self
            gens = BR.gens_dict()
            q = gens["q"]
            bosonic = P(_Superpartitions([[], list(spart[1])])).omega_qt()

            def rho_ptilde(k: int):
                sparts = Superpartitions(k, 1)
                return sum(
                    (
                        ((-1) ** (sp_i.bosonic_degree() - len(sp_i[1])))
                        * (1 / BR(P.z_lambda(sp_i)))
                        * prod(1 - q**part_i for part_i in sp_i[1])
                        * P(sp_i)
                        for sp_i in sparts
                    ),
                    P.zero(),
                )

            fermionic = reduce(operator.mul, [rho_ptilde(k) for k in spart[0]], P.one())
            return fermionic * bosonic

        class Element(CombinatorialFreeModule.Element):
            """Element methods on power-sum superfunctions."""

            def omega(self):
                def _map_term(spart, coeff):
                    return (
                        spart,
                        ((-1) ** (spart.bosonic_degree() + len(spart[1]))) * coeff,
                    )

                return self.map_item(_map_term)

            def scalar_product(self, other):
                P = self.parent()
                return P._apply_multi_module_morphism(
                    self, P(other), P.z_lambda, orthogonal=True
                )

            def phi_t(self):
                t = self.base_ring().gens_dict()["t"]
                P = self.parent()
                return P.linear_combination(
                    (
                        P(spart),
                        coeff * reduce(operator.mul, [(1 - t**r) ** (-1) for r in spart[1]], 1),
                    )
                    for spart, coeff in self.monomial_coefficients().items()
                )

            def rho_qt(self):
                P = self.parent()
                return sum(
                    (
                        coeff * P._rho_qt_spart(spart)
                        for spart, coeff in self.monomial_coefficients().items()
                    ),
                    P.zero(),
                )

    p = Powersum

    class Elementary(MultiplicativeBasis):
        """Elementary basis ``e_Lambda``."""

        def __init__(self, A) -> None:
            SymSuperfunctionsAlgebra.MultiplicativeBasis.__init__(self, A, prefix="e")

    e = Elementary

    class Homogeneous(MultiplicativeBasis):
        """Homogeneous basis ``h_Lambda``."""

        def __init__(self, A) -> None:
            SymSuperfunctionsAlgebra.MultiplicativeBasis.__init__(self, A, prefix="h")

    h = Homogeneous

    class Galpha(MultiplicativeBasis):
        """``alpha``-deformed homogeneous basis ``g^{(alpha)}_Lambda``."""

        def __init__(self, A) -> None:
            SymSuperfunctionsAlgebra.MultiplicativeBasis.__init__(self, A, prefix="galpha")

    galpha = Galpha

    class Gqt(MultiplicativeBasis):
        """``(q, t)``-deformed homogeneous basis ``g^{(q,t)}_Lambda``."""

        def __init__(self, A) -> None:
            SymSuperfunctionsAlgebra.MultiplicativeBasis.__init__(self, A, prefix="gqt")

    gqt = Gqt

    class Jack(Basis):
        """Jack superpolynomial basis ``P^{(alpha)}_Lambda``."""

        def __init__(self, A) -> None:
            SymSuperfunctionsAlgebra.Basis.__init__(self, A, prefix="Palpha")

        @staticmethod
        def calc_norm(spart, param="alpha", signed: bool = False):
            """Return the combinatorial Jack norm (Compendium eq. 1548).

            By default (``signed=False``) returns the positive norm
            ``(-1)^{m(m-1)/2} <P^{(alpha)}_Lambda, P^{(alpha)}_Lambda>_alpha``
            matching ``SageCompendium.ipynb`` Cell 187. Pass ``signed=True``
            for the signed inner product ``<P_Lambda, P_Lambda>_alpha``.
            """
            if param == "alpha":
                alpha = QQ["alpha"].fraction_field().gen()
            else:
                alpha = param
            ferm_degree = spart.fermionic_degree()
            prefactor = alpha**ferm_degree
            if signed:
                prefactor = ((-1) ** ((ferm_degree * (ferm_degree - 1)) // 2)) * prefactor
            hooks = [
                spart.upper_hook_length(i, j, alpha) / spart.lower_hook_length(i, j, alpha)
                for i, j in spart.bosonic_cells()
            ]
            return prefactor * reduce(operator.mul, hooks, 1)

        def _gram_sector(self, n: int, m: int):
            Sym = self.realization_of()
            if Sym._should_use_superpoly():
                return get_backend().jack_sector(
                    n,
                    m,
                    spart_factory=lambda f, b: _Superpartitions([f, b]),
                    base_ring=self.base_ring(),
                )
            mono = Sym.Monomial()
            alpha = self.base_ring().gens_dict()["alpha"]
            return Sym._gram_schmidt(
                n,
                m,
                mono,
                lambda sp_k: part_scalar_jack(sp_k, sp_k, alpha),
                upper_triangular=True,
            )

        class Element(CombinatorialFreeModule.Element):
            """Element methods for Jack superpolynomials."""

            def evaluation(self, NbVars: int):
                BR = self.base_ring()
                alpha = BR.gens_dict()["alpha"]

                def _eval_spart(spart, N: int):
                    vlambda = reduce(
                        operator.mul,
                        [spart.lower_hook_length(i, j, alpha) for i, j in spart.bosonic_cells()],
                        1,
                    )
                    ferm_deg = spart.fermionic_degree()
                    delta_m_coords = set(
                        _Superpartitions([[], list(range(ferm_deg, 0, -1))]).cells()
                    )
                    coords = _Superpartitions([[], list(spart.circle_star())]).cells()
                    delta_lambda = [c for c in coords if c not in delta_m_coords]
                    num = reduce(
                        operator.mul,
                        [N - (i - 1) + alpha * (j - 1) for i, j in delta_lambda],
                        1,
                    )
                    return num / vlambda

                terms = [
                    coef * _eval_spart(spart, NbVars)
                    for spart, coef in self.monomial_coefficients().items()
                ]
                return reduce(operator.add, terms, BR.zero())

    class Macdonald(Basis):
        """Macdonald superpolynomial basis ``P^{(q,t)}_Lambda``."""

        def __init__(self, A) -> None:
            SymSuperfunctionsAlgebra.Basis.__init__(self, A, prefix="Pqt")

        def _gram_sector(self, n: int, m: int):
            Sym = self.realization_of()
            if Sym._should_use_superpoly():
                return get_backend().macdonald_sector(
                    n,
                    m,
                    spart_factory=lambda f, b: _Superpartitions([f, b]),
                    base_ring=self.base_ring(),
                )
            mono = Sym.Monomial()
            params = self.base_ring().gens_dict()
            q, t = params["q"], params["t"]
            return Sym._gram_schmidt(
                n,
                m,
                mono,
                lambda sp_k: mono.z_lambda_qt(sp_k, (q, t)),
                upper_triangular=True,
            )

        @staticmethod
        def calc_norm(spart, param="qt"):
            """Return ``<P^{(q,t)}_Lambda, P^{(q,t)}_Lambda>_{q,t}`` (Compendium eq. 2554)."""
            if isinstance(spart, list):
                spart = _Superpartitions(spart)
            if param == "qt":
                q, t = QQ["q", "t"].fraction_field().gens()
            elif isinstance(param, (tuple, list)) and len(param) == 2:
                q, t = param
            else:
                raise ValueError("Inappropriate coefficient ring parameter for Macdonald norm.")
            ferm_degree = spart.fermionic_degree()
            prefactor = (
                ((-1) ** ((ferm_degree * (ferm_degree - 1)) // 2))
                * (q ** sum(spart[0]))
            )
            star = spart.star()
            cstar = spart.circle_star()
            terms = [
                (1 - (q ** (star.arm_length(i, j) + 1) * t ** cstar.leg_length(i, j)))
                / (1 - (q ** cstar.arm_length(i, j) * t ** (star.leg_length(i, j) + 1)))
                for i, j in spart.bosonic_cells()
            ]
            return prefactor * reduce(operator.mul, terms, 1)

        class Element(CombinatorialFreeModule.Element):
            """Element methods for Macdonald superpolynomials."""

            def wqt_Lambda(self, q, t, spart):
                star = spart.star()
                cstar = spart.circle_star()
                return reduce(
                    operator.mul,
                    [
                        1 - q ** (star.arm_length(i, j) + 1) * t ** cstar.leg_length(i, j)
                        for i, j in spart.bosonic_cells()
                    ],
                    1,
                )

            def hlo_Lambda(self, q, t, spart):
                star = spart.star()
                cstar = spart.circle_star()
                return reduce(
                    operator.mul,
                    [
                        1 - q ** cstar.arm_length(i, j) * t ** (star.leg_length(i, j) + 1)
                        for i, j in spart.bosonic_cells()
                    ],
                    1,
                )

            def specialize(self, N: int, P_norm: bool = True):
                """Evaluate the Macdonald ``(q, t)``-specialization formula (Compendium eq. 2604)."""
                BR = self.base_ring()
                params = BR.gens_dict()
                q, t = params["q"], params["t"]
                hlo = self.hlo_Lambda

                def _eval_spart(spart):
                    ferm_deg = spart.fermionic_degree()
                    stair = _Superpartitions.stair(ferm_deg - 1)
                    stairplus = _Superpartitions.stair(ferm_deg)

                    zetaL = spart.zeta()
                    bSL = spart.circle_star().b() - stairplus.b()
                    exp_denom = (
                        (ferm_deg - 1) * (spart[0].degree() - stair.degree())
                        - (spart[0].b() - stair.b())
                    )
                    term1 = (t**zetaL * t**bSL) / (q**exp_denom * hlo(q, t, spart))

                    stair_cells = set(_Superpartitions([[], list(stairplus)]).cells())
                    slambda_cells = [
                        s for s in spart.circle_star().cells() if s not in stair_cells
                    ]
                    term2 = reduce(
                        operator.mul,
                        [1 - q ** (j - 1) * t ** (N - (i - 1)) for i, j in slambda_cells],
                        1,
                    )
                    return term1 * term2

                terms = [
                    coef * _eval_spart(spart)
                    for spart, coef in self.monomial_coefficients().items()
                ]
                return reduce(operator.add, terms, BR.zero())


def normalize_coefficients(self, c):
    """Clear rational denominators and divide numerator/denominator by their integer gcd."""
    denom = c.denominator()
    numer = c.numerator()
    a = lcm([i.denominator() for i in denom.coefficients()])
    b = lcm([i.denominator() for i in numer.coefficients()])
    mult = Integer(a).lcm(Integer(b))
    denom *= mult
    numer *= mult

    g_d = gcd([i.numerator() for i in denom.coefficients()])
    g_n = gcd([i.numerator() for i in numer.coefficients()])
    div = Integer(g_d).gcd(Integer(g_n))
    return c.parent()(numer // div, denom // div)


def part_scalar_jack(spart1, spart2, alpha):
    """Exact ``alpha``-deformed power-sum scalar product ``<p_{spart1}, p_{spart2}>_alpha``."""
    if spart1 != spart2:
        return 0
    return (alpha ** len(spart1)) * spart1.z_lambda_signed()
