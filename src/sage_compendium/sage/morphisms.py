"""Basis transition morphisms, Pieri transition matrices, Gram-Schmidt, and cache glue."""

from __future__ import annotations

import operator
from functools import reduce
from typing import Callable, Sequence

from sage.arith.misc import gcd
from sage.combinat.partition import Partition
from sage.matrix.constructor import Matrix
from sage.misc.cachefunc import cached_method
from sage.rings.infinity import Infinity
from sage.rings.rational_field import QQ

from .. import pieri
from ..backend import get_backend
from .superpartition import Superpartitions, _Superpartitions


class MorphismsMixin:
    """Mixin supplying all basis change morphisms and exact Gram-Schmidt on ``SymSuperfunctionsAlgebra``."""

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

    def _bosonic_schur_expand(
        self, basis_name: str, bos_parts: Sequence[int]
    ) -> dict[tuple[int, ...], int]:
        """Expand an ordinary bosonic ``p_mu``, ``h_mu``, or ``e_mu`` in standard Schur ``s``."""
        std_map = {"p": self._stdP, "h": self._stdH, "e": self._stdE}
        part = Partition(list(bos_parts))
        expr = self._stdSchur(std_map[basis_name](part))
        return {tuple(int(x) for x in mu): int(c) for mu, c in expr.monomial_coefficients().items()}

    # ------------------------------------------------------------------
    # Classical & Deformed Basis Morphisms
    # ------------------------------------------------------------------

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

    # ------------------------------------------------------------------
    # Cache & Pure-Sage Gram-Schmidt Fallback
    # ------------------------------------------------------------------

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
