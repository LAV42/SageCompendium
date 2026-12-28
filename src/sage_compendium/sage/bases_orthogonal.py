"""Orthogonal Jack & Macdonald superpolynomial realizations for SageMath."""

from __future__ import annotations

import operator
from functools import reduce

from sage.combinat.free_module import CombinatorialFreeModule
from sage.rings.rational_field import QQ

from ..backend import get_backend
from .bases_common import Basis, part_scalar_jack
from .superpartition import _Superpartitions


class Jack(Basis):
    """Jack superpolynomial basis ``P^{(alpha)}_Lambda``."""

    def __init__(self, A) -> None:
        Basis.__init__(self, A, prefix="Palpha")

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
        Basis.__init__(self, A, prefix="Pqt")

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
