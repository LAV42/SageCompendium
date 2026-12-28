"""Four super-Schur realizations for SageMath ``SymSuperfunctionsAlgebra``.

Implements ``Schur`` (``s``), ``SchurBar`` (``sbar``), ``SchurStar`` (``sStar``),
and ``SchurBarStar`` (``sbarStar``) powered by bug-fixed direct Pieri rules.
"""

from __future__ import annotations

from sage.combinat.free_module import CombinatorialFreeModule

from .. import pieri
from .bases_common import Basis
from .superpartition import Superpartitions


class Schur(Basis):
    """Type-I super-Schur basis ``s_Lambda`` (Pieri rules RMI / CMI)."""

    def __init__(self, A) -> None:
        Basis.__init__(self, A, prefix="s")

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
        Basis.__init__(self, A, prefix="sbar")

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
        Basis.__init__(self, A, prefix="sStar")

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
        Basis.__init__(self, A, prefix="sbarStar")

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
