"""Published N=2 symmetric superpolynomials (arXiv:1511.05002 & arXiv:1801.02421).

Includes N=2 superpartitions across all 6 S_3 ordering modes, classical bases,
FLINT-accelerated N=2 Jack superpolynomials, N=2 sCMS Hamiltonian and conserved
charges (Ibarbar, Ibar, Iubar), down-hook integral forms, evaluation formulas,
and the Maple reference table loader.
"""

from __future__ import annotations

from .algebra import (
    N2SuperspacePoly,
    load_maple_jacks,
    n2_jack_sector,
    n2_m_to_p,
    n2_monomial_poly,
    n2_monomial_product,
    n2_p_to_m_on_basis,
    n2_scalar_product_m,
    n2_scms_hamiltonian,
)
from .flint_n2 import (
    flint_n2_jack_sector,
    load_maple_jacks_flint,
    n2_down_hook,
    n2_dunkl_operator,
    n2_e_to_m,
    n2_h_to_m,
    n2_Ibar_n,
    n2_Ibarbar_n,
    n2_Iubar_n,
    n2_jack_evaluation,
    n2_omega_alpha,
)
from .superpartition import (
    ALPHA,
    N2Superpartition,
    n2_superpartitions,
    sort_n2_by_dominance,
)

__all__ = [
    "ALPHA",
    "N2Superpartition",
    "N2SuperspacePoly",
    "flint_n2_jack_sector",
    "load_maple_jacks",
    "load_maple_jacks_flint",
    "n2_Ibar_n",
    "n2_Ibarbar_n",
    "n2_Iubar_n",
    "n2_down_hook",
    "n2_dunkl_operator",
    "n2_e_to_m",
    "n2_h_to_m",
    "n2_jack_evaluation",
    "n2_jack_sector",
    "n2_m_to_p",
    "n2_monomial_poly",
    "n2_monomial_product",
    "n2_omega_alpha",
    "n2_p_to_m_on_basis",
    "n2_scalar_product_m",
    "n2_scms_hamiltonian",
    "n2_superpartitions",
    "sort_n2_by_dominance",
]
