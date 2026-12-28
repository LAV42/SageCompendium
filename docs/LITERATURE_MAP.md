# Literature-to-Code Index

Cross-reference mapping foundational papers and equations to concrete modules, classes, and functions in `SageCompendium`.

---

## Core Compendium & Classical $\mathcal{N}=1$ Foundations

| Reference | Topic | Code Location |
| --- | --- | --- |
| **Desrosiers–Lapointe–Mathieu (`math/0412306`)** | Classical bases $m_\Lambda, p_\Lambda, e_\Lambda, h_\Lambda$, superpartitions, involution $\hat{\omega}$, $h \to p$ (Cor. 36) | `sage/superpartition.py`, `sage/bases_classical.py`, `sage/morphisms.py` (`morph_h_to_p`, `morph_e_to_m`) |
| **Desrosiers–Lapointe–Mathieu (`math/0309314`, `1104.3260`)** | Jack superpolynomials $P^{(\alpha)}_\Lambda$, CMS eigenoperators $D, \Delta$, combinatorial hooks & norms, evaluation formula | `sage/bases_orthogonal.py` (`Jack`, `Jack.calc_norm`, `Jack.Element.evaluation`), `sage/superspace.py` (`Djack`, `DeltaJack`) |
| **Blondeau-Fournier–Desrosiers–Lapointe–Mathieu (`1112.5188`, `1202.3922`)** | Macdonald superpolynomials $P^{(q,t)}_\Lambda$, scalar product $\langle\cdot,\cdot\rangle_{q,t}$, norm, specialization, $\hat{\omega}_{q,t}$, $\hat{\rho}_{q,t}$ | `sage/bases_orthogonal.py` (`Macdonald`, `Macdonald.calc_norm`, `Macdonald.Element.specialize`), `sage/bases_classical.py` (`Powersum._rho_qt_spart`) |
| **Jones–Lapointe (`1408.2807`)** | Four super-Schur bases ($s, \bar{s}, s^*, \bar{s}^*$), row/column Pieri rules RMI, CMI, RMII, CMII | `pieri.py` (`is_RMI`, `is_CMI`, `is_RMII`, `is_CMII`, `build_pieri_sector_transitions`), `sage/bases_schur.py` |
| **Alarie-Vézina–Lapointe–Mathieu (`1802.01705`)** | Four super-Bernstein vertex operators generating $s, \bar{s}, s^*, \bar{s}^*$ | `core/n1/bernstein.py` (`B_op`, `C_op`, `Bbar_op`, `Cbar_op`, `schur*_from_bernstein`) |
| **Alarie-Vézina–Blondeau-Fournier–Desrosiers–Lapointe–Mathieu (`1903.07777`)** | Full $\mathcal{N}=1$ Compendium: Appendix B monomial product, eq. (1548) Jack norm, eq. (2554) Macdonald norm, eq. (2604) specialization, eq. (3430)/(3467) RMI/RMII examples | `SageCompendium.ipynb`, `SuperpolyCompendium.ipynb`, `sage/bases_classical.py` (`Monomial.product_on_basis`), `tests/test_sage_compendium.py` |

## $\mathcal{N}=2$ Foundations & 2023–2026 Frontier

| Reference | Topic | Relationship to `SageCompendium` |
| --- | --- | --- |
| **Alarie-Vézina–Desrosiers–Mathieu (`1511.05002`)** | $\mathcal{N}=2$ symmetric superpolynomials, $\mathcal{N}=2$ superpartitions, classical bases, star quatuor | `core/n2/{superpartition,algebra,flint_n2}.py`, `sage/n2_algebra.py`, `notebooks/03_N2_Superpolynomials.ipynb` |
| **Alarie-Vézina–Desrosiers–Mathieu (`1801.02421`)** | $\mathcal{N}=2$ Jack superpolynomials across 6 $S_3$ ordering modes, $\mathcal{N}=2$ sCMS Hamiltonian & conserved charges | `core/n2/flint_n2.py` (`flint_n2_jack_sector`, `n2_Ibarbar_n`, `n2_Ibar_n`, `n2_Iubar_n`, `n2_jack_evaluation`), `tests/n2/test_n2_published.py` (16/16 Maple parity) |
| **Rhoades–Wilson (`2301.09763`)** | Hilbert series of superspace coinvariant rings | Connects to OP-2 in `docs/CONJECTURES.yaml` |
| **Concha–Lapointe (`2307.02385`)** | Bisymmetric Macdonald duality & evaluation symmetry | Connects to OP-5 & OP-6 in `docs/CONJECTURES.yaml` |
| **Awata–Harada–Kanno–Shiraishi (`2407.00901`)** | Quantum deformation of the $\mathcal{N}=2$ superconformal algebra | Connects to N2-OP-1 in `docs/CONJECTURES.yaml` |
| **Kanno–Ohkawa–Shiraishi (`2605.16773`)** | Shifted quantum toroidal $U_{q,t}(\widehat{\widehat{\mathfrak{gl}}}_{1|1})$ & super-Macdonald Pieri rules (cites `SageCompendium`) | Connects to OP-4 in `docs/CONJECTURES.yaml` |
