# `SageCompendium` v3.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25731991.svg)](https://doi.org/10.5281/zenodo.25731991)

Unified pure-Python + FLINT + optional C++20 and SageMath 9–10+ reference library for **$\mathcal{N}=1$ and $\mathcal{N}=2$ symmetric superpolynomials**.

- **$\mathcal{N}=1$ Compendium**: L. Alarie-Vézina, O. Blondeau-Fournier, P. Desrosiers, L. Lapointe, P. Mathieu, *Symmetric functions in superspace: a compendium of results and open problems* ([arXiv:1903.07777](https://arxiv.org/abs/1903.07777)).
- **$\mathcal{N}=2$ Foundations & sCMS**: L. Alarie-Vézina, L. Lapointe, P. Mathieu ([arXiv:1511.05002](https://arxiv.org/abs/1511.05002)) and L. Alarie-Vézina, P. Desrosiers, P. Mathieu ([arXiv:1801.02421](https://arxiv.org/abs/1801.02421)).

## Installation (Zero SageMath Required)

```bash
pip install sage-compendium          # Pure Python + SymPy + FLINT (N=1 & N=2)
python cpp/build_native.py           # Optional C++20 kernel (57x-314x combinatorics speedup)
```

## Quick Example: $\mathcal{N}=1$ and $\mathcal{N}=2$ in Plain Python

```python
from sage_compendium.n1 import P_alpha, P_qt, s, m, p
from sage_compendium.n2 import N2Superpartition, flint_n2_jack_sector, n2_scms_hamiltonian

# N=1 Jack, Macdonald, and Direct-Pieri super-Schur
print(m(P_alpha[[2], [1]]))
print(p(s[[2, 0], [1]]))
print(m(P_qt[[1], [1]]))

# N=2 Jack superpolynomials across any of the 6 S_3 ordering modes
jacks = flint_n2_jack_sector(2, 1, 0, 1, mode=(1, 2, 3))
for lam, expansion in jacks.items():
    print(lam, "->", expansion)
```

## Navigation

- [Architecture & Bug-Fix Audit](ARCHITECTURE.md)
- [Notation & Sign Rosetta Stone](NOTATION_ROSETTA.md)
- [Literature-to-Code Map](LITERATURE_MAP.md)
