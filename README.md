# Unified $\mathcal{N}=1$ & $\mathcal{N}=2$ Symmetric Superpolynomials (`SageCompendium` v3.0)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25731991.svg)](https://doi.org/10.5281/zenodo.25731991)
[![CI](https://github.com/LAV42/SageCompendium/actions/workflows/ci.yml/badge.svg)](https://github.com/LAV42/SageCompendium/actions/workflows/ci.yml)
[![SageMath 10](https://github.com/LAV42/SageCompendium/actions/workflows/sage-ci.yml/badge.svg)](https://github.com/LAV42/SageCompendium/actions/workflows/sage-ci.yml)
[![Docs](https://img.shields.io/badge/docs-KaTeX%20GitHub%20Pages-teal)](https://lav42.github.io/SageCompendium/)

Unified pure-Python + FLINT + optional C++20 computational library, modular SageMath 9–10+ package, and executable research compendium for:

- **L. Alarie-Vézina, O. Blondeau-Fournier, P. Desrosiers, L. Lapointe, and P. Mathieu**,
  *Symmetric functions in superspace: a compendium of results and open problems (including a SageMath worksheet)*,
  [arXiv:1903.07777](https://arxiv.org/abs/1903.07777) (2019).
- **L. Alarie-Vézina, L. Lapointe, and P. Mathieu**,
  *$\mathcal{N} \ge 2$ symmetric superpolynomials*,
  [arXiv:1511.05002](https://arxiv.org/abs/1511.05002) (2015).
- **L. Alarie-Vézina, P. Desrosiers, and P. Mathieu**,
  *$\mathcal{N}=2$ symmetric superpolynomials and the supersymmetric Calogero–Moser–Sutherland model*,
  [arXiv:1801.02421](https://arxiv.org/abs/1801.02421) (2018).

---

## Highlights of v3.0

1. **Zero-Sage Pure-Python + FLINT + Optional C++20 Core (`sage_compendium.n1`, `sage_compendium.n2`)**:
   - **$\mathcal{N}=1$ (`sage_compendium.n1`)**: `Superpartition`, classical bases (`m`, `p`, `e`, `h`, `g_alpha`, `g_qt`), FLINT-accelerated Jack (`P_alpha`) and Macdonald (`P_qt`) superpolynomials, all 4 super-Schur bases (`s`, `sbar`, `s_star`, `sbar_star`) via Direct Pieri & Super-Bernstein vertex operators (`arXiv:1802.01705`), Cherednik/Dunkl/Hecke non-symmetric Jack & Macdonald symmetrization, integral/modified forms, and explicit `SuperspacePoly` CMS operators ($D_{\text{Jack}}, \Delta_{\text{Jack}}$).
   - **Published $\mathcal{N}=2$ (`sage_compendium.n2`)**: `N2Superpartition` across all 6 $S_3$ ordering modes, star quatuor, classical bases & $\hat{\omega}_\alpha$, FLINT-accelerated $\mathcal{N}=2$ Jack superpolynomials, $\mathcal{N}=2$ sCMS Hamiltonian & conserved charges ($\bar{\underline{I}}_n, \bar{I}_n, \underline{I}_n$), down-hooks, evaluation formula, and **16/16 bit-for-bit parity** against published Maple reference tables.
   - **Optional C++20 Native Kernel (`cpp/superpoly_core.cpp`)**: 24 compiled combinatorics & Pieri kernels (`python cpp/build_native.py`) with automatic pure-Python fallback.
2. **Modular SageMath 9–10+ `CombinatorialFreeModule` Layer (`sage_compendium.sage`)**:
   - Cleanly decomposed `SymSuperfunctionsAlgebra` ($\mathcal{N}=1$) and `N2SymSuperfunctionsAlgebra` ($\mathcal{N}=2$), delegating heavy computations directly to `sage_compendium.core` with zero `BR(SR(...))` symbolic-ring round-trips and 100% backwards compatibility for `load('all.py')` and existing scripts.
3. **Executable Notebooks & AI-Agent Infrastructure**:
   - `SuperpolyCompendium.ipynb` (pure-Python $\mathcal{N}=1$), `notebooks/03_N2_Superpolynomials.ipynb` (pure-Python $\mathcal{N}=2$), and modernized `SageCompendium.ipynb` (338-cell SageMath 10+ worksheet).
   - First-class `AGENTS.md` (`CLAUDE.md` symlink), bundled `.agents/skills/`, `docs/NOTATION_ROSETTA.md`, `docs/CONJECTURES.yaml`, `docs/LITERATURE_MAP.md`, `CITATION.cff`, MkDocs Material + KaTeX docs, and multi-OS + SageMath 10 GitHub Actions CI.

---

## Quick Start

### Pure Python (Zero SageMath / Singular Required)

```bash
pip install -e .
# Optional: compile the C++20 native combinatorics & Pieri kernel
pip install pybind11 && python cpp/build_native.py
```

```python
from sage_compendium.n1 import P_alpha, P_qt, s, m, p
from sage_compendium.n2 import N2Superpartition, flint_n2_jack_sector

# N=1 Jack, Macdonald, and Direct-Pieri super-Schur
print(m(P_alpha[[2], [1]]))
print(p(s[[2, 0], [1]]))
print(m(P_qt[[1], [1]]))

# N=2 Jack superpolynomials (all 6 S_3 ordering modes)
jacks = flint_n2_jack_sector(2, 1, 0, 1, mode=(1, 2, 3))
```

### Inside SageMath 9.x / 10.x

```python
load('all.py')
super_init()

# N=1 Jack and Direct-Pieri super-Schur
J = Sym.Jack()
s = Sym.Schur()
m(J[[2], [1]])
p(s[[2, 0], [1]])

# N=2 Symmetric superfunctions in SageMath
from sage_compendium import N2SymSuperfunctionsAlgebra
Sym2 = N2SymSuperfunctionsAlgebra(QQqta, mode=(1, 2, 3))
m2, J2 = Sym2.Monomial(), Sym2.Jack()
```

---

## Testing & Linting

```bash
pytest -m "not slow" -v   # Fast unit, AST hygiene & core suite (< 5 s)
pytest -v                 # Full suite including 16/16 N=2 Maple parity & notebooks
ruff check src tests
```

---

## Documentation & AI-Agent Infrastructure

- [`AGENTS.md`](AGENTS.md) (`CLAUDE.md` symlink) & [`.agents/skills/`](.agents/skills/) — Ground rules, sign traps, dual-path verification protocol, and reusable agent workflows.
- [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) — Unified `core/{n1,n2}` + modular `sage/` layout and bug-fix audit.
- [`docs/NOTATION_ROSETTA.md`](docs/NOTATION_ROSETTA.md) — Unified sign & notation dictionary across papers and code.
- [`docs/CONJECTURES.yaml`](docs/CONJECTURES.yaml) — Machine-readable catalog of open problems (`arXiv:1903.07777`, `1511.05002`, `1801.02421`).
- [`docs/LITERATURE_MAP.md`](docs/LITERATURE_MAP.md) — Paper-and-equation to code cross-reference index.
- [`CITATION.cff`](CITATION.cff) — Machine-readable academic citation metadata.
