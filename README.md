# Symmetric Superpolynomials Module for SageMath (`SageCompendium` v2.1)

Companion SageMath 9–10+ package, pure-Python bridge, and interactive notebooks for:

> **L. Alarie-Vézina, O. Blondeau-Fournier, P. Desrosiers, L. Lapointe, and P. Mathieu**,
> *Symmetric functions in superspace: a compendium of results and open problems (including a SageMath worksheet)*,
> [arXiv:1903.07777](https://arxiv.org/abs/1903.07777) (2019).

---

## Highlights of v2.0 Modernisation

Originally written for SageMath 8.1 (Python 2.7), `SageCompendium` has been refactored into a standard, modular Python 3 / SageMath 9–10+ package (`src/sage_compendium/` + `pyproject.toml`) while keeping full backwards compatibility with legacy `load('all.py')` workflows and preserving the entire upstream git history:

1. **Standard Package Layout (`src/sage_compendium/`)**:
   - `superpartition.py`: `BosonicPartition`, `FermionicPartition`, `Superpartition`, `Superpartitions` (proper `__hash__`/`_richcmp_`, fixed `op_NE` on `BosonicPartition`, fixed empty `conjugate()`, Python 3 `chr` diagrams, `dict_keys`-safe `sort_by_dominance`, integer `// 2`).
   - `pieri.py`: Pure-Python, bug-fixed Pieri rules (`is_RMI`, `is_CMI`, `is_RMII`, `is_CMII`, row/column multiplications, and direct `p <-> s`, `h <-> s*`, `e <-> sbar`, `p <-> sbar*` transition matrices ported from `origin/pieri` without the `sbar` triangularity bug of commit `9062893`).
   - `backend.py`: **Shared-machinery adapter** connecting `SageCompendium` to [`superpoly`](../superpoly/). When `superpoly` is installed, heavy sector computations (C++20 native monomial products, FLINT-accelerated Jack/Macdonald expansions, FLINT Pieri super-Schurs, and pure-Python superspace operators) are delegated automatically and coerced directly into Sage's `QQ['q', 't', 'alpha'].fraction_field()` without touching `SR`. Falls back cleanly to pure SageMath if `superpoly` is absent.
   - `cache.py`: Portable, versioned JSON / gzipped-JSON cache (`SuperCache`) replacing fragile Python 2 `.sobj` pickles, with graceful read-only fallback for legacy `.sobj` files.
   - `algebra.py`: Modernized `SymSuperfunctionsAlgebra` eliminating all `BR(SR(...))` symbolic-ring round-trips, fixing the monomial product bosonic summand-pair multiplicity bug, fixing `morph_Schur_to_SchurBarStar`, fixing `Gqt`/`rho_qt` generator unpacking, and using exact `QQ(t)` limits in `_schur_qt_limit`.
   - `superspace.py`: Modernized `Superspace` (alias `superspace`) with **zero `globals()` pollution** (variables stored on `self` + opt-in `inject_variables(namespace)`), canonical `apply_permutation` (alias `apply_permuation`), and dual Singular / `superpoly` backends.
   - Thin root shims (`all.py`, `__init__.py`, `superpartition.py`, `superspace.py`, `sym_superfunct.py`) preserve backwards compatibility with legacy `load('all.py')` and existing Sage scripts.
2. **Modernised Notebooks**:
   - `SageCompendium.ipynb`: Full 338-cell SageMath companion worksheet updated to modern `SageMath` / Python 3 metadata and syntax (`list(range(...))`, `list(.keys())[0]`, `list(.values())`, integer `// 2`, raw LaTeX strings, explicit `x_vars()`/`theta_vars()` unpacking).
   - `SuperpolyCompendium.ipynb`: Runnable pure-Python companion notebook mirroring all 7 sections of `arXiv:1903.07777` (Superpartitions, Superspace, Classical Bases, Jack, Macdonald, Double Macdonald, Super-Schurs & Pieri) using `superpoly` + `sage_compendium` with zero Sage/Singular dependencies.

---

## Quick Start

### Option A: Inside SageMath 9.x / 10.x (Legacy or Editable Install)
```bash
cd packages/SageCompendium
sage
```
Inside Sage:
```python
load('all.py')
super_init()

# Example: Jack superpolynomials and fast Pieri super-Schurs
J = Sym.Jack()
s = Sym.Schur()
m(J[[2], [1]])
p(s[[2, 0], [1]])
```
Or install into Sage's Python environment:
```bash
sage -pip install -e .
```

### Option B: Pure Python (No SageMath / Singular Required)
Install with `superpoly` (or run from the workspace `uv` environment):
```bash
uv run pytest -v packages/SageCompendium/tests/test_sage_compendium.py
```
Open `SuperpolyCompendium.ipynb` in Jupyter to explore every section of `arXiv:1903.07777` interactively in pure Python.

---

## Documentation & AI-Agent Infrastructure

- [`AGENTS.md`](AGENTS.md) (`CLAUDE.md` symlink) & [`.agents/skills/`](.agents/skills/) — Ground rules, sign traps, dual-path verification protocol, and reusable agent workflows.
- [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) — Modular `sage/` layout, shared-machinery integration, and bug-fix audit.
- [`docs/NOTATION_ROSETTA.md`](docs/NOTATION_ROSETTA.md) — Unified sign & notation dictionary across papers and code.
- [`docs/CONJECTURES.yaml`](docs/CONJECTURES.yaml) — Machine-readable catalog of open problems (`arXiv:1903.07777`, `1511.05002`, `1801.02421`).
- [`docs/LITERATURE_MAP.md`](docs/LITERATURE_MAP.md) — Paper-and-equation to code cross-reference index.
