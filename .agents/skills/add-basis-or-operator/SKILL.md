---
name: add-basis-or-operator
description: Exact recipe for extending SageCompendium with a new symmetric superfunction basis, automorphism, or superspace operator while preserving SageMath BindableClass semantics and AST hygiene.
---

# Skill: `add-basis-or-operator`

Follow this recipe whenever adding a new realization, coercion morphism, or superspace operator to `SageCompendium`.

## 1. Choose the Right Module

- **Combinatorial rules / pure-Python transitions**: `src/sage_compendium/pieri.py` (or `src/sage_compendium/core/` in v3.0+). Keep zero hard imports of `sage.*`.
- **SageMath basis realizations**:
  - Classical / multiplicative bases: `src/sage_compendium/sage/bases_classical.py`
  - Super-Schur bases: `src/sage_compendium/sage/bases_schur.py`
  - Orthogonal / deformed bases: `src/sage_compendium/sage/bases_orthogonal.py`
- **Basis change morphisms & transition matrices**: `src/sage_compendium/sage/morphisms.py`
- **Realization registration**: `src/sage_compendium/sage/algebra.py`
- **Explicit polynomial operators**: `src/sage_compendium/sage/superspace.py`

## 2. SageMath `BindableClass` & Coercion Rules

1. Inherit new realizations from `Basis` or `MultiplicativeBasis` (`sage/bases_common.py`).
2. Attach the basis class directly as a class attribute on `SymSuperfunctionsAlgebra` so `Sym.MyBasis()` binds `Sym` via `BindableClass`.
3. Register coercions in `SymSuperfunctionsAlgebra.__init__`. Only pass `triangular="upper"` or `triangular="lower"` when triangularity holds **provably for all sectors $(n, m)$**! Otherwise register both forward and inverse morphisms explicitly.
4. Keep all arithmetic inside `self.base_ring()` — **never** call `SR(...)` or import `sage.symbolic.ring`.
5. Never touch `globals()` and never unpack `BR.gens()` positionally (always use `BR.gens_dict()["q"]`, etc.).

## 3. Verification Requirements

1. Add a unit test in `tests/` exercising the new basis/operator in pure Python (or mock-Sage).
2. Re-run `pytest -m "not slow" -v` to confirm AST hygiene (`test_ast_hygiene_no_py2_no_globals_pollution_no_sr_roundtrips`) and compilation pass.
3. Update `docs/NOTATION_ROSETTA.md` and `docs/LITERATURE_MAP.md` with the exact paper equation reference.
