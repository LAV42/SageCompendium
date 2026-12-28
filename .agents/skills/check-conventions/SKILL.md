---
name: check-conventions
description: Step-by-step audit protocol for reconciling signs, parameter conventions, and partition indexing between papers and SageCompendium code.
---

# Skill: `check-conventions`

Run through this 5-point convention audit whenever translating a theorem or formula from an arXiv paper into `SageCompendium`.

## 1. Parameter Dictionary
- Check whether the paper uses $\alpha$ (Jack/Compendium) or $\beta = 1/\alpha$ (CMS Hamiltonians / CFT singular vectors).
- Check Macdonald parameter order $(q, t)$ vs $(t, q)$ and whether the paper's inner product has $q^{|\Lambda^a|}$ or $(-1)^{\binom{m}{2}} q^{|\Lambda^a|}$.

## 2. Variable & Cell Indexing
- Papers index variables $1$-based ($x_1, \dots, x_N; \theta_1, \dots, \theta_N$) and Young diagram cells $1$-based $(i, j)$ with $i \ge 1, j \ge 1$.
- `SageCompendium`'s `Superspace` uses $0$-based variable names (`x_0..x_{N-1}`, `theta_0..theta_{N-1}`).
- `bosonic_cells()` / `fermionic_cells()` / `upper_hook_length(i, j, alpha)` use $1$-based `(row, col)` coordinates matching `arXiv:1903.07777`.

## 3. Fermionic Sign Audit ($m \ge 2$)
Test every formula explicitly at $m = 2$ (e.g., $\Lambda = (1, 0; 1)$ or $(2, 0;)$) to verify whether a $(-1)^{\binom{m}{2}}$ factor is present:
- $\langle p_\Lambda, p_\Lambda \rangle = (-1)^{\binom{m}{2}} z_{\Lambda^s}$.
- $s_\Lambda = (-1)^{\binom{m}{2}} \hat{\omega}(\bar{s}^*_{\Lambda'})$.
- $\hat{\omega}(p_\Lambda) = (-1)^{|\Lambda| - \ell(\Lambda^s)} p_\Lambda$.
- $\hat{\omega}_{q,t}(p_\Lambda)$ vs $\hat{\rho}_{q,t}(p_\Lambda)$: verify on sector $(2, 2)$ before generalizing.

## 4. Norm Sign Convention
- `Jack.calc_norm(spart)` defaults to `signed=False` (positive norm, matching `SageCompendium.ipynb`).
- `Macdonald.calc_norm(spart)` returns the signed inner product $\langle P^{(q,t)}_\Lambda, P^{(q,t)}_\Lambda \rangle_{q,t}$ including $(-1)^{\binom{m}{2}}$.

## 5. $\mathcal{N}=2$ Mode Ordering (`arXiv:1801.02421`)
- Sectors are indexed by the refined Grassmann triple $(n \mid \bar{m}, \underline{m}, \bar{\underline{m}})$: $\bar{m}$ ($\phi$), $\underline{m}$ ($\theta$), $\bar{\underline{m}}$ ($\phi\theta$).
- Dominance order depends on `mode` $\in S_3$ permuting $(\phi\theta, \phi, \theta)$; the canonical default is `mode = (1, 2, 3)`.
