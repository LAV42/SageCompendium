# Notation & Conventions Rosetta Stone

Unified reference mapping mathematical symbols across the foundational papers (`math/0412306`, `arXiv:1903.07777`, `arXiv:1511.05002`, `arXiv:1801.02421`) and `SageCompendium`.

---

## 1. $\mathcal{N}=1$ Symmetric Superfunctions (`arXiv:1903.07777`)

| Concept | Paper Notation | `SageCompendium` (SageMath API) |
| --- | --- | --- |
| Variables | $x_1,\dots,x_N;\ \theta_1,\dots,\theta_N$ | `ss.x_0..ss.x_{N-1}`, `ss.theta_0..ss.theta_{N-1}` (0-indexed) |
| Superpartition | $\Lambda = (\Lambda^a; \Lambda^s)$ | `Sparts([ferm, bos])` |
| Sector (bosonic, fermionic degree) | $(n \mid m)$, $|\Lambda| = n$, $\underline{\Lambda} = m$ | `spart.sector()` $\to (n, m)$ |
| Total length | $\ell(\Lambda) = m + \ell(\Lambda^s)$ | `len(spart)` |
| Partition pair | $(\Lambda^*, \Lambda^\circledast)$ | `spart.partition_pair()` |
| Conjugate superpartition | $\Lambda'$ | `spart.conjugate()` |
| Bosonic / fermionic cells | $\mathcal{B}(\Lambda)$, $\mathcal{F}(\Lambda)$ | `spart.bosonic_cells()`, `spart.fermionic_cells()` (1-indexed) |
| Box statistic | $\zeta_\Lambda$ | `spart.zeta()` |
| Upper / lower hook length | $h^\uparrow_\Lambda(s;\alpha)$, $h^\downarrow_\Lambda(s;\alpha)$ | `spart.upper_hook_length(i, j, alpha)`, `lower_hook_length(i, j, alpha)` |
| Classical bases | $m_\Lambda, p_\Lambda, e_\Lambda, h_\Lambda$ | `Sym.Monomial()`, `Powersum()`, `Elementary()`, `Homogeneous()` |
| Deformed homogeneous bases | $g^{(\alpha)}_\Lambda, g^{(q,t)}_\Lambda$ | `Sym.Galpha()`, `Sym.Gqt()` |
| Jack & Macdonald superpolynomials | $P^{(\alpha)}_\Lambda, P^{(q,t)}_\Lambda$ (monic in $m_\Lambda$) | `Sym.Jack()`, `Sym.Macdonald()` |
| Four super-Schur bases | $s_\Lambda, \bar{s}_\Lambda, s^*_\Lambda, \bar{s}^*_\Lambda$ | `Sym.Schur()`, `SchurBar()`, `SchurStar()`, `SchurBarStar()` |
| Automorphisms | $\hat{\omega}, \hat{\omega}_\alpha, \hat{\omega}_{q,t}, \hat{\rho}_{q,t}, \phi_t$ | `.omega()`, `.omega_alpha()`, `.omega_qt()`, `.rho_qt()`, `.phi_t()` |
| Scalar products | $\langle\cdot,\cdot\rangle$, $\langle\cdot,\cdot\rangle_\alpha$, $\langle\cdot,\cdot\rangle_{q,t}$ | `.scalar_product()`, `.scalar_alpha()`, `.scalar_qt()` |
| Calogero–Sutherland operators | $D_{\text{Jack}}, \Delta_{\text{Jack}}$ | `ss.Djack(poly)`, `ss.DeltaJack(poly)` |

### Exact Sign Formulas ($\mathcal{N}=1$)

- **Graded commutativity**: $f \cdot g = (-1)^{m_f m_g} g \cdot f$.
- **Signed power-sum norm**:
  $$z_\Lambda = (-1)^{\binom{m}{2}} z_{\Lambda^s}, \qquad z_\mu = \prod_{k \ge 1} k^{n_k(\mu)} n_k(\mu)!.$$
- **Scalar products**:
  $$\langle p_\Lambda, p_\Omega \rangle = z_\Lambda\,\delta_{\Lambda,\Omega}, \qquad \langle p_\Lambda, p_\Omega \rangle_\alpha = \alpha^{\ell(\Lambda)} z_\Lambda\,\delta_{\Lambda,\Omega},$$
  $$\langle p_\Lambda, p_\Omega \rangle_{q,t} = q^{|\Lambda^a|} \prod_{i=1}^{\ell(\Lambda^s)} \frac{1 - q^{\Lambda^s_i}}{1 - t^{\Lambda^s_i}} \, z_\Lambda\,\delta_{\Lambda,\Omega}.$$
- **Involution $\hat{\omega}$**:
  $$\hat{\omega}(\tilde{p}_k) = (-1)^k \tilde{p}_k, \qquad \hat{\omega}(p_k) = (-1)^{k-1} p_k \implies \hat{\omega}(p_\Lambda) = (-1)^{|\Lambda| - \ell(\Lambda^s)} p_\Lambda.$$
- **Super-Schur dualities**:
  $$s_\Lambda = (-1)^{\binom{m}{2}} \hat{\omega}(\bar{s}^*_{\Lambda'}), \qquad s^*_\Lambda = (-1)^{\binom{m}{2}} \hat{\omega}(\bar{s}_{\Lambda'}).$$
- **Parameter warning**: Jack/Compendium papers use $\alpha$; CMS/CFT physics papers often use $\beta = 1/\alpha$.

---

## 2. $\mathcal{N}=2$ Symmetric Superfunctions (`arXiv:1511.05002`, `arXiv:1801.02421`)

| Concept | Paper Notation | Pure Python (`sage_compendium.n2`) | SageMath (`N2SymSuperfunctionsAlgebra`) |
| --- | --- | --- | --- |
| Variables | $z_1,\dots,z_N;\ \phi_1,\dots,\phi_N;\ \theta_1,\dots,\theta_N$ | `N2SuperspacePoly` (interleaved bits $2k \leftrightarrow \phi_k, 2k+1 \leftrightarrow \theta_k$) | — |
| $\mathcal{N}=2$ superpartition | $\Lambda = (\Lambda^{\phi\theta}; \Lambda^\phi; \Lambda^\theta; \Lambda^s)$ | `N2Superpartition(phitheta, phi, theta, bosonic)` | `N2Superpartition(...)` |
| Refined sector | $(n \mid \bar{m}, \underline{m}, \bar{\underline{m}})$ | `spart.sector` $\to (n, \bar{m}, \underline{m}, \bar{\underline{m}})$ | `Sym2.sector_superpartitions(...)` |
| Star quatuor | $(\Lambda^{(0)}, \Lambda^{(1)}, \Lambda^{(2)}, \Lambda^{(3)})$ | `spart.star_quatuor(mode)` | `spart.star_quatuor(mode)` |
| Dominance ordering | permutation `mode` $\in S_3$ of $(\phi\theta, \phi, \theta)$ | `mode=(1, 2, 3)` (default) | `N2SymSuperfunctionsAlgebra(BR, mode=(1, 2, 3))` |
| Classical bases | $m_\Lambda, p_\Lambda, e_\Lambda, h_\Lambda$ | `n2_monomial_product`, `n2_p_to_m_on_basis`, `n2_e_to_m`, `n2_h_to_m` | `Sym2.Monomial()`, `Powersum()`, `Elementary()`, `Homogeneous()` |
| $\mathcal{N}=2$ Jack polynomial | $P^{(\alpha)}_\Lambda$ | `flint_n2_jack_sector(...)`, `n2_jack_sector(...)` | `Sym2.Jack()` |
| $\mathcal{N}=2$ sCMS & charges | $\mathcal{H}_{\text{sCMS}}, \bar{\underline{I}}_n, \bar{I}_n, \underline{I}_n$ | `n2_scms_hamiltonian`, `n2_Ibarbar_n`, `n2_Ibar_n`, `n2_Iubar_n` | — |
