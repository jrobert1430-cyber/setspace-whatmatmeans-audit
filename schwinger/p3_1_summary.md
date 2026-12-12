# P3-1 Summary: $N_f=2$ Schwinger Abelian Bosonization, $a \to 0$ Continuum Limit & Chiral Corridor

> **Provenance (Hard Rule #0):** Originating from the *"Setspace extension of the Standard Model"* schematic by **`@WhatMatMeans`**. `frontier_calls == 0` for all numerics and symbolic checks.

## Verdict
1. **Part 1A (Two-Flavor Abelian Bosonization — `VERIFIED`):** Exact SymPy derivation in the orthogonal $(\phi_+, \phi_-) = (\phi_u \pm \phi_d)/\sqrt{2}$ basis proves $|\det J| = 1$, canonical kinetic invariance, exact Schwinger mass $\mu_2 = \sqrt{2}\,g/\sqrt{\pi}$ ($\mu_2/\mu_1 = \sqrt{2}$), $\partial \mathcal{H}_E / \partial \theta_- \equiv 0$, $\partial \mathcal{H}_E / \partial \phi_- \equiv 0$, and zero linear force on $\phi_+$ under pure isovector quench ($\partial V_m / \partial \phi_+|_{\phi_+=0, \theta_+=0} \equiv 0$). Electric energy arises solely through quadratic parametric back-reaction $\propto m\mu \cos(\sqrt{2\pi}\phi_- + \theta_-)\phi_+^2$, quantitatively explaining the isovector `el/pair` screening.
2. **Part 1B ($a \to 0$ Continuum Limit at Fixed $L_{\text{phys}}=4.0$, $\chi \le 256$ — `SURVIVES & STRENGTHENS`):**
   - Diabatic quench ($m/g = 0.25, g = 1.0, \theta_{\max} = \pi, T_{\text{phys}} = 2.0$, genuine positive pair production `dNp = 0.25–0.39` across all $a \in \{1.0, 0.5, 0.25\}$):
     - `Nf=2 IV-flux el/pair`: `0.5873 (a=1.0) -> 0.4593 (a=0.5) -> 0.3534 (a=0.25, chi=256)` (`chi=128 -> 256` drift `0.0005` / `0.14%`, `trunc = 1.71e-09`) $\Rightarrow$ $a \to 0$ continuum limit `0.318–0.367`.
     - `Nf=1 IS-flux el/pair`: `0.6071 -> 0.5274 -> 0.4508` $\Rightarrow$ $a \to 0$ limit `0.425–0.463`.
     - `Nf=2 IS-flux el/pair` (Control `C1`): `0.6502 -> 0.5806 -> 0.5045` $\Rightarrow$ $a \to 0$ limit `0.479–0.518`.
   - **Screening Ratio Strengthens Monotonically as $a \to 0$:** `R(Nf=1 / Nf=2 IV) = 1.034 -> 1.148 -> 1.276` ($a \to 0$ Richardson `1.318`); `R(Nf=2 IS / Nf=2 IV) = 1.107 -> 1.264 -> 1.428` ($a \to 0$ Richardson `1.506`). Control `C0` (`drive=0`) vanishes (`dNp = 0.0000, dE_el = 0.0000`).
3. **Part 1C (Gapless Chiral Limit $m/g \to 0$, W1A Corridor — `KILLED AT FINITE L_phys`):**
   - Exact PBC ED ($N_f=2, N=4, D=36$; $N_f=1, N=6, D=20$) across $m/g \in \{0.50, 0.20, 0.05, 0.01, 0.00\}$:
     - $N_f=2$: `gap_FS` shrinks `1.3545 -> 0.3456` (remains $>0$ at finite $L_{\text{phys}}$), scaling exponent $\alpha$ flattens `-0.321 -> -0.012` (never flips to $+0.5$), and strict unitality (`err <= 1.7e-15`) kills steady-state freeze-in (`Q5_inf <= 8.3e-4`).
     - $N_f=1$: Schwinger anomaly mass keeps `gap_FS = 1.0202` and $\alpha = -0.682$ even at $m/g = 0$.
