---
title: "P3-1: Nf=2 Schwinger Bosonization, a -> 0 Continuum Limit & Chiral Corridor"
date: 2026-12-11
type: synthesis
status: audited
inspired_by: "@WhatMatMeans"
tags:
  - kind/synthesis
  - status/audited
  - topic/setspace
  - topic/gauge-theory
  - topic/schwinger
---

# P3-1: $N_f=2$ Schwinger Bosonization, $a \to 0$ Continuum Limit & Chiral Corridor

> **Provenance (Hard Rule #0):** Originating from the *"Setspace extension of the Standard Model"* schematic by **`@WhatMatMeans`** ($n = 2N_{\mathrm{CS}}$, $x_\mu = (n_\mu, d_\mu)$, $\mu = n_\mu + d_\mu - 1$, $2^d$ register). Hub: [[Setspace_WhatMatMeans_Hub]]. Extends [[P2_2B_LargeN_MPS_Nf2_Isovector_Scaling]] and [[W1A_Microscopic_Schwinger_Ratchet_Kill]].

## Epistemic Verdicts
1. **Two-Flavor Abelian Bosonization (`VERIFIED`):** Exact SymPy derivation in the $(\phi_+, \phi_-)$ basis proves why pure isovector flux ($\theta_u = -\theta_d$) decouples from the Gauss-law electric field at leading order, quantitatively explaining the $>2\times$ screening of Phase 2.
2. **$a \to 0$ Continuum Limit (`SURVIVES & STRENGTHENS`):** At fixed $L_{\mathrm{phys}} = 4.0$ across $a \in \{1.0, 0.5, 0.25\}$ up to $\chi = 256$ (`trunc = 1.71e-09`, `chi=128->256` drift `0.0005` / `0.14%`), isovector `el/pair` screening strengthens monotonically as $a \to 0$, confirming it is a genuine continuum QFT effect.
3. **Gapless Chiral Limit $m/g \to 0$ (`KILLED AT FINITE VOLUME`):** Exact PBC ED shows neither $N_f=2$ nor $N_f=1$ recovers $1/\sqrt{p}$ ratchet scaling or permanent freeze-in at $m/g = 0$ in finite volume ($L_{\mathrm{phys}} < \infty$).

---

## 1. Two-Flavor Abelian Bosonization (SymPy-Verified)
Under the orthogonal rotation $\phi_\pm = (\phi_u \pm \phi_d)/\sqrt{2}$ ($|\det J| = 1$, canonical kinetic invariance verified):
- **Gauss-Law Electric Energy:** $\mathcal{H}_E = \frac{1}{2}\mu_2^2\left(\phi_+ + \frac{\theta_+}{\sqrt{2\pi}}\right)^2$ with exact Schwinger mass $\mu_2 = \sqrt{2}\,g/\sqrt{\pi} = \sqrt{2}\,\mu_1$, and $\partial \mathcal{H}_E/\partial \theta_- \equiv 0$, $\partial \mathcal{H}_E/\partial \phi_- \equiv 0$.
- **Factorized Mass Potential:** $V_m = -2c\,m\mu\cos(\sqrt{2\pi}\phi_+ + \theta_+)\cos(\sqrt{2\pi}\phi_- + \theta_-)$.
- **Zero Linear Electric Force:** For pure isovector drive ($\theta_+ = 0, \theta_- = \Delta\theta$), $\left.\partial V_m / \partial \phi_+\right|_{\phi_+=0} \equiv 0$; electric-field energy is excited solely via quadratic parametric back-reaction $\propto m\mu\cos(\sqrt{2\pi}\phi_- + \theta_-)\phi_+^2$, suppressed by $(m/\mu_2)^2$.

---

## 2. $a \to 0$ Continuum Limit ($L_{\mathrm{phys}} = 4.0, m/g = 0.25, \theta_{\max} = \pi, T_{\mathrm{phys}} = 2.0$)

| $a$ | $N$ | $N_f=2$ `IV-flux` `el/pair` ($\chi$) | $N_f=1$ `IS-flux` `el/pair` | $N_f=2$ `IS-flux` `el/pair` (`C1`) | `R(Nf1 / Nf2_IV)` | `R(Nf2_IS / Nf2_IV)` |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `1.00` | `4` | `0.5873` (`64`) | `0.6071` (`64`) | `0.6502` (`64`) | `1.034` | `1.107` |
| `0.50` | `8` | `0.4593` (`128`) | `0.5274` (`64`) | `0.5806` (`64`) | `1.148` | `1.264` |
| `0.25` | `16` | **`0.3534`** (`256`, `tr=1.71e-9`) | `0.4508` (`128`) | `0.5045` (`128`) | **`1.276`** | **`1.428`** |
| **$a \to 0$ ($O(a^2)$ Rich.)** | $\infty$ | **`0.3181`** (`0.3673` 3-pt) | `0.4253` (`0.4631`) | `0.4791` (`0.5183`) | **`1.318`** | **`1.506`** |

- **Bond-Dimension Convergence at $a=0.25, N=16$:** `el/pair` shifts by only `0.0005` (`0.14%`) from $\chi=128$ (`0.3529`) to $\chi=256$ (`0.3534`), with `dE0 = 4.0e-5` and `max_trunc = 1.71e-09`.
- **Null Control `C0` ($\theta_{\max}=0$):** `dNp = 0.0000`, `dE_el = 0.0000` (`PASS`).

---

## 3. Gapless Chiral Limit ($m/g \to 0$, W1A Corridor — Exact PBC ED)

| Sector | $m/g$ | `gap_FS` | $\alpha$ ($|\mathrm{peak}| \propto p^{-\alpha}$) | `peak(0.005 -> 0.2)` | `Q5_inf` (`p=0.2`) | `unital_err` |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $N_f=2$ ($N=4, D=36$) | `0.50` | `1.3545` | `-0.321` (`R2=0.946`) | `0.192 -> 0.599` | `+1.78e-5` | `1.6e-15` |
| $N_f=2$ ($N=4, D=36$) | `0.20` | `0.7476` | `-0.210` (`R2=0.793`) | `0.336 -> 0.693` | `+1.45e-4` | `1.7e-15` |
| $N_f=2$ ($N=4, D=36$) | `0.05` | `0.4457` | `-0.081` (`R2=0.289`) | `0.530 -> 0.684` | `+5.43e-4` | `1.6e-15` |
| $N_f=2$ ($N=4, D=36$) | `0.00` | `0.3456` | **`-0.012`** (`R2=0.008`) | `0.649 -> 0.655` | **`+8.26e-4`** | `1.5e-15` |
| $N_f=1$ ($N=6, D=20$) | `0.00` | `1.0202` | **`-0.682`** (`R2=0.971`) | `0.011 -> 0.142` | `+8.47e-2` | `1.2e-15` |

- Even at $m/g = 0$, finite-size gap $\Delta_{\mathrm{FS}} = 0.3456$ ($N_f=2$) and Schwinger anomaly mass $\mu_1$ ($N_f=1$, $\Delta_{\mathrm{FS}} = 1.0202$) prevent $\alpha$ from ever flipping positive ($1/\sqrt{p}$), while exact unitality kills permanent freeze-in.
