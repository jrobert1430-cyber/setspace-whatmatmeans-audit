---
title: "P2-2B: Large-N MPS/2TDVP Nf=2 Isovector Scaling (N=8..20)"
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

# P2-2B: Large-$N$ MPS/2TDVP $N_f=2$ Isovector Scaling ($N = 8..20$)

> **Provenance (Hard Rule #0):** Originating from the *"Setspace extension of the Standard Model"* schematic by **`@WhatMatMeans`** ($n = 2N_{\mathrm{CS}}$, $x_\mu = (n_\mu, d_\mu)$, $\mu = n_\mu + d_\mu - 1$, $2^d$ register). Hub: [[Setspace_WhatMatMeans_Hub]]. Scales [[W1C_Nf2_N8_Isovector_Selection_Rule]] from $N=8$ ED to $N=12, 16, 20$.

## Epistemic Verdict: `NARROWED_SURVIVOR`
1. **Strong-Drive Revivals (`theta_max = 1.25pi, T = 8`) `KILLED` as Finite-Size Artifact:** The $N=8$ revival vanishes completely for $N \ge 12$ at $\chi = 128$ (`rev_jump = -0.0299` at $N=12$, `-0.0076` at $N=16$, `-0.0037` at $N=20$; $L_5 = 0.0276 \to 0.0201 \to 0.0180$), confirming it was a finite-size Poincaré recurrence rather than a thermodynamic-limit quantum scar.
2. **Isovector Screening (`el/pair`) `SURVIVES` to $N = 20$:** Electric energy per produced pair stabilizes tightly across $\chi = 64 \to 128$ (`0.3%–3.3%` shift) and plateaus near **`0.67–0.69`** ($N_f=2$ `IV-flux`, $\theta=\pi$) vs. **`0.91`** ($N_f=2$ `IS-flux`, $\theta=2\pi$) vs. **`1.51`** ($N_f=1$, $>2.1\times$ higher), confirming thermodynamic-limit isovector screening.

---

## 1. Engine & Exact-ED Positive Control C0 ($N = 6, 8$)
- **Script:** `p2_2b_mps_nf2_isovector_scaling.py` (custom $U(1)_u \times U(1)_d$ QN-conserving MPS + exact $D_W=7$ MPO + 2-site DMRG + 2nd-order 2TDVP; `frontier_calls == 0`).
- **C0 Exact-ED Match:**
  - $N=6, N_f=2$ `IV-flux` ($\theta=1.25\pi, T=8$): `dE0 = 8.9e-16`, `dE1 = 1.6e-14`, `max|dL| = 1.53e-12`, `max|d(el/p)| = 8.54e-11`.
  - $N=8, N_f=2$ `IV-flux` ($\theta=\pi, T=15, \chi=32$): `dE0 = 2.4e-13`, `dE1 = 4.2e-08`, `el/p = 0.6280..0.6491` vs. ED `0.6217..0.6627`.
  - $N=8, N_f=1$ `IS-flux` ($\theta=2\pi, T=15$): `dE0 = 1.3e-15`, `max|dL| = 2.69e-12`.

---

## 2. Bond-Dimension Convergence ($\chi \in \{32, 64, 128\}$) & $N = 8..20$ Scaling

### A. $N_f=2$ `IV-flux` ($\chi = 128$ headline, with $\chi = 64 \to 128$ deltas)
| $N$ | Drive | `E0` | `L5` ($\chi=128$) | `dL` ($64\to 128$) | `el/p5` ($\chi=128$) | `d(el/p)` ($64\to 128$) | `Sh5` ($\chi=128$) | `rev_jump` |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| 8 (ED) | $\theta=\pi, T=15$ | `-4.379` | — | — | `0.6627` | — | — | — |
| 12 | $\theta=\pi, T=15$ | `-6.7075824` | `0.3352` | `0.1611` | **`0.6794`** | `0.0207` | `4.906` | `-0.0444` |
| 16 | $\theta=\pi, T=15$ | `-9.0358652` | `0.3878` | `0.0388` | **`0.6688`** | `0.0169` | `4.737` | `-0.0150` |
| 20 | $\theta=\pi, T=15$ | `-11.3639969` | `0.3877` | `0.1138` | **`0.6883`** | `0.0023` | `4.379` | `+0.0125` |
| 8 (ED) | $\theta=1.25\pi, T=8$ | `-4.379` | — | — | `0.7362` | — | — | (revival) |
| 12 | $\theta=1.25\pi, T=8$ | `-6.7075824` | `0.0276` | `0.0396` | **`0.7114`** | `0.0171` | `6.123` | **`-0.0299`** |
| 16 | $\theta=1.25\pi, T=8$ | `-9.0358652` | `0.0201` | `0.0311` | **`0.7282`** | `0.0242` | `6.174` | **`-0.0076`** |
| 20 | $\theta=1.25\pi, T=8$ | `-11.3639969` | `0.0180` | `0.0387` | **`0.7421`** | `0.0121` | `5.813` | **`-0.0037`** |

### B. $N_f=2$ `IS-flux` ($\chi=48$) & $N_f=1$ ($\chi=64$) Controls ($\theta=2\pi, T=15$)
| $N$ | $N_f=2$ `IS-flux` `el/p5` (`p_pi0_max`) | $N_f=1$ `IS-flux` `el/p5` (`L5`) |
| :---: | :---: | :---: |
| 8 | `0.7933` (`1.11e-2`) | `1.0068` (`0.2084`) |
| 12 | `0.8434` (`4.66e-2`) | `1.4955` (`0.0075`) |
| 16 | `0.8967` (`1.61e-2`) | `1.5260` (`0.0021`) |
| 20 | `0.9104` (`2.21e-6`) | `1.5119` (`0.0006`) |

---

## 3. Gate 3 Blind-Critic Caveats (Mandatory Disclosures)
1. **Entanglement-Limited `L5` and `Sh5`:** While local `el/p5` is stabilized (`d(el/p) = 0.0023–0.0242` between $\chi=64$ and $\chi=128$), global Loschmidt echo `L5` (`dL = 0.031–0.161`) and half-chain entropy `Sh5` (`dSh = 0.70–1.16`, `max_trunc = 6.1e-4–1.1e-3`) are **not** fully $\chi$-converged at $\chi = 128$. Do not claim exact converged `L(t)` at $N=16, 20$.
2. **Invalid Exponential-Decay Fits at $\theta=\pi$:** Because `r2 < 0` (`-2.39` at $N=16$, `-33.01` at $N=20, \chi=128$), exponential decay rates $\alpha$ at moderate drive $\theta=\pi$ are invalid and must not be quoted as exponential laws.
3. **Plateau vs. Linear $1/N$ Extrapolation:** `Nf2 IV` `el/p5` is already essentially flat/non-monotonic across $N \in [8, 20]$ (linear $1/N$ fits give `0.6953` with $R^2=0.550$ at $\theta=\pi$ and `0.7323` with $R^2=0.0075$ at $\theta=1.25\pi$), so report it as an observed plateau (`0.67–0.69` / `0.71–0.74`) rather than a tight $1/N$ scaling law.
4. **Lower $\chi$ on `IS-flux` Control:** `is_int` was run at $\chi=48$ (vs. $\chi=128$ for `IV-flux`), showing finite-$\chi$ $|\pi^0\rangle$ overlap up to `4.66%` at $N=12$ before dropping to `2.21e-6` at $N=20$.
