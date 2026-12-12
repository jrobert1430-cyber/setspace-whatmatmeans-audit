---
title: "P4-2: Nf=2 Schwinger Multi-Cycle Adiabatic Continuum Sweep & PBC Chiral Gap Scaling"
date: 2026-12-11
type: synthesis
status: audited
inspired_by: "@WhatMatMeans"
tags:
  - kind/synthesis
  - status/audited
  - topic/setspace
  - topic/quantum-physics
---

# P4-2: $N_f=2$ Schwinger Adiabatic Continuum Sweep ($L_{\mathrm{phys}} = 4, 6$) & PBC Chiral Gap ($m/g = 0$)

> **Provenance (Hard Rule #0):** Inspired by and crediting **`@WhatMatMeans`** (*"Setspace extension of the Standard Model"*). Hub: [[Setspace_WhatMatMeans_Hub]]. Extends [[P3_1_Nf2_Bosonization_Continuum_and_Chiral_Limit]]. Zero frontier API calls (`frontier_calls == 0`), `$0` local CPU (`153.4s`, `spawn` multiprocessing).

## 1. Multi-Cycle Adiabatic Continuum Limit ($T_{\mathrm{cycle}} = 8.0$, $M = 1, 2$, $m/g = 0.25$, $\theta_{\max} = \pi$)

Across $a \in \{1.0, 0.5, 0.25\}$ at $L_{\mathrm{phys}} = 6.0$ ($N \in \{6, 12, 24\}$, $\chi \le 128$):
- **Gapped Sectors Return Adiabatically:** Heavy Schwinger-gapped drives (`Nf=1 IS` and `Nf=2 IS`) return nearly elastically to the vacuum under the slow `T_cycle = 8.0` ramp ($|\Delta N_p| \le 0.09$), confirming why fast diabatic pulses (`T = 2.0`, Phase 3) are required for a direct $R = (el/p)_{N_f=1} / (el/p)_{N_f=2,\mathrm{IV}}$ ratio.
- **Light Neutral Pion Sector Radiates Strongly with Strengthening Continuum Screening:** Pure isovector `Nf=2 IV` breaks adiabaticity into the light pion mode $\phi_-$, radiating substantial real pair density (`dN_p = +0.490` at `M=1`, `+0.735` at `M=2` at `N=24, a=0.25`; null control `L6_c0_null_drive0_a0.5` yields `dN_p = 0.000`) while electric energy per pair drops monotonically as $a \to 0$:
  - **`M = 1` (`t = 8.0`):** `0.7675 -> 0.4008 -> 0.2775` ($O(a^2)$ fit `0.2575`, Richardson **`0.2364`**; $\chi=64\to 96$ drift `0.0086` at $N=24$).
  - **`M = 2` (`t = 16.0`):** `0.6282 -> 0.4271 -> 0.3331` ($O(a^2)$ fit `0.3310`, Richardson **`0.3018`**).

## 2. Exact Sparse PBC Chiral Gap at $m/g = 0$ ($N \bmod 4$ Staggered Parity)

Exact sparse PBC diagonalization (`scipy.sparse.linalg.eigsh`, $D \le 4{,}900$) at $m/g = 0, g = 1.0, a = 1.0$:

| Model | $N=4$ ($0 \bmod 4$) | $N=6$ ($2 \bmod 4$) | $N=8$ ($0 \bmod 4$) | $N=10$ ($2 \bmod 4$) | Physics |
| :--- | :---: | :---: | :---: | :---: | :--- |
| $N_f=2$ ($D \le 4900$) | `0.3456` | `1.0069` | `0.4229` | — | $N \bmod 4$ Dirac-cone BC; $\Delta_{\mathrm{FS}} \ge 0.346 > 0$ |
| $N_f=1$ ($D \le 252$) | `0.2655` | `1.0202` | `0.3152` | `0.7042` | Brackets exact $\mu_1 = g/\sqrt{\pi} = 0.5642$ from below/above |

Both staggered congruence classes maintain a strict finite-volume gap $\Delta_{\mathrm{FS}} \ge 0.265 > 0$, closing the finite-volume $m/g = 0$ chiral ratchet corridor (`W1A` / `P3-1C`).
