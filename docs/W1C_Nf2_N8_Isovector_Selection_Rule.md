---
title: "W1C: Nf=2 Schwinger N=8 Scaling, Exact Selection Rule & Isovector Unlock"
date: 2026-12-11
type: synthesis
status: audited
inspired_by: "@WhatMatMeans"
tags:
  - kind/synthesis
  - status/audited
  - topic/setspace
  - topic/gauge-theory
  - topic/quantum-physics
---

# W1C: $N_f=2$ Schwinger $N=8$ Scaling, Exact Selection Rule & Isovector Unlock

> **Provenance (Hard Rule #0):** Originating from the Setspace schematic by **`@WhatMatMeans`** ($d_\mu - 1 = 2k_-$ pair-radiation counting). Hub: [[Setspace_WhatMatMeans_Hub]]. Refines [[W0_Schwinger_Spectral_Flow_Pair_Radiation]].

## Exact Findings (`wave1c_nf2_n8_scaling.py`, $N=8, \dim=4,900$, Krylov `expm_multiply`)
1. **Exact $u \leftrightarrow d$ Symmetry Selection Rule (Narrowing Wave 0):** Because total electric flux $L_{\mathrm{tot}} = L_u + L_d$ is $u \leftrightarrow d$ symmetric ($p_{ud} = +1$), $\langle \pi^0 | L_{\mathrm{tot}} | \Omega \rangle = 0$ identically at $\theta = 0, \pi, 2\pi$. Standard $U(1)_V$ $\theta_V$-ramps cannot excite single neutral pions $\pi^0$ (`p_pi0 = 0.000`) and instead excite $I=0$ ($\eta'$ and multi-meson) states.
2. **Finite-Size Revivals Persist Under Standard $\theta_V$ at $N=8$:** Peak revival amplitude drops $\sim 9\times$ on Global $T=15$ (`0.578 -> 0.065`), and flavor entanglement $S_{u|d}(M)$ grows cleanly, but $\mathcal{L}(M)$ itself still revives (`Loc-3 T=8` drops from $R^2=0.973$ at $N=6$ to $R^2=0.877$ at $N=8$). Furthermore, Global $N_f=2, N=8$ electric cost per pair (`el/pair = 1.123–1.234`) converges to confined $N_f=1, N=8$ (`1.128–1.214`), falsifying the claim that standard $\theta_V$ ramps alone realize pion-deconfined radiation at $N=8$.
3. **Targeted Isovector Drive (`IV-flux`: $\theta_u = +\theta, \theta_d = -\theta$) Unlocks Deconfined Pion Radiation:** Breaking $p_{ud}$ via $L_{\mathrm{iso}} = \sum_j (L_{j,u} - L_{j,d})$ ($|\langle \pi^0 | L_{\mathrm{iso}} | \Omega \rangle| = 1.185$–$1.271$) yields:
   - Electric-flux cost per pair drops to **`el/pair = 0.561–0.663`** (**45% below $N_f=1, N=8$ Global** and **58% below $N_f=1, N=12$ Global**).
   - **`5x–12x` isovector-over-charge fluctuation dominance** ($\Delta\langle Q_{\mathrm{iso}}^2\rangle$ vs. $\Delta\langle Q_{\mathrm{tot}}^2\rangle$).
   - Clean **$R^2 = 0.995$** monotonic staircase at moderate drive ($\theta_{\max}=\pi, T=15$, $\mathcal{L}(M) = [0.915, 0.854, 0.789, 0.741, 0.673]$), while strong isovector drives ($\ge 1.25\pi$) still exhibit finite-size revivals at $N=8$.
4. **Controls (C1 & C2):** Adiabatic control C1 passes ($\mathcal{L}(1) = 0.9987$ on `Loc-3 T=300`, $0.9998$ on `Global T=600`); confined $N_f=1$ control C2 confirms high electric cost (`1.13–1.56`) and strong revivals.
