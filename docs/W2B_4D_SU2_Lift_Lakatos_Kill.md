---
title: "W2B: 4D SU(2)_L & Center-Vortex Lift — 4-Way Lakatos Kill & QCD Dual"
date: 2026-12-11
type: synthesis
status: audited
inspired_by: "@WhatMatMeans"
tags:
  - kind/synthesis
  - status/audited
  - topic/setspace
  - topic/lakatos-kill
  - topic/gauge-theory
  - topic/baryogenesis
---

# W2B: 4D $SU(2)_L$ & Center-Vortex Lift — 4-Way Lakatos Kill & QCD Dual

> **Provenance (Hard Rule #0):** Originating from the Setspace schematic by **`@WhatMatMeans`** ($n = 2N_{\mathrm{CS}}$, $x_\mu = (n_\mu, d_\mu)$, $2^d$ register). Hub: [[Setspace_WhatMatMeans_Hub]]. Extends [[W1A_Microscopic_Schwinger_Ratchet_Kill]] and [[W1C_Nf2_N8_Isovector_Selection_Rule]] to 4D.

## Verdict & 4-Way Lakatos Autopsy (`wave2b_4d_su2_lift_audit.py`)
- **Primary Verdict:** `KILLED` for lifting 1+1D unital Setspace $1/\sqrt{p}$ ratchet or $N_f=2$ pion deconfinement to 4D electroweak $SU(2)_L$ baryogenesis; `NARROWED_CORRIDOR` strictly for the non-baryogenetic 4D QCD $I=0$ selection rule.
- **4-Way Lakatos Autopsy:**
  - **`TYPE_III_REGIME_BOUNDARY`:** Broken-phase 4D $SU(2)_L$ ($T < T_{\mathrm{EW}}$) is gapped by $M_W = 80.4\text{ GeV}$ and $E_{\mathrm{sph}} = 9.1\text{ TeV}$, tunneling-suppressed by $e^{-S_{\mathrm{BPST}}} \sim 10^{-81.2}$ ($S_{\mathrm{BPST}} = 186.88$, 1D WKB $S_E = 301.82$), and Yukawa-screened ($M_W^{-1} = 0.00245\text{ fm}$, perimeter law — no linear flux string).
  - **`TYPE_I_INVARIANT_IMPOSSIBILITY`:** Symmetric-phase 4D $SU(2)_L$ ($T > 160\text{ GeV}$) enforces $\rho_\infty = I/D$ via unitality over $\Gamma_{B+L}/H \sim 3.82 \times 10^9$ cycles, kills branch overlap $\gamma \to 0$ via thermal Landau damping $\Gamma_{\mathrm{dec}} \sim g_W^2 T$ (and 3D Linde magnetic gap $m_{\mathrm{mag}} \sim g_W^2 T$), has unphysical $\theta_{SU(2)}$ (rotated away by $U(1)_{B+L}$), and SM EWPT at $m_H = 125\text{ GeV}$ is a smooth crossover.
  - **`TYPE_II_COORDINATE_RESCUE`:** The 4D SM ’t Hooft vertex produces **12 chiral Weyl modes** per $\Delta N_{\mathrm{CS}} = +1$ ($\Delta B = \Delta L = 3$, $\Delta(B+L) = 6$), a $6\times$ mismatch against Setspace's $n = 2N_{\mathrm{CS}}$; dropping unitality to use BSM $\dot{\theta}(t)$ chemical bias recovers standard spontaneous baryogenesis (no $1/\sqrt{p}$ scaling).
  - **`TYPE_IV_LAX_ENRICHMENT`:** Rejected — postulating flavor-dependent isovector gluon $\theta_u \neq \theta_d$ violates 4D QCD color-flavor factorization and gauge invariance.

## Non-Vacuous Sideways Dual (Gate 4 `vacuous_dual_check`)
- **4D QCD $I=0$ Selection Rule:** [[W1C_Nf2_N8_Isovector_Selection_Rule]]'s exact $u \leftrightarrow d$ symmetry lifts verbatim to 4D $N_f=2$ QCD: $\theta_{\mathrm{QCD}}(t) G\tilde{G}$ ($I=0$) has identically zero coupling to single $\pi^0$ ($I=1$) and symmetric $3\pi^0$ at $m_u = m_d$. Leading-order ChPT gives $\theta_{\mathrm{eff},\pi^0} = \frac{m_d - m_u}{m_u + m_d}\theta_{\mathrm{QCD}} \approx 0.3703\,\theta_{\mathrm{QCD}}$ (with $B=L=0$).
