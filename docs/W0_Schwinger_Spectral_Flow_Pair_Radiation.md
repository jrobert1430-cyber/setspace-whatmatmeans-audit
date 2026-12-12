---
title: "W0-2: Non-Adiabatic Spectral-Flow Pair Radiation & Nf=2 Schwinger Deconfinement"
date: 2026-12-11
type: synthesis
status: active
inspired_by: "@WhatMatMeans"
tags:
  - kind/synthesis
  - status/active
  - topic/setspace
  - topic/gauge-theory
  - topic/quantum-physics
---

# W0-2: Non-Adiabatic Spectral-Flow Pair Radiation & $N_f=2$ Schwinger Deconfinement

> **Provenance (Hard Rule #0):** Originating from the Setspace schematic by **`@WhatMatMeans`** ($n = 2N_{\mathrm{CS}}$, $\mu = n_\mu + d_\mu - 1$, $2^d$ ancillary radiation register). Hub: [[Setspace_WhatMatMeans_Hub]].

## Gate 0A Prior-Art Position
- **Verdict:** `NARROWED_NOVEL`
- **Canonical Prior Art:** Iqbal et al. (`arXiv:1808.07885`, PRL) studied $N_f=1$ real-time $\theta$-quenches and DQPTs in Loschmidt echo; Matsumoto, Itou, and Tanizaki (`arXiv:2401.07556`, `arXiv:2407.11391`, `arXiv:2501.18960`) mapped the *static* $\theta$-dependent mass spectrum of $N_f=2$ Schwinger via DMRG/MPS.
- **Novel Contribution:** Exact identification of Setspace ancillary bit growth $d_\mu - 1 = 2k_-$ with anomalously neutral $f\bar{f}$ radiation qubits beyond net anomaly charge, verified in stroboscopic ED, closed-lattice $N=14$ ED, and $N_f=2$ vs. $N_f=1$ non-adiabatic round-trip $\theta$-ramps.

## Verified Wave 0 Results
1. **Exact Counting Identity:** Across $M$ round-trip spectral-flow cycles ($\theta: 0 \to 2\pi \to 0$) with $k_-$ reverse anomaly crossings, $d_\mu - 1 = 2k_-$ counts the anomalously neutral fermion-antifermion pair qubits emitted beyond net topological charge.
2. **Stroboscopic 2-Qubit Radiation-Bath ED ($N=8$, $m/g=0.25$):** Loschmidt echo obeys $\mathcal{L}(M) = 2^{-\gamma(d_\mu - 1)}$ with $R^2 = 0.9998$–$0.99999$ across bath-coupling $\eta \in \{0.25, 0.50, 0.85\}$ over $M=1..4$ cycles ($d_\mu = 1 + 4M$).
3. **Closed-Lattice Spontaneous Radiation ($N=14$, $Q_{\mathrm{tot}}=0$, $\dim = 3432$, zero ancillas):** Non-adiabatic localized and global $\theta$-ramps spontaneously populate pair radiation with no external bath.
4. **$N_f=2$ Deconfined Neutral Pions vs. $N_f=1$ Confinement ($N=6$, $\dim=400$):** In $N_f=2$, neutral isovector pions ($\pi^0, \pi^\pm$) reduce electric-flux energy cost per produced pair by **35–48%** relative to $N_f=1$, yielding a monotonic $R^2 = 0.973$ cascade.

## Open `first_unjustified_step` (Queued for Wave 1C)
- At $N=6$ ($N_f=2$), finite-size revivals compete with true pion deconfinement on multi-cycle ramps. Wave 1C tests $N=8$ ($\dim = 4900$ in $Q_u=Q_d=0$) with sparse Krylov evolution and a targeted isovector drive to verify whether the linear staircase becomes revival-free as $N$ increases.
