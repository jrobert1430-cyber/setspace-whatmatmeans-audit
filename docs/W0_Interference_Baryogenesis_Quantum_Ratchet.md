---
title: "W0-5: Coherence-Driven Interference Baryogenesis & 1/sqrt(p) Unital Ratchet Freeze-In"
date: 2026-12-11
type: synthesis
status: active
inspired_by: "@WhatMatMeans"
tags:
  - kind/synthesis
  - status/active
  - topic/setspace
  - topic/baryogenesis
  - topic/quantum-thermodynamics
---

# W0-5: Coherence-Driven Interference Baryogenesis & $1/\sqrt{p}$ Unital Ratchet Freeze-In

> **Provenance (Hard Rule #0):** Originating from the Setspace schematic by **`@WhatMatMeans`** ($\Delta d = 0$ on $\Delta n = +1$ vs. $\Delta d = +2$ on $\Delta n = -1$, inducing asymmetric bath overlap). Hub: [[Setspace_WhatMatMeans_Hub]].

## Gate 0A Prior-Art Position
- **Verdict:** `GENUINELY_NOVEL` (Candidate — pending Wave 1A microscopic test & Gate 3 blind review)
- **Canonical Prior Art:** Szymborska, Denisov, and Hänggi; Flach, Denisov et al. proved that a parity- and time-reversal-symmetric Hamiltonian with parity-symmetric open dynamics forbids directed ratchet transport from a real symmetric wavepacket ($\langle p \rangle = 0$).
- **Why Setspace Evades the No-Go:** The Setspace channel $\mathcal{E}_\gamma$ is **strictly unital** ($\mathcal{E}_\gamma(I) = I$) with **symmetric branch weights** ($p_+ = p_- = p$) and a **100% $CP$-symmetric** sphaleron Hamiltonian $H_{\mathrm{sym}}$, yet the asymmetric ancillary Hilbert-space growth ($\Delta d = 0$ vs. $\Delta d = +2$) produces a bath-interference commutator $c_1[S_+ - S_-, \rho]$ that breaks parity/$CP$ purely in the dissipative-interference channel!

## Verified Wave 0 Results
1. **Permanent Chiral Freeze-In from a Stationary Real State:** Starting from a real, $\mathcal{P}$- and $\mathcal{T}$-invariant Gaussian wavepacket ($\phi_0 = 0$) in a 100% $CP$-symmetric periodic sphaleron potential $H_{\mathrm{sym}}$, coherent bath overlap ($\gamma > 0$) breaks $\mathcal{P}/\mathcal{CP}$ and freezes in a permanent topological winding $\langle N_{\mathrm{CS}}(\infty) \rangle > 0$ via Bloch dephasing.
2. **$1/\sqrt{p}$ Weak-Bath Amplification:** In the weak bath-coupling regime ($p \ll 1$), the frozen asymptotic asymmetry amplifies as $1/\sqrt{p}$ (verified in both discrete CPTP steps and continuous-time Lindblad evolution).

## Open `first_unjustified_step` (Queued for Wave 1A & Gate 3)
1. **Microscopic Gauge Survival (Wave 1A):** Does partial radiative escape ($\gamma > 0$) across $\theta = \pi$ inside the *microscopic* 1+1D Schwinger Hamiltonian ($N=6, 8$ staggered fermions) actually freeze in net chiral charge $\langle Q_5(\infty) \rangle \neq 0$ from a $CP$-symmetric state, and does the $1/\sqrt{p}$ scaling survive microscopic gauge dynamics?
2. **Blind-Critic Parity Audit (Gate 3):** Verify whether $c_1[S_+ - S_-, \rho]$ is a genuine dissipative/interference parity breaking or hides an effective anti-Hermitian/Hamiltonian $CP$-odd phase shift in the Kraus representation.
