---
title: "W1A: Microscopic Schwinger Ratchet Kill & Gapless-vs-Gapped Dichotomy"
date: 2026-12-11
type: synthesis
status: audited
inspired_by: "@WhatMatMeans"
tags:
  - kind/synthesis
  - status/audited
  - topic/setspace
  - topic/lakatos-kill
  - topic/baryogenesis
  - topic/gauge-theory
---

# W1A: Microscopic Schwinger Ratchet Kill & Gapless-vs-Gapped Dichotomy

> **Provenance (Hard Rule #0):** Originating from the Setspace schematic by **`@WhatMatMeans`** ($n = 2N_{\mathrm{CS}}$, $\Delta d = 1 - \Delta n \ge 0$). Hub: [[Setspace_WhatMatMeans_Hub]]. Refines/kills [[W0_Interference_Baryogenesis_Quantum_Ratchet]].

## Verdict & Lakatos Classification
- **Epistemic Verdict:** `KILLED` (inside gapped/confined microscopic 1+1D lattice Schwinger gauge dynamics) with a sharp **Gapless-vs-Gapped Survival Corridor**.
- **Lakatos Autopsy Type:** `TYPE_II` / `TYPE_III` (Boundary/Confinement & Unitality Refutation).

## Exact Microscopic Findings (`wave1a_microscopic_schwinger_ratchet.py`)
1. **OBC Boundary-Parity Artifact Caught:** In open-BC $Q_{\mathrm{tot}}=0$ staggered Schwinger ($N=6, 8$), staggered boundary charges $q_0 \in \{0, +1\}$ explicitly break electric-flux parity ($\langle E(\pi) \rangle \approx -0.34$). Switching to exact CP-closed PBC ($N=6, D=98$ and $N=8, D=187$) yields exact CP symmetry (`err <= 4.4e-16`) and all 3 controls (C1 $\gamma=0$, C2 symmetric $\Delta d_+=\Delta d_-$, C3 $p=0$) vanish to `< 1.5e-14`.
2. **Kill 1 — Zero Permanent Freeze-In:** Because $\mathcal{E}_{\gamma, p}$ is strictly unital ($\mathcal{E}(I)=I$, err $\le 3.3\times 10^{-16}$) and the coupled Schwinger superoperator is primitive ($|\lambda_2| < 1$, verified exact at $D=20$ and via purity $\to 1/D$ at $N=6,8$), the unique steady state is $\rho_\infty = I/D$, forcing $\langle E(\infty) \rangle = \langle Q_5(\infty) \rangle = 0$.
3. **Kill 2 — $1/\sqrt{p}$ Scaling Flips Sign to $\propto \sqrt{p}$:** In CP-closed PBC $N=6, 8$ ($m/g=0.25$, $\mathrm{gap}(\pi) = 0.1068, 0.0744$), weak-coupling peak asymmetry fits $|\text{peak}| \propto p^{-\alpha}$ with $\alpha \approx -0.40$ to $-0.42$ ($R^2 = 0.991$–$0.995$), i.e. scaling as $\sim \sqrt{p}$ rather than $1/\sqrt{p}$.
4. **Coherent Lamb-Shift Identification (Confirmed Independently by [[W1B_Z_Graded_Isometric_Dilation_Parent_Def]]):** Decomposing the local Lindbladian shows $c_1[S_+ - S_-, \rho] = -i[H_{\mathrm{LS}}, \rho]$ is a purely unitary Lamb-shift Hamiltonian $H_{\mathrm{LS}} = i c_1(S_+ - S_-)$. In a gapped gauge theory, $H_{\mathrm{LS}}$ perturbatively polarizes the ground state by $O(c_1 / \Delta E) \propto \sqrt{p}$; running `Pure-H_LS` with zero dissipation produces *larger* peak asymmetry (`0.358` vs `0.150` at $p=0.2$).

## Vacuous-Dual Check & Survival Corridor (Gate 4)
- **Gapless-vs-Gapped Dichotomy:** The Wave 0 $1/\sqrt{p}$ amplification holds **only** as a *transient* pre-thermalized drift on a gapless/deconfined translation-invariant $\mathbb{Z}$-mode where drift velocity $v \sim c_1 \sim \sqrt{p}$ integrates over dephasing time $\tau_{\mathrm{deph}} \sim 1/p$ ($\Delta N_{\mathrm{CS}} \sim v \tau_{\mathrm{deph}} \sim 1/\sqrt{p}$). Any finite confinement gap $\Delta E > 0$ or finite-volume unital heating kills both permanent freeze-in and $1/\sqrt{p}$ scaling, collapsing the effect to transient $O(\sqrt{p}/\Delta E)$ Lamb-shift polarization.
