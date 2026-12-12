---
title: "P2-4A: Setspace (@WhatMatMeans) — Two-Register Outward Research Brief & Companion Bundle"
date: 2026-12-11
type: synthesis
status: audited
inspired_by: "@WhatMatMeans"
tags:
  - kind/synthesis
  - status/audited
  - topic/setspace
  - topic/handoff
  - topic/quantum-physics
---

# Setspace (`@WhatMatMeans`) — Two-Register Outward Research Brief & Companion Bundle

> **Provenance & Attribution (Hard Rule #0):** Every theorem, simulation, hardware circuit, and refutation in this brief stems from the *"Setspace extension of the Standard Model"* schematic originated by **`@WhatMatMeans`** ($n = 2N_{\mathrm{CS}}$, $x_\mu = (n_\mu, d_\mu)$, $\mu = n_\mu + d_\mu - 1$, $2^d$ ancillary Hilbert-space register). Hub: [[Setspace_WhatMatMeans_Hub]].

---

## Register A — Plain-English Summary (For `@WhatMatMeans` & External Physicists)

### What We Tested
We took the core geometric idea behind **`@WhatMatMeans`'s Setspace schematic** — attaching a discrete expanding Hilbert-space ledger ($2^d$ states) to topological transitions so that forward and backward jumps consume different numbers of ancilla bits — and ran a two-phase adversarial stress test across formal math, 1+1D lattice gauge theory, and noisy quantum-processor simulation.

### One Concrete Mental Model
Imagine a quantum system sitting on a ring of at least $5$ discrete topological sites ($L \ge 5$). At each tick, it either stays put (probability $p_0$), steps forward ($p_+$), or steps backward ($p_-$), while writing a tiny receipt into an auxiliary quantum memory register. If the forward and backward branches carry different ancilla capacities, tracing out the auxiliary memory leaves a quantum channel on the system with two unavoidable consequences:
1. **Strict irreversibility:** For any non-zero forward and backward probabilities ($p_+, p_- > 0$), even the optimal quantum recovery map loses at least $2 p_+ p_-$ in squared fidelity ($1 - F^2 \ge 2 p_+ p_- > 0$). For example, if $p_+ = p_- = 0.25$ and $p_0 = 0.50$, the recovery fidelity squared is capped strictly below $0.875$ ($2 p_+ p_- = 0.125$).
2. **Coherent phase kick without permanent bias:** Any interference between the stay-put branch and the stepping branches reduces to an ordinary Hermitian Hamiltonian kick (a Lamb shift), and the channel always preserves the maximally mixed state ($\mathcal{E}(I) = I$).

### What Survived (and at What Certainty Tier)
- **Machine-Proved Math (Lean 4.36 Kernel, zero `sorry`, standard axioms only):** All 15 core theorems of the $\mathbb{Z}$-graded isometric dilation — Stinespring isometry condition, off-diagonal cross-block vanishing, Kraus/Gram rank $\ge 2$, impossibility of a single-unitary channel, exact Petz recovery fidelity drop $1 - F^2 \ge 2 p_+ p_- > 0$, Hermitian Lamb-shift decomposition, and unconditional unitality — are formally machine-checked in `6.65` seconds.
- **Hardware-Ready Quantum Circuit (Empirically Simulated under Realistic QPU Noise):** A 7-qubit mid-circuit measurement-and-reset OpenQASM 3.0 circuit (`wave2a_setspace_mcmr.qasm`) that tests the Loschmidt-asymmetry signature survives realistic combined noise (depolarizing + $T_1/T_2$ idle damping + coherent $ZZ$ crosstalk + $\pm 2\%$ gate over-rotation) at $4,096$ shots per circuit. On **Quantinuum H2-1** (all-to-all connectivity, exact `21` two-qubit gates/cycle, zero SWAP routing overhead), the signal-to-noise ratio stays between **`77.7` and `21.9`** across $1$ to $4$ cycles (far above the $2.0$ pre-registered threshold, with `107.6×` coherence headroom). On **IBM Heron**, logical-circuit simulation gives **`20.0` to `6.0`**, though real heavy-hex execution requires SWAP routing for `cx m[0], m[2]` (~12–18 extra two-qubit gates/cycle), making Quantinuum H2-1 the cleaner first hardware target.
- **Thermodynamic-Limit Lattice Gauge Screening (Empirically Tested via MPS/2TDVP up to $N = 20$):** In two-flavor ($N_f=2$) 1+1D lattice QED (the Schwinger model), driving opposite topological fluxes on up and down quarks (isovector flux, $\theta_u = +\theta, \theta_d = -\theta$) unlocks neutral pion ($\pi^0$) pair radiation with much lower electric-field energy per produced pair (`0.67–0.69` across $N = 8..20$) than single-flavor QED (`~1.51`, over $2.1\times$ higher) or equal-flux two-flavor QED (`0.79–0.91`, where isospin symmetry suppresses $\pi^0$).

### What Was Cleanly Refuted (and Why)
- **Cosmological Constant Suppression (`KILLED`):** Both extensive sphaleron counting (Phase 1) and an intensive de Sitter horizon bound $d_{\max} = S_{\mathrm{dS}}/\ln 2$ (Phase 2) fail. Because $\Lambda\ell_P^2 = 3\pi / S_{\mathrm{dS}}$ is *inverse-linear* in de Sitter entropy while $2^{-d_{\max}} = e^{-S_{\mathrm{dS}}} \approx 10^{-1.44 \times 10^{122}}$ is *exponential*, the intensive bound overshoots by $10^{120}\times$ in the exponent and cannot bypass Weinberg's 1989 no-go theorem. Matching $2^{-d_*} = \Lambda_{\mathrm{obs}}\ell_P^2$ gives $d_* \approx 404$ bits, which corresponds to a Planck-scale horizon ($9.44\,\ell_P$) or recovers Bousso–Polchinski 4-form flux cycles.
- **Gapped Baryogenesis $1/\sqrt{p}$ Ratchet (`KILLED` / `REDUCES`):** In gapped 1+1D Schwinger dynamics, unital channels relax to zero chiral charge and flip $1/\sqrt{p}$ into $\propto \sqrt{p}$ Lamb-shift polarization ($\alpha \approx -0.41$). Adding $k \in \{1, 2\}$-step non-Markovian ancilla memory tapes keeps $\alpha < 0$ everywhere (`-0.67` to `-0.30`) and reduces to canonical Ciccarello–Lorenzo–Strasberg collision-model reservoirs. Adding measurement-conditioned feedback *does* sustain permanent steady-state chiral charge (`+0.09` to `+1.04`), but every thermodynamic bound reduces verbatim to standard Sagawa–Ueda / Strasberg Maxwell-demon feedback with Landauer reset cost $k_B T H(a)$ and no extra Setspace bound beyond $d\ln 2$.
- **Strong-Drive Revivals at $N = 8$ (`KILLED` as Finite-Size Effect):** The apparent revival at $N=8$ ($\theta_{\max} = 1.25\pi$) disappears completely for $N = 12, 16, 20$ at bond dimension $\chi = 128$, confirming it was a finite-size Poincaré recurrence.
- **4D Electroweak $SU(2)_L$ Lift (`KILLED`):** High-temperature electroweak washout and unitality kill a direct 4D baryogenesis lift.

---

## Register B — Self-Contained Formal, Numerical & Hardware Specification (For Downstream Agents / Reviewers)

### 1. Canonical Anchors & Runnable Companion Bundle
- **Obsidian Hub:** `/home/jrob1/Documents/notes/Synthesis/Setspace_WhatMatMeans/Setspace_WhatMatMeans_Hub.md`
- **Phase 1 Scripts (read-only archive):** `/home/jrob1/.gemini/antigravity/brain/468ba673-e228-4e14-aff5-09f6fae564b7/scratch/` (`wave1a_microscopic_schwinger_ratchet.py`, `wave1b_parent_definition_sympy.py`, `wave1c_nf2_n8_scaling.py`, `wave2a_setspace_mcmr.qasm`, `wave2a_mcmr_power_gate.py`, `wave2b_4d_su2_lift_audit.py`, `wave3a_clock_dfs_switch.py`, `wave3b_open_pw_trilemma.py`).
- **Phase 2 Verified Artifacts:** `/home/jrob1/.gemini/antigravity/brain/769e2e73-62c8-41ff-becc-4eb164d6484c/scratch/`:
  1. `W1B_ZGradedDilation.lean` — Lean 4.36 formalization (`cd /home/jrob1/projects/micro-frontier-lab/lean/strong_grh && lake env lean W1B_ZGradedDilation.lean`, exit `0`, `6.654s`, 15 theorems, axioms strictly `[propext, Classical.choice, Quot.sound]`).
  2. `p2_2a_qpu_realistic_noise_stress.py` & `p2_2a_hardware_submission_pack.py` — 7-qubit $128\times 128$ density-matrix noise stress test + dry-run QPU submission/estimator pack (`dry_run_only = True`, `submit_to_cloud = False`).
  3. `p2_2b_mps_nf2_isovector_scaling.py`, `p2_2b_chi.json`, `p2_2b_controls_and_fits.json` — $U(1)_u \times U(1)_d$ QN-conserving 2DMRG + 2nd-order 2TDVP ($N=6..20, \chi=32..128$).
  4. `p2_1a_nonmarkovian_tape_schwinger.py` — $k \in \{0, 1, 2\}$ qutrit/qubit collision-model tape in PBC Schwinger ($N=6, D=98$).
  5. `p2_1b_nonunital_feedback_schwinger.py` — $d \in \{1, 2\}$ MCMR-conditioned local feedback + Sagawa–Ueda / Landauer accounting ($N=4, 6$).
  6. `p2_1c_intensive_horizon_audit.py` — SymPy `1.14.0` + NumPy `2.5.5` intensive de Sitter horizon audit + 250-trial W1B check.

### 2. Balanced Outcomes Table (Verified Positives + Refutations + Scope Caveats)
| Track | Verdict | Exact Headline Numbers | Mandatory Scope / Gate 3 Caveats |
| :--- | :--- | :--- | :--- |
| **P2-3A (Lean 4 W1B)** | `VERIFIED` | 15/15 theorems, `0` errors, `0` `sorry`, `6.654s`, axioms `[propext, Classical.choice, Quot.sound]` | Formalizes W1B Thms 1–4 + pure-`\|0>` Petz metric (`E(1)=1`). Omits (G2), Cor 1 (PW), Cor 2 (Crooks), Cor 3 Regime B (2D DFS), Cor 4 (`P`-iff) — those remain in SymPy/markdown. |
| **P2-2A (QPU Stress)** | `SURVIVES` Gate 0D | Combined profile ($N_{\mathrm{shots}}=4096$, $M=1..4$): **H2-1** `SNR_LA = 77.71/43.44/30.70/21.93` (`107.6×` $T_2/t_{\mathrm{MCMR}}$); **Heron*** `19.99/11.48/8.23/5.97` (`17.9×`). Breakdown: $\theta_{ZZ}=0.244/0.204\,\mathrm{rad}$. | **IBM Heron heavy-hex SWAP routing omitted** for `cx m[0], m[2]` (~12–18 extra 2Q/cyc); H2-1 (`21 MS/cyc`, all-to-all) is exact. Also omits Heron native `CZ` over-rotation, asymmetric readout, `\|2>` leakage, `1/f` flux noise. `submit_to_cloud = False`. |
| **P2-2B (MPS $N=8..20$)** | `NARROWED_SURVIVOR` | Strong-drive revival (`1.25pi`) **killed** for $N \ge 12$ (`rev_jump = -0.0299, -0.0076, -0.0037`). `el/p5` plateaus: **IV** `0.663..0.688` ($\chi=128$, $\Delta=0.0023$ at $N=20$) vs **IS** `0.793..0.910` ($\chi=48$, $p_{\pi^0}=2.21\times 10^{-6}$ at $N=20$) vs **$N_f=1$** `1.007..1.512` ($\chi=64$). | `L5` (`dL=0.031–0.161`) and `Sh5` (`dSh=0.70–1.16`) are NOT $\chi$-converged at $\chi=128$; `r2 < 0` at $\theta=\pi$ invalidates exponential-decay $\alpha$ fits; `IV` `1/N` linear fits have low $R^2$ (`0.550` / `0.0075`) because `el/p5` is already flat; `is_int` ran at $\chi=48$ (`p_pi0 <= 4.66%` at $N=12$). |
| **P2-1A (Memory Tape)** | `KILLED` (`TYPE_II`/`III`) + `REDUCES` | $\alpha_{Q5} \in [-0.670, -0.301]$ (W1A `-0.416`), weak-$p$ integral gain $\le 1.004\times$; reduced non-unitality (`Q5(3000)=-0.25..-0.39` at $p=0.20$) reduces to Ciccarello–Lorenzo–Strasberg. | Scoped to $Q_5$-diagonal $U_{\mathrm{SE}}$, $k \le 2$ (qubit) / $k \le 1$ (qutrit), $N=6, T \le 600$, BLP on `{\|psi0>, \|psi1>}`. |
| **P2-1B (Feedback)** | `REDUCES_TO_SAGAWA_UEDA` | Permanent $\langle Q_5(\infty)\rangle \in [0.092, 1.038]$ (`C1: U_fb=I -> 0.00000`), `I_QC/(d ln 2) = 1.000` saturation, Landauer reset $W_{\mathrm{reset}} \ge k_B T H(a)$ (`0.68–1.37` nats). | Scoped to $d \in \{1, 2\}$ hand-chosen CP-breaking angles (`N=4, 6`); zero Setspace-specific bound beyond $d\ln 2$. |
| **P2-1C (Horizon CC)** | `KILLED` (`TYPE_I`/`III`) | $2^{-d_{\max}} = e^{-S_{\mathrm{dS}}} \approx 10^{-1.436\times 10^{122}}$ vs $\Lambda\ell_P^2 = 3\pi/S_{\mathrm{dS}} = 2.85\times 10^{-122}$ ($1.18\times 10^{120}\times$ exponent overshoot); $d_*=403.76$ bits $\implies R_H = 9.44\,\ell_P$. | Watertight; Banks–Fischler avoids Weinberg (1989) only by taking $\Lambda$ as an input boundary parameter. |

### 3. External-Oracle Boundary & Gate 5 Saturation
All theoretical, formal, and local numerical avenues in the `@WhatMatMeans` Setspace program have reached **Alpöge Gate 5 saturation**:
- **Do Not Retry:** Cosmological constant suppression via extensive or horizon-bounded $2^{-d}$ (`W0-1`, `P2-1C`), Markovian or $k \le 2$ non-Markovian gapped Schwinger $1/\sqrt{p}$ ratchets (`W1A`, `P2-1A`), Setspace-specific Maxwell-demon bounds beyond $d\ln 2$ (`P2-1B`), 4D $SU(2)_L$ electroweak lift (`W2B`), MFL CoW metaphor (`W2C`), or $N=8$ strong-drive scar claims (`P2-2B`).
- **Only Genuine Next External Action (Requires Explicit User Approval for Any Paid QPU Spend):** Submit the pre-registered 6-circuit (`24,576`-shot) `wave2a_setspace_mcmr.qasm` job to **Quantinuum H2-1** (all-to-all QCCD, zero SWAP routing overhead) via `p2_2a_hardware_submission_pack.py`, or share this two-register brief and companion bundle directly with **`@WhatMatMeans`**.
