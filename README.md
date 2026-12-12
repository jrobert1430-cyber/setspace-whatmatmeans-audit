# Setspace (`@WhatMatMeans`) — Verified Formal, QPU & Lattice-QFT Companion Bundle

> **Attribution & Provenance (Hard Rule #0):** This research bundle investigates, formalizes, and stress-tests the *"Setspace extension of the Standard Model"* schematic created by **`@WhatMatMeans`** ($n = 2N_{\mathrm{CS}}$, $x_\mu = (n_\mu, d_\mu)$, $\mu = n_\mu + d_\mu - 1$, ancillary $2^d$ Hilbert-space register). Every script, Lean proof, circuit, and report in this bundle credits **`@WhatMatMeans`** as the originator of the Setspace framework.

### Originating Schematic (`@WhatMatMeans`)

<p align="center">
  <img src="docs/assets/setspace_standard_model_extension.jpg" alt="Setspace extension of the Standard Model schematic by @WhatMatMeans" width="680">
</p>
<p align="center"><em>Original "Setspace extension of the Standard Model" schematic by <code>@WhatMatMeans</code> that initiated this audit.</em></p>

---

## Register A — Plain-English Executive Summary

We subjected the Setspace schematic to a three-phase epistemic audit (prior-art screening, blind-critic failure-mode testing, exact numerical simulation, and machine-checked Lean 4.36 formalization). Three concrete pillars survived every stress test, while several tempting overclaims were cleanly falsified and documented so nobody wastes time retrying them:

1. **Machine-Checked Mathematics (`lean/W1B_ZGradedDilation_v2.lean`):**
   - The core Setspace kinematics formalizes as a **$\mathbb{Z}$-graded isometric dilation** with affine-monotone ancilla register.
   - **57 / 57 theorems** are machine-verified by the Lean 4.36 kernel (`0` errors, `0` `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only, `42.9s` compile), covering `(G2)` gauge-covariant intertwining, **Corollary 1** (Page–Wootters relational clock invariant), **Corollary 2** (Boundary Crooks fluctuation relation & Petz-dual reciprocity), **Corollary 3 Regime B** (exact 2D Decoherence-Free Subspace & lattice quantization iff), and **mixed-state Petz recovery fidelity** ($F = 1$ on the DFS subalgebra).
2. **Near-Term Quantum Hardware Protocol (`qpu/`):**
   - The Page–Wootters clock invariant (`M = 1..4` mid-circuit measurement & reset cycles, `N_shots = 4096`) survives a full realistic hardware noise stack (**Depolarizing + $T_1/T_2$ + ZZ crosstalk + $\pm 2\%$ over-rotation + asymmetric $T_1$ readout + 3-level qutrit $|2\rangle$ leakage + explicit heavy-hex SWAP routing**):
     - **Quantinuum H2-1 (All-to-All, 0 SWAPs):** Clears the $5\sigma$ Gate 0D threshold across all `M = 1..4` (`SNR_LA = 71.2 -> 22.3σ`, `0.73%` leakage).
     - **IBM Heron Heavy-Hex (Explicit SWAP-Routed):** Optimal degree-3 hub placement (`3` SWAPs/cycle, `135` native CZs at `M=4`) is mandatory (naive linear layout fails by `M=2`); with hub placement at $L_1 = 10^{-3}$, Heron clears $5\sigma$ through `M = 3` (`5.10σ`, boosted to `7.95σ` / `6.55σ` at `M=4` with Full-LRU). Elevated $L_1 = 3\times 10^{-3}$ requires heralded erasure (`5.62σ`).
   - **Real Hardware Execution Completed (`qpu/heron_real_hardware_results.json`, `docs/P3_3B_IBM_Heron_Real_Hardware_Report.md`):** Executed `28,672` shots (`7` circuits $\times$ `4,096`) on real 156-qubit **IBM Heron r2 (`ibm_fez`)** (Job ID `dcea25l97ukc738s8ig0`, `14.82s`, \$0 Open Plan). Measured asymmetric readout `P(0|1) = 1.83%` vs `P(1|0) = 1.09%`. `hub_setspace` clears Gate 0D across `M=1..3` (`73.2σ -> 30.2σ -> 18.8σ` M3 `a_any`; `15.7σ` `a_last` at `M=3`), `hub_null_c1_M3` collapses to `+0.46σ` (`NULL PASS`), and `hub_setspace_M3` (`100` CZs) outperforms `linear_setspace_M3` (`136` CZs) by **`3.31×` contrast / `3.21×` SNR** (`18.8σ` vs `5.85σ`).
   - Dry-run OpenQASM 3.0 submission pack (`submit_to_cloud = False`) and live Qiskit 2.x SamplerV2 runner (`qpu/run_ibm_heron_open_plan.py`) are included.
3. **1+1D Two-Flavor Schwinger Lattice QFT (`schwinger/`):**
   - SymPy-verified two-flavor Abelian bosonization in the $(\phi_+, \phi_-)$ basis proves $\mu_2 = \sqrt{2}\,\mu_1$, $\partial \mathcal{H}_E/\partial\theta_- \equiv 0$, and zero linear force on the electric field under pure isovector drive ($\theta_u = -\theta_d$), explaining the $>2.1\times$ electric-energy-per-pair screening observed through $N=20$ (`el/pair = 0.67–0.69` vs `~1.51` in $N_f=1$).
   - Fixed-volume $a \to 0$ continuum scaling ($L_{\mathrm{phys}} = 4.0, a \in \{1.0, 0.5, 0.25\}, \chi \le 256$, `trunc = 1.71e-9`, `chi=128->256` drift `0.14%`) shows the screening ratio **strengthens monotonically** as $a \to 0$ (`1.034 -> 1.148 -> 1.276`, Richardson `1.318` vs $N_f=1$; `1.107 -> 1.428`, Richardson `1.506` vs $N_f=2$ isoscalar).

### Falsified Claims (Documented Dead Ends)
- Cosmological-constant suppression via $2^{-d}$ (`KILLED` by Weinberg 1989 circularity + $10^{120}\times$ exponent overshoot).
- $1/\sqrt{p}$ ratchet scaling or permanent freeze-in in finite-volume 1+1D Schwinger (Markovian, $k \le 2$ non-Markovian, and $m/g \to 0$ chiral limit all `KILLED` by unitality and finite-size/Schwinger gap).
- Setspace-specific Maxwell-demon bounds beyond $d\ln 2$ (reduces to Sagawa–Ueda / Strasberg).
- 4D $SU(2)_L$ electroweak lift and $N=8$ strong-drive scar revivals (`KILLED` as finite-size Poincaré recurrence).

---

## Register B — Contents & Reproduction Commands

| Directory | Files | Verification Command |
| :--- | :--- | :--- |
| `lean/` | `W1B_ZGradedDilation_v2.lean` (57 thms), `W1B_ZGradedDilation.lean` (Phase 2 baseline, 15 thms), `AUDIT.md` | `lake env lean lean/W1B_ZGradedDilation_v2.lean` (Lean 4.36 + Mathlib) |
| `qpu/` | `p3_3a_qpu_heron_leakage_stress.py`, `p3_3a_hardware_submission_pack.py`, `p3_3a_heron_routed_M3.qasm`, `p3_3a_results.json`, `p3_3a_summary.md`, `p2_2a_*` | `python3 qpu/p3_3a_hardware_submission_pack.py` (`submit_to_cloud=False`) |
| `schwinger/` | `p2_2b_mps_nf2_isovector_scaling.py`, `p3_1_bosonization_and_continuum.py`, `p3_1_results.json`, `p3_1_summary.md`, `p2_2b_*.json` | `python3 schwinger/p3_1_bosonization_and_continuum.py` |
| `falsifications/` | `p2_1a_nonmarkovian_tape_schwinger.py`, `p2_1b_nonunital_feedback_schwinger.py`, `p2_1c_intensive_horizon_audit.py` | `python3 falsifications/p2_1c_intensive_horizon_audit.py` |
| `docs/` | Full Wave 0–3 + Phase 2–3 research hub, Two-Register brief (`P2_4A`), audited technical reports, and originating schematic (`docs/assets/setspace_standard_model_extension.jpg`) | Complete reproducible audit trail crediting `@WhatMatMeans` |

*Note: All scripts run locally (`frontier_calls == 0`) with zero external cloud or QPU spend.*
