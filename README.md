# Setspace (`@WhatMatMeans`) — Verified Formal, QPU & Lattice-QFT Companion Bundle

[![Live Report](https://img.shields.io/badge/Live_Report-GitHub_Pages-38bdf8?style=flat-square&logo=github)](https://jrobert1430-cyber.github.io/setspace-whatmatmeans-audit/)
[![Lean 4.36](https://img.shields.io/badge/Lean_4.36-57%2F57_Theorems_(0_sorry)-a78bfa?style=flat-square)](lean/W1B_ZGradedDilation_v2.lean)
[![IBM Heron r2](https://img.shields.io/badge/ibm__fez-18.8%CF%83_at_M%3D3-4ade80?style=flat-square)](docs/P3_3B_IBM_Heron_Real_Hardware_Report.md)
[![Preprint PDF](https://img.shields.io/badge/Preprint-5--Page_PDF-94a3b8?style=flat-square)](paper/setspace_audit_preprint.pdf)

> **Attribution & Provenance (Hard Rule #0):** This research bundle investigates, formalizes, and stress-tests the *"Setspace extension of the Standard Model"* schematic created by **`@WhatMatMeans`** ($n = 2N_{\mathrm{CS}}$, $x_\mu = (n_\mu, d_\mu)$, $\mu = n_\mu + d_\mu - 1$, ancillary $2^d$ Hilbert-space register). Every script, Lean proof, circuit, and report in this bundle credits **`@WhatMatMeans`** as the originator of the Setspace framework.

> [!IMPORTANT]
> **Plain-English Bottom Line:** A four-phase adversarial audit separates the Setspace schematic's falsified extrapolations (cosmological-constant $2^{-d}$ scaling, 4D $SU(2)_L$ electroweak lifts, and finite-volume $1/\sqrt{p}$ Schwinger ratchets) from **three concrete, verified pillars**: (1) **57 / 57 machine-checked Lean 4.36 theorems** (`0` `sorry`, standard axioms only) for its $\mathbb{Z}$-graded isometric dilation parent structure (`W1B`); (2) **28,672 shots on real 156-qubit IBM Heron r2 (`ibm_fez`)** clearing Gate 0D (`> 5σ`) across `M = 1..3` MCMR cycles (`18.8σ` `a_any` / `15.7σ` `a_last` at `M = 3`, null control `+0.46σ`, degree-3 hub `3.21×` SNR over linear routing); and (3) **strengthening $a \to 0$ continuum flux screening** in 1+1D two-flavor ($N_f = 2$) Schwinger lattice QFT (`R = 1.318×` vs $N_f = 1$, `1.506×` vs $N_f = 2$ isoscalar).

![Setspace Four-Phase Audit Overview](figures/overview.svg)

### Originating Schematic (`@WhatMatMeans`)

![Setspace extension of the Standard Model schematic by @WhatMatMeans](docs/assets/setspace_standard_model_extension.jpg)

*Original "Setspace extension of the Standard Model" schematic by `@WhatMatMeans` that initiated this audit.*

---

## Register A — Plain-English Executive Summary

We subjected the Setspace schematic to a four-phase epistemic audit (six-venue prior-art screening, blind-critic failure-mode testing, exact numerical simulation, 156-qubit QPU execution, and machine-checked Lean 4.36 formalization). Three concrete pillars survived every stress test, while several tempting overclaims were cleanly falsified and documented so nobody wastes time retrying them:

1. **Machine-Checked Mathematics (`lean/W1B_ZGradedDilation_v2.lean`):**
   - The core Setspace kinematics formalizes as a **Z-graded isometric dilation** ($\mathbb{Z}$-graded `W1B`) with affine-monotone ancilla register.
   - **57 / 57 theorems** are machine-verified by the Lean 4.36 kernel (`0` errors, `0` `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only, `42.9s` compile), covering `(G2)` gauge-covariant intertwining, **Corollary 1** (Page–Wootters relational clock invariant), **Corollary 2** (Boundary Crooks fluctuation relation & Petz-dual reciprocity), **Corollary 3 Regime B** (exact 2D Decoherence-Free Subspace & lattice quantization iff), and **mixed-state Petz recovery fidelity** ($F = 1$ on the DFS subalgebra).
2. **Near-Term Quantum Hardware Protocol (`qpu/`):**
   - The Page–Wootters clock invariant (`M = 1..4` mid-circuit measurement & reset cycles, `N_shots = 4096`) survives a full realistic hardware noise stack (Depolarizing + $T_1/T_2$ + ZZ crosstalk + $\pm 2\%$ over-rotation + asymmetric $T_1$ readout + 3-level qutrit $|2\rangle$ leakage + explicit heavy-hex SWAP routing):
     - **Quantinuum H2-1 (All-to-All, 0 SWAPs):** Clears the $5\sigma$ Gate 0D threshold across all `M = 1..4` (`SNR_LA = 71.2 -> 22.3σ`, `0.73%` leakage).
     - **IBM Heron Heavy-Hex (Explicit SWAP-Routed):** Optimal degree-3 hub placement (`3` SWAPs/cycle, `135` native CZs at `M=4`) is mandatory (naive linear layout fails by `M=2`); with hub placement at $L_1 = 10^{-3}$, Heron clears $5\sigma$ through `M = 3` (`5.10σ`, boosted to `7.95σ` / `6.55σ` at `M=4` with Full-LRU). Elevated $L_1 = 3\times 10^{-3}$ requires heralded erasure (`5.62σ`).
   - **Real Hardware Execution Completed (`qpu/heron_real_hardware_results.json`, `docs/P3_3B_IBM_Heron_Real_Hardware_Report.md`):** Executed `28,672` shots (`7` circuits × `4,096`) on real 156-qubit **IBM Heron r2 (`ibm_fez`)** (Job ID `dcea25l97ukc738s8ig0`, `14.82s`, \$0 Open Plan). Measured asymmetric readout `P(0|1) = 1.83%` vs `P(1|0) = 1.09%`. `hub_setspace` clears Gate 0D across `M=1..3` (`73.2σ -> 30.2σ -> 18.8σ` M3 `a_any`; `15.7σ` `a_last` at `M=3`), `hub_null_c1_M3` collapses to `+0.46σ` (`NULL PASS`), and `hub_setspace_M3` (`100` CZs) outperforms `linear_setspace_M3` (`136` CZs) by **`3.31×` contrast / `3.21×` SNR** (`18.8σ` vs `5.85σ`).
   - Dry-run OpenQASM 3.0 submission pack (`submit_to_cloud = False`), live Qiskit 2.x SamplerV2 runner (`qpu/run_ibm_heron_open_plan.py`), and Phase 4 mitigation sweep (`qpu/run_ibm_heron_phase4_sweep.py`, `M = 3, 4, 5` with `XY4` DD + Pauli gate twirling) are included.
3. **1+1D Two-Flavor Schwinger Lattice QFT (`schwinger/`):**
   - SymPy-verified two-flavor Abelian bosonization in the $(\phi_+, \phi_-)$ basis proves $\mu_2 = \sqrt{2}\,\mu_1$, $\partial \mathcal{H}_E/\partial\theta_- \equiv 0$, and zero linear force on the electric field under pure isovector drive ($\theta_u = -\theta_d$), explaining the `>2.1×` electric-energy-per-pair screening observed through $N=20$ (`el/pair = 0.67–0.69` vs `~1.51` in $N_f=1$).
   - Fixed-volume $a \to 0$ continuum scaling ($L_{\mathrm{phys}} = 4.0$, $a \in \{1.0, 0.5, 0.25\}$, $\chi \le 256$, `trunc = 1.71e-9`, `chi=128->256` drift `0.14%`) shows the screening ratio **strengthens monotonically** as $a \to 0$ (`1.034 -> 1.148 -> 1.276`, Richardson `1.318` vs $N_f=1$; `1.107 -> 1.428`, Richardson `1.506` vs $N_f=2$ isoscalar).
   - Phase 4 multi-cycle adiabatic continuum scaling (`schwinger/p4_2_adiabatic_continuum_and_chiral_scaling.py`, $L_{\mathrm{phys}} = 4, 6$, $T_{\mathrm{cycle}} = 8.0$, $M = 1, 2$, $N \le 24$) confirms gapped isoscalar sectors return elastically (`|dNp| <= 0.09`) while `Nf=2 IV` radiates real pairs (`dNp = +0.490 -> +0.735`) with `el/pair` dropping `0.7675 -> 0.4008 -> 0.2775` (Richardson `0.2364` at `M=1`; `0.3018` at `M=2`).

### Falsified Claims (Documented Dead Ends)
- Cosmological-constant suppression via $2^{-d}$ (`KILLED` by Weinberg 1989 circularity + $10^{120}\times$ exponent overshoot).
- $1/\sqrt{p}$ ratchet scaling or permanent freeze-in in finite-volume 1+1D Schwinger (Markovian, $k \le 2$ non-Markovian, and $m/g \to 0$ chiral limit all `KILLED` by unitality and finite-size/Schwinger gap $\Delta_{\mathrm{FS}} \ge 0.265 > 0$ across both $N \bmod 4$ staggered congruence classes).
- Setspace-specific Maxwell-demon bounds beyond $d\ln 2$ (reduces to Sagawa–Ueda / Strasberg with $I_{\mathrm{QC}}/(d\ln 2) = 1.000$).
- 4D $SU(2)_L$ electroweak lift and $N=8$ strong-drive scar revivals (`KILLED` as finite-size Poincaré recurrence).

---

## Register B — Contents & Reproduction Commands

| Directory | Files | Verification Command |
| :--- | :--- | :--- |
| `lean/` | `W1B_ZGradedDilation_v2.lean` (57 thms), `W1B_ZGradedDilation.lean` (Phase 2 baseline, 15 thms), `AUDIT.md` | `lake env lean lean/W1B_ZGradedDilation_v2.lean` (Lean 4.36 + Mathlib) |
| `qpu/` | `p3_3a_qpu_heron_leakage_stress.py`, `p3_3a_hardware_submission_pack.py`, `p3_3a_heron_routed_M3.qasm`, `p3_3a_results.json`, `p3_3a_summary.md`, `heron_real_hardware_results.json`, `run_ibm_heron_open_plan.py`, `run_ibm_heron_phase4_sweep.py`, `p2_2a_*` | `python3 qpu/p3_3a_hardware_submission_pack.py` (`submit_to_cloud=False`) & `python3 qpu/run_ibm_heron_phase4_sweep.py --dry-run` |
| `schwinger/` | `p2_2b_mps_nf2_isovector_scaling.py`, `p3_1_bosonization_and_continuum.py`, `p3_1_results.json`, `p3_1_summary.md`, `p4_2_adiabatic_continuum_and_chiral_scaling.py`, `p4_2_results.json`, `p2_2b_*.json` | `python3 schwinger/p3_1_bosonization_and_continuum.py` & `python3 schwinger/p4_2_adiabatic_continuum_and_chiral_scaling.py` |
| `falsifications/` | `p2_1a_nonmarkovian_tape_schwinger.py`, `p2_1b_nonunital_feedback_schwinger.py`, `p2_1c_intensive_horizon_audit.py` | `python3 falsifications/p2_1c_intensive_horizon_audit.py` |
| `paper/` | `setspace_audit_preprint.tex`, `setspace_audit_preprint.pdf` (5-page preprint), `generate_figures.py`, `figures/fig1..fig3` | `python3 paper/generate_figures.py` |
| `docs/` | `index.html` (GitHub Pages), `overview.svg`, Wave 0–3 + Phase 2–4 hub (`Setspace_WhatMatMeans_Hub.md`), Two-Register brief (`P2_4A`), audited reports, and originating schematic (`docs/assets/setspace_standard_model_extension.jpg`) | Complete reproducible audit trail crediting `@WhatMatMeans` |

---

## Assumptions, Verification & How to Challenge / Reproduce

- **Lean 4.36 Scope (`lean/W1B_ZGradedDilation_v2.lean`):** Machine-verifies the finite-dimensional $\mathbb{Z}$-graded isometric dilation parent definition (`W1B`) and its 57 theorems under standard axioms `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `42.906s`). It formalizes the quantum-information kinematics (`G0`–`G2`, Page–Wootters, Crooks/Petz, 2D DFS) — not a 4D continuum Yang–Mills or Standard Model proof.
  - *Challenge / Reproduce:* Run `lake env lean lean/W1B_ZGradedDilation_v2.lean` inside a Lean 4.36 + Mathlib workspace and inspect the `#print axioms` tail in `lean/AUDIT.md`.
- **QPU Hardware & Noise Assumptions (`qpu/`):** `ibm_fez` (`Job dcea25l97ukc738s8ig0`, `28,672` shots) validates the 7-qubit Page–Wootters MCMR clock invariant on real superconducting silicon with M3 readout-mitigation calibration (`P(0|1) = 1.83%`, `P(1|0) = 1.09%`) and explicit null control (`hub_null_c1_M3`, `+0.46σ`). Phase 3 stress tests (`p3_3a_qpu_heron_leakage_stress.py`) assume depolarizing, $T_1/T_2$, ZZ, $\pm 2\%$ over-rotation, asymmetric $T_1$ readout, and qutrit $|2\rangle$ leakage rates (`L1 = 1e-4` for H2-1; `L1 = 1e-3, 3e-3` for Heron).
  - *Challenge / Reproduce:* Verify QASM3 parsing and hub routing locally with `python3 qpu/p3_3a_hardware_submission_pack.py` and `python3 qpu/run_ibm_heron_phase4_sweep.py --dry-run` (both `$0`, no API key required), or re-analyze `qpu/heron_real_hardware_results.json` directly from its lossless `(c_hist, a_hist, m_final)` counts.
- **Schwinger Lattice QFT Assumptions (`schwinger/`):** Bosonization and MPS results apply strictly to 1+1D $N_f = 2$ vs $N_f = 1$ Schwinger lattice QFT (`m/g = 0.25`, $\theta_{\max} = \pi$, open/periodic boundary conditions as labeled, $\chi \le 256$). Exact PBC chiral-gap diagonalization (`m/g = 0`) uses sparse `eigsh` up to $N = 8$ ($N_f=2, D \le 4{,}900$) and $N = 10$ ($N_f=1, D \le 252$).
  - *Challenge / Reproduce:* Run `python3 schwinger/p3_1_bosonization_and_continuum.py` and `python3 schwinger/p4_2_adiabatic_continuum_and_chiral_scaling.py`, and run `python3 falsifications/p2_1c_intensive_horizon_audit.py` to audit the cosmological-constant kill.
- **What Would Falsify These Survivors:** (a) Discovering a non-standard axiom or `sorry` in `W1B_ZGradedDilation_v2.lean`; (b) failing to clear $5\sigma$ on `ibm_fez` or an all-to-all trap under the exact `hub_setspace` circuit with M3 readout calibration (or observing `> 5σ` on `hub_null_c1`); or (c) demonstrating `el/pair` inversion (`Nf=2 IV >= Nf=1`) in $N_f=2$ Schwinger MPS at finer lattice spacings $a < 0.25$ and larger bond dimensions $\chi > 256$.

*Note: All local verification scripts run with `frontier_calls == 0` and zero external cloud or QPU spend.*
