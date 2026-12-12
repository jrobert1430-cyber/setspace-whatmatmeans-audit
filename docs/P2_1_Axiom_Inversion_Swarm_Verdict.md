---
title: "P2-1: Axiom-Inversion Swarm Verdict (Non-Markovian Tape, Non-Unital Feedback, Intensive Horizon)"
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
  - topic/quantum-physics
---

# P2-1: Axiom-Inversion Swarm Verdict (P2-1A, P2-1B, P2-1C)

> **Provenance (Hard Rule #0):** Originating from the *"Setspace extension of the Standard Model"* schematic by **`@WhatMatMeans`** ($n = 2N_{\mathrm{CS}}$, $x_\mu = (n_\mu, d_\mu)$, $\mu = n_\mu + d_\mu - 1$, $2^d$ register). Hub: [[Setspace_WhatMatMeans_Hub]]. Directly tests the three hidden axioms isolated by Phase 1 kills ([[W1A_Microscopic_Schwinger_Ratchet_Kill]], [[W0_Cosmological_Constant_Lakatos_Kill]], [[W1B_Z_Graded_Isometric_Dilation_Parent_Def]]).

## Executive Summary (Layer 1 — Axiom Inversion)

Phase 1 showed that W1A, W2B, and W3B all died under three shared axioms: **memoryless Markovian trace-out**, **unitality ($\mathcal{E}(I) = I$)**, and **extensive sphaleron counting ($N_{\mathrm{sph}} \propto V$)**. Phase 2 inverted each axiom independently under shared controls and Gate 0A all-time prior-art audits:

| Track | Axiom Inverted | Empirical Result (`frontier_calls == 0`) | Alpöge B.6 / Lakatos Verdict |
| :--- | :--- | :--- | :--- |
| **P2-1A** | Drop *memoryless trace-out* ($k \in \{1, 2\}$ coherent tape) | Weak-$p$ exponent stays strictly negative ($\alpha_{Q5} \in [-0.670, -0.300]$ vs. W1A `-0.416`; weak-$p$ integral gain $\le 1.004\times$). Pure $\|0\rangle$ tape breaks reduced unitality at $k \ge 1, \eta > 0$ (`Q5(3000) = -0.25..-0.39` at $p=0.20$). | **`KILLED` (`TYPE_II`/`TYPE_III`)** for $1/\sqrt{p}$ + **`REDUCES_TO_CICCARELLO_LORENZO_STRASBERG`** |
| **P2-1B** | Drop *unitality* (MCMR-conditioned feedback $U_{\mathrm{fb}}(a)$) | Permanent steady-state $\langle Q_5(\infty)\rangle \in [0.092, 1.038]$ rescued (`C1: U_fb=I` gives `0.00000`). Every bound ($\Delta S + I_{\mathrm{QC}} \ge 0$, $I_{\mathrm{QC}}/(d\ln 2)=1.000$, Landauer reset $k_B T H(a)$) matches canonical feedback thermodynamics. | **`REDUCES_TO_SAGAWA_UEDA`** |
| **P2-1C** | Drop *extensive counting* ($d_{\max} = S_{\mathrm{dS}}/\ln 2$) | $2^{-d_{\max}} = e^{-S_{\mathrm{dS}}} \approx 10^{-1.436\times 10^{122}}$ overshoots $\Lambda_{\mathrm{obs}}\ell_P^2 = 3\pi/S_{\mathrm{dS}} \approx 2.85\times 10^{-122}$; fails Weinberg (1989) input circularity; $d_* = 403.76$ bits is Planck-scale $R_H = 9.44\,\ell_P$ or Bousso–Polchinski. | **`KILLED` (`TYPE_I` + `TYPE_III`)** |

---

## 1. Track P2-1A: Non-Markovian Collision-Model Memory Tape
- **Script:** `p2_1a_nonmarkovian_tape_schwinger.py` (exact CP-closed PBC 1+1D Schwinger, $N=6, D=98, m/g=0.25, \mathrm{gap}(\pi)=0.10677$).
- **Gate 0A Prior Art:** Ciccarello, Giovannetti & Palma (*PRA* 2013; *Phys. Rep.* 954, 2022); Lorenzo, Ciccarello & Palma (2016/2017); Campbell, Ciccarello, Palma & Vacchini (2018); Strasberg, Schaller, Brandes & Esposito (*PRX* 7, 021003, 2017).
- **Controls:**
  - **C1 ($k=0$ & $\eta=0$):** Matches W1A Kraus evolution to `2.86e-15` (qutrit) and `4.62e-16` (qubit), reproducing $\alpha_{Q5} = -0.416$ ($R^2=0.994$).
  - **C2 ($\gamma=0, \eta=0.8$):** Exact CP symmetry preserved (`peak|Q5| <= 1.47e-14`) across all $k \in \{0, 1, 2\}$ after analytic CP-covariant qutrit Stinespring completion.
- **Key Findings (`n_steps=400`, `dt=0.5`, $p \in [0.002, 0.2]$):**
  - **Qutrit PSWAP ($k=1, \eta \in [0.25, \pi/2]$):** $\alpha_{Q5} \in [-0.514, -0.410]$, weak-$p$ integral gain $I/I_0 \in [0.051, 0.876]$ (strictly *worse* than Markovian $k=0$).
  - **Qubit PSWAP / XXZ ($k \in \{1, 2\}, \eta \in [0.25, \pi/2]$):** $\alpha_{Q5} \in [-0.670, -0.301]$, weak-$p$ integral gain $\le 1.004\times$.
  - **Reduced-State Non-Unitality:** Starting from $I/D$ at $p=0.20, k=1, \eta=0.8$ (Qubit PSWAP), $\rho_S$ drifts to $D(\rho_S, I/D) = 0.6020$, $Q_5(3000) = -0.265$ (XXZ $\Delta=0$: $-0.390$). This reduces directly to Strasberg (2017) pure-$|0\rangle$ information reservoirs and still vanishes perturbatively as $O(\sqrt{p}/\Delta E)$ when $p \to 0$.
- **Gate 3 Scope Caveat:** Kill applies to $Q_5$-diagonal $U_{\mathrm{SE}}$ collision-tape extensions at $k \le 2$ (qubit) / $k \le 1$ (qutrit), $N=6, T \le 600$, with BLP evaluated on $\{|\psi_0\rangle, |\psi_1\rangle\}$. Non-unital measurement-feedback is isolated separately in P2-1B.

---

## 2. Track P2-1B: Non-Unital MCMR-Feedback Setspace
- **Script:** `p2_1b_nonunital_feedback_schwinger.py` (gapped PBC Schwinger $N=4, 6$; $D=31, 98$; $m \in [0.0, 1.0]$).
- **Gate 0A Prior Art:** Sagawa & Ueda (*PRL* 100, 080403, 2008; *PRL* 104, 090602, 2010); Funo, Watanabe & Ueda (*PRE* 88, 052121, 2013); Strasberg et al. (*PRL* 110, 040601, 2013; *PRX* 7, 021003, 2017).
- **Controls:** Every `C1` ($U_{\mathrm{fb}}(a) = I$) recovers exact unitality (`||E(I)-I||_F = 0.000000`) and $\langle Q_5(\infty)\rangle = 0.00000$.
- **Key Findings (`N=6, m=0.25, dt=0.5`):**
  - Conditioned local feedback (`n_0`, `h_kin0`, `L_0`, `H_pi`) breaks unitality (`||E_fb(I)-I||_F = 1.16–3.46`) and sustains permanent steady-state chiral charge $\langle Q_5(\infty)\rangle \in [+0.021, +0.344]$ (weak measurement) and up to `+1.038` (projective 4-bin $Q_5$ with `H_pi`).
  - W1A's own interference branches (`K_1, K_2`) have $K_1^\dagger K_1$ even in $Q_5$, extracting almost zero $\mathrm{sgn}(Q_5)$ information (`I_QC(ss) = 0.0047`).
  - **Sagawa–Ueda Budget & $2^d$ Grading:** All runs obey $\Delta S_{\mathrm{step}} + I_{\mathrm{QC}} \ge 0$ and $I_{\mathrm{QC}} \le H(a) \le d\ln 2$, with projective $2^d$-bin $Q_5$ measurement saturating $I_{\mathrm{QC}} / (d\ln 2) = 1.000$ for both $d=1$ and $d=2$. Sustaining $\langle Q_5(\infty)\rangle \neq 0$ requires continuous Landauer reset work $W_{\mathrm{reset}} \ge k_B T H(a)$ (`0.68–1.37` nats/cycle).
- **Gate 3 Scope Caveat:** Reduction verified for $d \in \{1, 2\}$ across hand-chosen CP-breaking feedback angles; zero Setspace-specific bound appears beyond $d\ln 2$.

---

## 3. Track P2-1C: Intensive / Horizon-Bounded Setspace Audit
- **Script:** `p2_1c_intensive_horizon_audit.py` (SymPy `1.14.0` + NumPy `2.5.5`, 250 random W1B dilation trials).
- **Gate 0A Prior Art:** Gibbons & Hawking (*PRD* 15, 2738, 1977); Weinberg (*RMP* 61, 1, 1989); Bousso (*JHEP* 9907:004, 1999); Bousso & Polchinski (*JHEP* 0006:006, 2000); Banks & Fischler (2000, 2001, 2018); Dyson, Kleban & Susskind (2002).
- **Key Findings (Watertight `TYPE_I` + `TYPE_III` Kill):**
  1. **Definitional Tautology:** $2^{-d_{\max}} = 2^{-S_{\mathrm{dS}}/\ln 2} \equiv e^{-S_{\mathrm{dS}}}$ (SymPy residual `0`).
  2. **Double-Exponential Mismatch:** Using Planck 2018 ($\Lambda_{\mathrm{obs}}\ell_P^2 = 2.850\times 10^{-122}$, $S_{\mathrm{dS}} = 3\pi/(\Lambda\ell_P^2) = 3.307\times 10^{122}$, $d_{\max} = 4.771\times 10^{122}$ bits), $2^{-d_{\max}} \approx 10^{-1.436\times 10^{122}}$ overshoots $\Lambda_{\mathrm{obs}}\ell_P^2$ by **$1.18\times 10^{120}\times$ in the exponent**, because $\Lambda\ell_P^2$ is inverse-linear in $S_{\mathrm{dS}}$, not exponential.
  3. **Input Circularity (Weinberg 1989 / Banks–Fischler):** Banks–Fischler avoids Weinberg's no-go only by treating $\Lambda$ (via $\dim\mathcal{H}_{\mathrm{dS}} = e^{S_{\mathrm{dS}}}$) as an input boundary parameter, so $d_{\max}$ cannot cancel UV vacuum shifts $\Delta\rho_{\mathrm{UV}}$.
  4. **$d_* \approx 404$ Bits Check:** Solving $2^{-d_*} = \Lambda_{\mathrm{obs}}\ell_P^2$ gives $d_* = 403.76$ bits, which corresponds to a Planck-scale horizon $R_H = 9.44\,\ell_P$ (not the Hubble horizon), or recovers Bousso–Polchinski (2000) 4-form flux cycles.
  5. **W1B Coupling:** Coupling W1B to $d \le d_{\max}$ is $L$-independent (`spread = 1.11e-16`) and adds only the trivial Bousso step-count ceiling $M_{\max} = \lfloor S_{\mathrm{dS}} / ((\ln 2)(1 + p_- - p_+)) \rfloor$ before modular $\mathbb{Z}_L$ wrap-around.
