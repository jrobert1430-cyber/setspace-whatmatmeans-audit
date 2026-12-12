---
title: "W0-4: Topological Boundary Crooks Theorem & Irreducible Petz Irreversibility"
date: 2026-12-11
type: synthesis
status: active
inspired_by: "@WhatMatMeans"
tags:
  - kind/synthesis
  - status/active
  - topic/setspace
  - topic/quantum-thermodynamics
  - topic/quantum-physics
---

# W0-4: Topological Boundary Crooks Theorem & Irreducible Petz Irreversibility

> **Provenance (Hard Rule #0):** Originating from the Setspace schematic by **`@WhatMatMeans`** ($n = 2N_{\mathrm{CS}}$, $\Delta d = 1 - \Delta n \ge 0$, $2^d$ register). Hub: [[Setspace_WhatMatMeans_Hub]].

## Gate 0A Prior-Art Position
- **Verdict:** `NARROWED_NOVEL`
- **Canonical Prior Art:** Manzano, Horowitz, and Parrondo (`arXiv:1810.03150`, PRX) formulated quantum-channel fluctuation theorems using the Petz recovery map as the canonical reverse channel; Junge–Renner–Sutter–Wilde–Winter (JRSWW, 2018) established rotated Petz recovery bounds.
- **Novel Contribution:** Exact specialization to the Setspace graded isometric channel showing that path entropy production collapses to a **pure topological boundary term** $\Delta S_{\mathrm{Set}}[\Gamma] = -4(\ln 2)\Delta N_{\mathrm{CS}}$, and proving **irreducible Petz irreversibility** $F < 1$ even at maximal coherent overlap $\gamma = 1$.

## Verified Wave 0 Results
1. **Path-Independent Topological Boundary Crooks Relation:** Over all $3^8 = 6,561$ (and extended $104,976$) trajectories, $\Delta S_{\mathrm{Set}}[\Gamma] = -2(\ln 2)(n_\mu - n_0) = -4(\ln 2)\Delta N_{\mathrm{CS}}$ is an exact state function, satisfying the integral fluctuation theorem $\langle e^{-\Sigma_{\mathrm{tot}}} \rangle = 1$ to $1.78 \times 10^{-15}$ and the Landauer topological work bound $\langle W_{\mathrm{irr}} \rangle \ge k_B T (\ln 2)\langle \Delta d_\mu \rangle$.
2. **Irreducible Petz Recovery Loss:** For the exact unital Setspace CPTP channel $\mathcal{E}_\gamma$ on a periodic ring ($L=16$), the closed-form Petz recovery fidelity $F(|0\rangle)$ strictly increases with coherent overlap $\gamma \in [0, 1]$, yet satisfies $F < 1$ strictly even at $\gamma = 1$ because forward ($\Delta d = 0$) and reverse ($\Delta d = +2$) branches live in orthogonal ancilla subspaces ($\langle \phi_- | \phi_+ \rangle = 0$).
3. **Regime B Decoherence-Free Subspace:** In Regime B ($p_+ = p_0 = p_- = 1/3$), a 2D decoherence-free subspace spanned by momentum eigenstates $(|\pi/2\rangle, |-\pi/2\rangle)$ survives exact recovery.

## Open `first_unjustified_step` (Queued for Wave 1B)
- Unify this boundary Crooks law, irreducible Petz loss, $\hat{Q}_{\mathrm{Set}} = 0$, and the [[W0_Interference_Baryogenesis_Quantum_Ratchet]] commutator under a single **Missing Parent Definition** (Alpöge Gate 0).
