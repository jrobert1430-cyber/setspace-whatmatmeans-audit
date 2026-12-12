---
title: "W1B: Z-Graded Isometric Quantum Markov Dilation — Missing Parent Definition"
date: 2026-12-11
type: synthesis
status: audited-revised
inspired_by: "@WhatMatMeans"
tags:
  - kind/synthesis
  - status/audited-revised
  - topic/setspace
  - topic/quantum-thermodynamics
  - topic/quantum-foundations
---

# W1B: $\mathbb{Z}$-Graded Isometric Quantum Markov Dilation — Missing Parent Definition

> **Provenance (Hard Rule #0):** Originating from the Setspace schematic by **`@WhatMatMeans`** ($n = 2N_{\mathrm{CS}}$, $x_\mu = (n_\mu, d_\mu)$, $\mu = n_\mu + d_\mu - 1$, $2^d$ register). Hub: [[Setspace_WhatMatMeans_Hub]]. Unifies [[W0_Page_Wootters_Clock_Invariant]], [[W0_Boundary_Crooks_and_Petz_Irreversibility]], and [[W0_Interference_Baryogenesis_Quantum_Ratchet]].

## Alpöge Gate 0 — Minimal Parent Object (`wave1b_parent_definition_sympy.py`)
Define $\mathcal{D} = (\mathcal{H}_S, \mathcal{H}_E, \hat{n}, \hat{d}, \{S_k\}_{k \in \mathcal{K}}, \{|\phi_k\rangle\}_{k \in \mathcal{K}}, \{p_k\}_{k \in \mathcal{K}})$ with $\mathcal{K} = \{+1, 0, -1\}$ satisfying:
- **(G1) $\mathbb{Z}$-Graded Unitary Shifts:** $\mathcal{H}_S = \ell^2(\mathbb{Z})$ (or $\mathbb{C}^L$, $L \ge 5$), $S_k = T^k$ with $[\hat{n}, S_k] = k S_k$ and $S_j^\dagger S_k = S_{k-j}$.
- **(G2) Affine-Monotone Ancilla Functional:** Branch $k$ unlocks $\Delta d(k) = c - k \ge 0$ base-$b$ ancilla units ($b \ge 2$, $c = \max \mathcal{K}$; Setspace: $c=1, b=2$), microstate volume $\Omega_k = b^{c-k}$.
- **(G3) Stinespring Isometry & Gram Constraint:** $V = \sum_k \sqrt{p_k} S_k \otimes |\phi_k\rangle$ ($p_k > 0$, $\sum p_k = 1$, $\|\phi_k\|=1$, $M_{jk} = \langle \phi_j | \phi_k \rangle$, Kraus Gram $G = \sum_k p_k |\phi_k\rangle\langle \phi_k|$) satisfies $V^\dagger V = I_S \iff M_{-+} = 0$ and $\sqrt{p_+}\overline{M_{+0}} + \sqrt{p_-}M_{-0} = 0$.

## Four Immediate Corollaries (Gate 3 Blind-Critic Narrowed & Statement-Only Reproved)
1. **Corollary 1 (Page–Wootters Conserved Charge):** Under $T_{\mathrm{prop}} = S_\mu^\dagger \otimes V_{\mathrm{step}}$, $\Delta(c\mu - n - d) = 0$ on the initialized history subspace of $\ell^2(\mathbb{Z})$ (and $\hat{Q} \equiv 0 \pmod L$ on finite $\mathbb{Z}_L$, where wrap-around shifts $\hat{n}$ by $\pm L$).
2. **Corollary 2 (Topological Boundary Crooks — Constitutive Postulate):** Adding the *separate* constitutive microcanonical/detailed-balance postulate $P(n \to n+k) \propto b^{c-k} e^{-\beta \Delta E}$ yields the full path-independent boundary term $\Delta S_{\mathrm{tot}}[\Gamma] = \beta(E_0 - E_\mu) - 2(\ln b)\Delta n$ (Setspace at $\Delta E = 0$: $-4(\ln 2)\Delta N_{\mathrm{CS}}$). *Gate 3 caveat:* site-dependent thermal weights $p_k(n)$ on a non-flat potential break C4 unitality ($\|\mathrm{diag}(\mathcal{E}(I)-I)\|_2 = 0.8145$ at $L=6$), so C2 + C4 hold simultaneously only for site-independent $p_k$.
3. **Corollary 3 (Irreducible Unital Petz Loss & Exact Regime B DFS):** Strictly for $L \ge 5$, $p_k > 0$, and the **unital** Petz map $\mathcal{R}_{I/L}$ (fails for non-unital thermal $\sigma_\beta$), $F(|n\rangle, \mathcal{R}_{I/L}\circ \mathcal{E}(|n\rangle\langle n|))^2 = \mathrm{Tr}(G^2)$ and $1 - F^2|_{\gamma=1} = 2\det(G_{2\times 2}) > 0$ strictly (independently reproved via Route 1 purity/Bessel and Route 2 $|n \pm 2\rangle$ leakage $F \le \sqrt{1 - 2p_+p_-}$). *Gate 3 $L=4$ counterexample:* at $L=4$, $T^2 = T^{-2}$ allows $M_{-+} = -i$, giving a unitary 1D-ancilla map with $F^2 = 1.0$. For Regime B ($p_+ = p_-$, $\gamma=1$), the exact 2D unitary DFS $\mathrm{span}\{|-\phi+\pi/2\rangle, |-\phi-\pi/2\rangle\}$ exists on $\mathbb{Z}_{4m}$ ($m \ge 2$) **iff** $\phi$ is quantized ($\phi \in \frac{\pi}{2m}\mathbb{Z}$; counterexample at $L=8, \phi=0.37$: $F^2 = 0.7518$) and does not exist as normalizable states on $\ell^2(\mathbb{Z})$.
4. **Corollary 4 (Coherent Lamb-Shift & Unital $\mathcal{P}$-Breaking):** Strictly for $L \ge 5$ and site-independent $p_k > 0$, $\mathcal{E}$ is unconditionally unital ($\mathcal{E}(I)=I$) while $\mathcal{E}_{\mathrm{int}}(\rho) = -i[H_{\mathrm{eff}}, \rho]$ is trace-annihilating with strictly Hermitian $H_{\mathrm{eff}} = ia(S_+ - S_-) - b(S_+ + S_-)$. $\mathcal{E}$ breaks $\mathcal{P}$ iff $p_+ \neq p_-$ OR $\mathrm{Re}(M_{+0}) \neq 0$ (verified across 1,200/1,200 random trials to $2\times 10^{-15}$).

## Gate 3 Audit Receipt
- **Statement-Only Fresh Reprover:** `REPROVED` (2 independent routes for Lemma 1(b) + 2 routes for Lemma 2).
- **Failure-Mode Blind Critic:** `NARROWED` (3 P0 + 2 P1 defects caught and incorporated above; 1,200/1,200 random trials pass on the narrowed positive core).
