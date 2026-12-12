---
title: "W2A: 7-Qubit MCMR OpenQASM 3.0 Circuit & Gate 0D Noisy Power Gate"
date: 2026-12-11
type: synthesis
status: audited
inspired_by: "@WhatMatMeans"
tags:
  - kind/synthesis
  - status/audited
  - topic/setspace
  - topic/quantum-physics
  - topic/quantum-foundations
---

# W2A: 7-Qubit MCMR OpenQASM 3.0 Circuit & Gate 0D Noisy Power Gate

> **Provenance (Hard Rule #0):** Originating from the Setspace schematic by **`@WhatMatMeans`** ($\hat{Q}_{\mathrm{Set}} = \hat{\mu} - \hat{n} - \hat{d} + 1 = 0$, $2^d$ ancillary tape). Hub: [[Setspace_WhatMatMeans_Hub]]. Refines [[W0_Page_Wootters_Clock_Invariant]] with executable OpenQASM 3.0 and a pre-registered Gate 0D noisy power gate.

## Artifacts
- **Executable OpenQASM 3.0 Circuit:** `wave2a_setspace_mcmr.qasm` (7 qubits: `m[4]` $N=4$ staggered Schwinger matter initialized in Néel $|1010\rangle$, `c[1]` coin, `a[2]` resettable ancilla tape; $M=1..3$ explicit MCMR cycles; exactly **27 CNOTs/cycle** = **21 MS/cycle**).
- **Exact Density-Matrix Simulator:** `wave2a_mcmr_power_gate.py` (exact trace-preserving depolarizing + MCMR readout/reset channels + $\pm 20\%$ systematic calibration drift).

## G2 Positive-Control Calibration ($p = 0$ Noiseless)
- Direct 7-qubit QASM $M=1$: $\langle \hat{Q}_{\mathrm{Set}}^2 \rangle = 0.000 \times 10^0$ (`< 1e-14`, PASS).
- Factored $M=1..4$: $\max \langle \hat{Q}_{\mathrm{Set}}^2 \rangle = 0.000 \times 10^0$ vs. Null Control C1 ($\Delta d_+ = \Delta d_- = 1$, identical gate count): `[1.0, 2.0, 3.0, 4.0]`.
- No-jump Loschmidt $\mathcal{L}(M \mid k_-=0) = 1.000000$ (err $1.55 \times 10^{-15}$); vacuum survival $P(d_\mu=1) = 2^{-M}$ (err $3.33 \times 10^{-16}$).
- 1-Step Petz Recovery Fidelity on $|1010\rangle$: $F_{\mathrm{Petz}} = 0.721918566261 < 1$ (exact analytical match to $10^{-12}$).

## G3/G4 Pre-Registered Noisy Power Gate ($N_{\mathrm{shots}} = 4096$, Pass $\ge 2.0\sigma$)

| Platform (Noise Model) | $M$ | $\Delta_{Q^2}$ | $\mathrm{SNR}_{Q^2}$ | $\Delta_{\mathrm{LA}}$ | $\mathrm{SNR}_{\mathrm{LA}}$ | Verdict |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| **Quantinuum H2-1** ($p_{2Q}=1.5\times 10^{-3}$, $p_{\mathrm{MCMR}}=3\times 10^{-3}$) | 1 | `0.9839` | **`144.56`** | `0.9149` | **`87.39`** | `SURVIVES` |
| Quantinuum H2-1 (21 MS/cyc) | 2 | `1.9679` | **`58.75`** | `0.7830` | **`51.06`** | `SURVIVES` |
| Quantinuum H2-1 (21 MS/cyc) | 3 | `2.9518` | **`51.96`** | `0.8058` | **`37.75`** | `SURVIVES` |
| Quantinuum H2-1 (21 MS/cyc) | 4 | `3.9357` | **`49.34`** | `0.7893` | **`27.34`** | `SURVIVES` |
| **IBM Heron** ($p_{2Q}=5\times 10^{-3}$, $p_{\mathrm{MCMR}}=1.5\times 10^{-2}$) | 1 | `0.9306` | **`41.21`** | `0.7840` | **`23.90`** | `SURVIVES` |
| IBM Heron (27 CNOT/cyc) | 2 | `1.8612` | **`34.85`** | `0.6133` | **`14.69`** | `SURVIVES` |
| IBM Heron (27 CNOT/cyc) | 3 | `2.7919` | **`33.30`** | `0.5790` | **`10.65`** | `SURVIVES` |
| IBM Heron (27 CNOT/cyc) | 4 | `3.7225` | **`32.60`** | `0.5214` | **`8.05`** | `SURVIVES` |

## External-Oracle Boundary
- Both Quantinuum H2-1 and IBM Heron clear the $2\sigma$ (and $5\sigma$) power gate across $M=1..4$ with Null Control C1 leakage $\le 5.8 \times 10^{-4}$. Remaining uncertainty (non-Markovian crosstalk, coherent over-rotation, and leakage out of the computational subspace) requires execution on physical hardware.
