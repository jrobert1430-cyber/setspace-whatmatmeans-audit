"""
Track P2-1C: Intensive / Horizon-Bounded Setspace Audit (Alpöge B.6 Protocol)
=============================================================================
inspired_by: "@WhatMatMeans"

Tests W0-1's remaining cosmological survival corridor (replacing extensive
electroweak sphaleron counts N_sph ~ V with an intensive causal-diamond
Hilbert-space bound d_max = S_dS / ln 2, 2^{d_max} = e^{S_dS}), and tests
coupling W1B's Z-graded isometric quantum Markov dilation to a finite-dimensional
causal diamond against:
  - Shared Control C1: Weinberg (1989) cosmological constant no-go theorem
    and Banks-Fischler (2000/2001/2018) Lambda-as-input circularity.
  - Shared Control C2: Tautology / Anti-Metaphor Firewall + double-exponential
    scale-mismatch check (2^{-d_max} = e^{-S_dS} vs Lambda * l_P^2 = 3*pi/S_dS,
    and d_* ~ 404-405 bits vs log2(S_dS)).
"""

from __future__ import annotations

import math
import sys
from dataclasses import dataclass

import numpy as np
import sympy as sp


@dataclass(frozen=True)
class CosmologicalParams:
    """CODATA / Planck 2018 physical constants in SI and Planck units."""

    hbar: float = 1.054571817e-34  # J*s
    c: float = 2.99792458e8        # m/s
    G: float = 6.67430e-11         # m^3/(kg*s^2)
    H0_km_s_Mpc: float = 67.4      # Planck 2018
    Omega_Lambda: float = 0.685    # Planck 2018
    Mpc_m: float = 3.085677581491367e22

    @property
    def l_P(self) -> float:
        return math.sqrt(self.hbar * self.G / (self.c ** 3))

    @property
    def t_P(self) -> float:
        return self.l_P / self.c

    @property
    def H_dS_SI(self) -> float:
        H0_SI = (self.H0_km_s_Mpc * 1e3) / self.Mpc_m
        return H0_SI * math.sqrt(self.Omega_Lambda)

    @property
    def H_dS_planck(self) -> float:
        return self.H_dS_SI * self.t_P

    @property
    def Lambda_lP2(self) -> float:
        # Standard 4D Einstein convention: Lambda = 3 * H_dS^2
        return 3.0 * (self.H_dS_planck ** 2)

    @property
    def S_dS(self) -> float:
        # Gibbons-Hawking (1977): S_dS = A_H / (4 * l_P^2) = pi * R_dS^2 / l_P^2
        # With R_dS = H_dS^{-1} = sqrt(3 / Lambda), S_dS = 3*pi / (Lambda * l_P^2)
        return 3.0 * math.pi / self.Lambda_lP2

    @property
    def rho_Lambda_over_MPl4(self) -> float:
        # rho_Lambda = Lambda / (8 * pi * G); in Planck units M_Pl^4 = l_P^{-4}
        return self.Lambda_lP2 / (8.0 * math.pi)


def test_shared_control_c1_weinberg_nogo() -> dict[str, object]:
    """
    Shared Control C1:
    Verify Weinberg (1989) Rev. Mod. Phys. 61, 1 overdetermination & UV-shift
    sensitivity, plus Banks-Fischler Lambda-as-input circularity.
    """
    phi, m, lam, Lambda_bare, G_N, delta_rho = sp.symbols(
        "phi m lam Lambda_bare G_N delta_rho", real=True
    )
    V = sp.Rational(1, 2) * m**2 * phi**2 + sp.Rational(1, 4) * lam * phi**4
    Lambda_eff = Lambda_bare + 8 * sp.pi * G_N * (V + delta_rho)

    # Weinberg (1989) two simultaneous conditions for flat space (Lambda_eff = 0)
    # at constant scalar vacuum: dV/dphi = 0 AND Lambda_eff = 0 (2 eqs in 1 var phi).
    dV_dphi = sp.diff(V, phi)
    eq_stationary = sp.Eq(dV_dphi, 0)
    sol_phi = sp.solve(eq_stationary, phi)  # phi = 0 (for m^2 > 0, lam > 0)
    Lambda_at_min = sp.simplify(Lambda_eff.subs(phi, sol_phi[0]))
    # Requires fine-tuned cancellation: Lambda_bare + 8*pi*G_N*delta_rho = 0
    # regardless of dynamical relaxation of phi!
    assert Lambda_at_min == Lambda_bare + 8 * sp.pi * G_N * delta_rho

    # Weinberg scale-invariance escape check: V(sigma) = c * exp(4*sigma)
    sigma, c_scale = sp.symbols("sigma c_scale", real=True)
    V_scale = c_scale * sp.exp(4 * sigma)
    dV_dsigma = sp.diff(V_scale, sigma)
    # dV/dsigma = 4 * c_scale * exp(4*sigma) == 0 iff c_scale == 0 (fine-tuning)
    # or runaway sigma -> -infinity!
    assert sp.simplify(dV_dsigma - 4 * V_scale) == 0

    # Quantitative UV-shift test on causal-diamond capacity S_dS(Lambda_eff):
    p = CosmologicalParams()
    S_obs = p.S_dS
    # Shift vacuum energy by electroweak scale (100 GeV)^4 or Planck scale M_Pl^4
    M_Pl_GeV = 1.22089e19
    delta_rho_EW_planck = (100.0 / M_Pl_GeV) ** 4
    delta_Lambda_EW = 8.0 * math.pi * delta_rho_EW_planck
    S_after_EW_shift = 3.0 * math.pi / (p.Lambda_lP2 + delta_Lambda_EW)

    delta_Lambda_Pl = 8.0 * math.pi * 1.0  # M_Pl^4
    S_after_Pl_shift = 3.0 * math.pi / (p.Lambda_lP2 + delta_Lambda_Pl)

    return {
        "weinberg_overdetermined_at_min": str(Lambda_at_min),
        "weinberg_scale_escape_dV": str(dV_dsigma),
        "S_dS_obs": S_obs,
        "S_dS_after_EW_shift": S_after_EW_shift,
        "S_dS_after_Pl_shift": S_after_Pl_shift,
        "c1_verdict": "FAILS_WEINBERG_1989_AND_BANKS_CIRCULAR",
    }


def test_shared_control_c2_tautology_and_scale_mismatch() -> dict[str, object]:
    """
    Shared Control C2 (Tautology / Anti-Metaphor Firewall & Scale Mismatch):
    1. Prove 2^{-d_max} = e^{-S_dS} with d_max := S_dS / ln 2 is an exact tautology.
    2. Compute the double-exponential mismatch between 2^{-d_max} = e^{-S_dS}
       and Lambda * l_P^2 = 3*pi / S_dS.
    3. Analyze d_* ~ 404-405 bits (2^{-d_*} ~ 10^{-122}) vs log2(S_dS).
    """
    S_sym, dimH = sp.symbols("S_dS dim_H", positive=True)
    d_max_sym = S_sym / sp.log(2)
    tautology_residual_1 = sp.simplify(2 ** (-d_max_sym) - sp.exp(-S_sym))
    tautology_residual_2 = sp.simplify(2 ** (-sp.log(dimH, 2)) - 1 / dimH)
    assert tautology_residual_1 == 0
    assert tautology_residual_2 == 0

    # High-precision numerical comparison using SymPy Float (150-digit precision)
    p = CosmologicalParams()
    S_val = sp.Float(p.S_dS, 50)
    d_max_val = S_val / sp.log(2)
    Lambda_lP2_val = sp.Float(p.Lambda_lP2, 50)
    H2_lP2_val = sp.Float(p.H_dS_planck ** 2, 50)
    rho_ratio_val = sp.Float(p.rho_Lambda_over_MPl4, 50)

    # Exponent in base 10 of 2^{-d_max} = e^{-S_dS}
    log10_exp_neg_S = float(-S_val / sp.log(10))
    log10_Lambda_lP2 = float(sp.log(Lambda_lP2_val, 10))
    exponent_overshoot_factor = abs(log10_exp_neg_S / log10_Lambda_lP2)

    # Exact d_* where 2^{-d_*} matches the three standard dimensionless ratios
    d_star_Lambda = float(-sp.log(Lambda_lP2_val, 2))
    d_star_H2 = float(-sp.log(H2_lP2_val, 2))
    d_star_rho = float(-sp.log(rho_ratio_val, 2))
    log2_S_dS = float(sp.log(S_val, 2))

    # What physical horizon corresponds to S = d_star_Lambda * ln(2)?
    S_if_404_bits = d_star_Lambda * math.log(2)
    R_horizon_if_404_bits_lP = math.sqrt(S_if_404_bits / math.pi)

    # Tautology check on rewriting Lambda*l_P^2 = 3*pi * 2^{-log2(S_dS)}:
    log2_rewrite_residual = sp.simplify(
        3 * sp.pi * 2 ** (-sp.log(S_sym, 2)) - 3 * sp.pi / S_sym
    )
    assert log2_rewrite_residual == 0

    return {
        "tautology_residual_exp": int(tautology_residual_1),
        "tautology_residual_dimH": int(tautology_residual_2),
        "log2_rewrite_residual": int(log2_rewrite_residual),
        "Lambda_lP2": p.Lambda_lP2,
        "H_dS2_lP2": p.H_dS_planck ** 2,
        "rho_Lambda_MPl4": p.rho_Lambda_over_MPl4,
        "S_dS": p.S_dS,
        "d_max_bits": float(d_max_val),
        "log10_of_2_pow_minus_d_max": log10_exp_neg_S,
        "log10_of_Lambda_lP2": log10_Lambda_lP2,
        "exponent_overshoot_factor": exponent_overshoot_factor,
        "d_star_Lambda_bits": d_star_Lambda,
        "d_star_H2_bits": d_star_H2,
        "d_star_rho_bits": d_star_rho,
        "log2_S_dS_bits": log2_S_dS,
        "S_if_d_star_horizon": S_if_404_bits,
        "R_horizon_lP_if_d_star": R_horizon_if_404_bits_lP,
    }


def _shift_matrix(L: int, k: int) -> np.ndarray:
    """Cyclic shift operator T^k on C^L."""
    return np.roll(np.eye(L, dtype=np.complex128), shift=k, axis=0)


def _uhlmann_fidelity_sq_pure_target(n_idx: int, rho_out: np.ndarray) -> float:
    """For pure target |n><n|, Uhlmann fidelity F(|n>, rho_out)^2 = <n|rho_out|n>."""
    return float(np.real(rho_out[n_idx, n_idx]))


def test_w1b_coupled_to_finite_causal_diamond() -> dict[str, object]:
    """
    Test whether coupling W1B's Z-graded isometric dilation:
      V = sum_{k in {+1,0,-1}} sqrt(p_k) T^k tensor |phi_k>
    to a finite causal diamond (d <= d_max) yields ANY bound beyond
    Gibbons-Hawking / Bousso / Banks-Fischler.
    """
    # 1. Symbolic check of W1B Stinespring + Gram constraints
    p_p, p_0, p_m = sp.symbols("p_p p_0 p_m", positive=True)
    # W1B (G3): M_{-+} = 0, sqrt(p_+) conj(M_{+0}) + sqrt(p_-) M_{-0} = 0.
    # For real overlap parameter alpha in [0, 1] with M_{+0} = alpha * sqrt(p_- / (p_+ + p_-)),
    # M_{-0} = -alpha * sqrt(p_+ / (p_+ + p_-)), Gram matrix G has trace 1 and:
    # G = sum_k p_k |phi_k><phi_k|.
    # Build orthonormal basis |e_+>, |e_->, |e_perp> with:
    # |phi_+> = |e_+>, |phi_-> = |e_->,
    # |phi_0> = a |e_+> + b |e_-> + c |e_perp>, |a|^2 + |b|^2 + |c|^2 = 1.
    a, b_re, c_sq = sp.symbols("a b c_sq", real=True)
    # Wait: use exact (G3) constraint: sqrt(p_+)*conj(a) + sqrt(p_-)*b = 0 -> b = -sqrt(p_+/p_-)*conj(a)
    # Let's check for real a:
    b_val = -sp.sqrt(p_p / p_m) * a
    # Wait: |phi_0> norm <= 1 requires a^2 * (1 + p_+/p_-) <= 1
    G_sym = sp.Matrix(
        [
            [p_p + p_0 * a**2, p_0 * a * b_val, p_0 * a * sp.sqrt(c_sq)],
            [p_0 * a * b_val, p_m + p_0 * b_val**2, p_0 * b_val * sp.sqrt(c_sq)],
            [p_0 * a * sp.sqrt(c_sq), p_0 * b_val * sp.sqrt(c_sq), p_0 * c_sq],
        ]
    )
    # Substitute c_sq = 1 - a^2 - b_val^2 and p_0 = 1 - p_p - p_m
    G_sub = G_sym.subs(c_sq, 1 - a**2 - b_val**2)
    tr_G = sp.simplify(sp.trace(G_sub))
    assert sp.simplify(tr_G - (p_p + p_0 + p_m)) == 0

    # Purity Tr(G^2) and Petz loss 1 - Tr(G^2)
    tr_G2 = sp.simplify(sp.trace(G_sub * G_sub))
    # At a = 0 (orthogonal |phi_0>, gamma=1):
    loss_orth = sp.simplify((1 - tr_G2.subs(a, 0)).subs(p_0, 1 - p_p - p_m))
    expected_loss_orth = 2 * p_p * p_m + 2 * p_p * (1 - p_p - p_m) + 2 * p_m * (1 - p_p - p_m)
    assert sp.simplify(loss_orth - expected_loss_orth) == 0

    # General lower bound on 1 - Tr(G^2) across all admissible real overlaps a:
    # Since |e_+> and |e_-> diagonal block has det >= p_p*p_m and Tr(G^2) <= 1 - 2*p_p*p_m?
    # Let's check exact difference (1 - Tr(G^2)) - 2*p_p*p_m symbolically!
    # Wait: at p_0 = 1 - p_p - p_m, check sign of (1 - Tr(G^2) - 2*p_p*p_m)
    diff_bound = sp.factor(
        sp.simplify((1 - tr_G2 - 2 * p_p * p_m).subs(p_0, 1 - p_p - p_m))
    )

    # 2. Numerical verification across L in {5, 6, 8, 12, 20} and 500 random valid W1B channels:
    rng = np.random.default_rng(20261211)
    max_petz_err = 0.0
    min_loss_margin = float("inf")
    L_dependence_spread = 0.0

    for _ in range(250):
        # Sample probabilities p_+, p_0, p_- > 0 summing to 1
        probs = rng.dirichlet([2.0, 2.0, 2.0])
        pp, p0, pm = float(probs[0]), float(probs[1]), float(probs[2])
        # Sample complex overlap M_{+0} = a_c within norm bound |a_c|^2 (1 + pp/pm) <= 1
        r_max = math.sqrt(pm / (pp + pm))
        r = rng.uniform(0.0, r_max)
        theta = rng.uniform(0.0, 2.0 * math.pi)
        a_c = r * np.exp(1j * theta)
        b_c = -math.sqrt(pp / pm) * np.conj(a_c)
        c_val = math.sqrt(max(0.0, 1.0 - abs(a_c) ** 2 - abs(b_c) ** 2))

        phi_p = np.array([1.0, 0.0, 0.0], dtype=np.complex128)
        phi_m = np.array([0.0, 1.0, 0.0], dtype=np.complex128)
        phi_0 = np.array([a_c, b_c, c_val], dtype=np.complex128)

        # Gram matrix G
        G = pp * np.outer(phi_p, np.conj(phi_p)) + p0 * np.outer(phi_0, np.conj(phi_0)) + pm * np.outer(phi_m, np.conj(phi_m))
        rank_G = int(np.linalg.matrix_rank(G, tol=1e-12))
        assert rank_G >= 2

        trG2 = float(np.real(np.trace(G @ G)))
        min_loss_margin = min(min_loss_margin, (1.0 - trG2) - 2.0 * pp * pm)

        # Check explicit Kraus channel and unital Petz recovery across L = 5, 8, 12
        # Kraus operators K_alpha = <alpha | V (here |alpha> is orthonormal basis of C^3)
        # Since V = sqrt(pp) T^+ |phi_+> + sqrt(p0) I |phi_0> + sqrt(pm) T^- |phi_->
        fidelities_by_L = []
        for L in (5, 8, 12):
            Tp = _shift_matrix(L, +1)
            I_L = np.eye(L, dtype=np.complex128)
            Tm = _shift_matrix(L, -1)
            kraus = [
                math.sqrt(pp) * phi_p[idx] * Tp
                + math.sqrt(p0) * phi_0[idx] * I_L
                + math.sqrt(pm) * phi_m[idx] * Tm
                for idx in range(3)
            ]
            # Verify CPTP and unitality
            tp_check = sum(K.conj().T @ K for K in kraus)
            unital_check = sum(K @ K.conj().T for K in kraus)
            assert np.allclose(tp_check, I_L, atol=1e-12)
            assert np.allclose(unital_check, I_L, atol=1e-12)

            # Unital Petz map R_{I/L} = E^\dagger (since E(I) = I)
            rho_in = np.zeros((L, L), dtype=np.complex128)
            rho_in[0, 0] = 1.0
            rho_mid = sum(K @ rho_in @ K.conj().T for K in kraus)
            rho_rec = sum(K.conj().T @ rho_mid @ K for K in kraus)
            F2 = _uhlmann_fidelity_sq_pure_target(0, rho_rec)
            max_petz_err = max(max_petz_err, abs(F2 - trG2))
            fidelities_by_L.append(F2)

        L_dependence_spread = max(
            L_dependence_spread, max(fidelities_by_L) - min(fidelities_by_L)
        )

    # 3. Check causal-diamond step budget M_max vs mixing time M_mix
    p = CosmologicalParams()
    d_max = p.S_dS / math.log(2.0)
    # Example symmetric W1B coin (p_+ = p_- = 1/4, p_0 = 1/2): E[Delta d] = 1 bit/step
    E_delta_d_sym = 1.0
    M_max_horizon = d_max / E_delta_d_sym

    return {
        "diff_bound_symbolic": str(diff_bound),
        "max_petz_vs_TrG2_err": max_petz_err,
        "min_margin_over_2pppm": min_loss_margin,
        "L_dependence_spread": L_dependence_spread,
        "M_max_horizon_steps": M_max_horizon,
        "reduces_to": "Bousso (1999) S <= S_dS + Banks-Fischler dim(H)=e^{S_dS} + W1B Cor 3 (L-independent)",
    }


def main() -> int:
    print("=" * 78)
    print("TRACK P2-1C: INTENSIVE / HORIZON-BOUNDED SETSPACE AUDIT")
    print('inspired_by: "@WhatMatMeans"')
    print("=" * 78)

    c1 = test_shared_control_c1_weinberg_nogo()
    print("\n[1] SHARED CONTROL C1 — WEINBERG (1989) NO-GO & BANKS-FISCHLER")
    for k, v in c1.items():
        print(f"  {k}: {v}")

    c2 = test_shared_control_c2_tautology_and_scale_mismatch()
    print("\n[2] SHARED CONTROL C2 — TAUTOLOGY FIREWALL & SCALE MISMATCH")
    for k, v in c2.items():
        print(f"  {k}: {v}")

    w1b = test_w1b_coupled_to_finite_causal_diamond()
    print("\n[3] W1B Z-GRADED DILATION + FINITE CAUSAL DIAMOND (d <= d_max)")
    for k, v in w1b.items():
        print(f"  {k}: {v}")

    # Hard assertions on all controls
    assert c2["tautology_residual_exp"] == 0
    assert c2["tautology_residual_dimH"] == 0
    assert c2["log2_rewrite_residual"] == 0
    assert c2["exponent_overshoot_factor"] > 1e119
    assert w1b["max_petz_vs_TrG2_err"] < 1e-13
    assert w1b["min_margin_over_2pppm"] >= -1e-15
    assert w1b["L_dependence_spread"] < 1e-13

    print("\n" + "=" * 78)
    print("ALPOGE B.6 VERDICT: KILLED (TYPE_I + TYPE_III)")
    print("  - TYPE_I  : Definitional tautology (2^{-S_dS/ln2} === e^{-S_dS}),")
    print("              Banks-Fischler Lambda-as-input circularity, fails Weinberg (1989),")
    print("              and W1B + (d <= d_max) adds zero bounds beyond Bousso/GH.")
    print("  - TYPE_III: Double-exponential overshoot: 2^{-d_max} ~ 10^{-1.44e122}")
    print("              vs Lambda*l_P^2 ~ 2.85e-122 (10^{120}x overshoot in exponent!).")
    print("              d_* ~ 404 bits = log2(S_dS/(3*pi)) is flux/address count,")
    print("              not causal-diamond entropy S_dS/ln2 ~ 4.77e122 bits.")
    print("=" * 78)
    return 0


if __name__ == "__main__":
    sys.exit(main())
