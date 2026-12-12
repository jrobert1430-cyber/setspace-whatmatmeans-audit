#!/usr/bin/env python3
"""
Phase 3, Track 3a: Realistic QPU Hardware Stress Test
(Asymmetric T1 Readout + M3 Mitigation + Qutrit |2> Leakage + IBM Heron Heavy-Hex SWAP Routing)

Provenance & Attribution (Hard Rule #0):
  inspired_by: "@WhatMatMeans"
  Originated from the "Setspace extension of the Standard Model" schematic
  created by @WhatMatMeans (n = 2*N_CS, x_mu = (n_mu, d_mu),
  Q_Set = mu - n - d + 1 = 0, expanding 2^d ancillary Hilbert space).

Execution Policy:
  - Strictly local simulation (Engine 1: exact 7-qubit 128x128 density matrix;
    Engine 2: batched 7-qutrit 3^7=2187 Kraus-trajectory Monte Carlo).
  - submit_to_cloud = False. frontier_calls == 0. ZERO cloud or QPU spend.
  - Pre-registered Gate 0D: Delta_LA > 0 AND SNR_LA >= 2.0 at N_shots = 4096 for M = 1..3.
"""

from __future__ import annotations

import argparse
from collections import deque
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass, replace
import json
import math
import os
import pathlib
import time
from typing import Any

import numpy as np


# ---------------------------------------------------------------------------
# Circuit & Physics Constants
# ---------------------------------------------------------------------------

N_QUBITS = 7  # Logical: 0..3 -> m[0..3], 4 -> c[0], 5 -> a[0], 6 -> a[1]
LOGICAL_NAMES = ("m[0]", "m[1]", "m[2]", "m[3]", "c[0]", "a[0]", "a[1]")
N_SITES = 4
M_MASS = 0.25
G_COUP = 1.0
A_LAT = 1.0
SIGNS_K = [(-1.0) ** k for k in range(N_SITES)]
NEEL_IDX = 0b1010

# Unrouted logical spine edges (matching P2-2A)
LOGICAL_HW_EDGES: tuple[tuple[int, int], ...] = (
    (0, 1),
    (1, 2),
    (2, 3),
    (1, 4),
    (4, 5),
    (5, 6),
)
MATTER_LOGICAL_EDGES: tuple[tuple[int, int], ...] = ((0, 1), (1, 2), (2, 3))

# Powers of 3 for 7-qutrit indexing (q0 is MSB, stride 3^(6-q))
POW3 = tuple(3 ** (N_QUBITS - 1 - q) for q in range(N_QUBITS))
DIM_QUBIT = 1 << N_QUBITS       # 128
DIM_QUTRIT = 3 ** N_QUBITS      # 2187


# ---------------------------------------------------------------------------
# IBM Heron Heavy-Hex Topology & Explicit SWAP Router
# ---------------------------------------------------------------------------

def build_heron_heavy_hex_37q() -> tuple[int, list[tuple[int, int]]]:
    """
    Construct a 37-qubit IBM Heron heavy-hex lattice patch (2 rows of hexagons):
      Row 0:  0 -  1 -  2 -  3 -  4 -  5 -  6 -  7 -  8 -  9 - 10
      Bridges (R0<->R1): 0-11-14, 4-12-18, 8-13-22
      Row 1: 14 - 15 - 16 - 17 - 18 - 19 - 20 - 21 - 22 - 23 - 24
      Bridges (R1<->R2): 16-25-28, 20-26-32, 24-27-36
      Row 2: 28 - 29 - 30 - 31 - 32 - 33 - 34 - 35 - 36
    Properties verified: bipartite, max degree = 3, zero adjacent deg-3 nodes, min cycle = 12.
    """
    edges: list[tuple[int, int]] = []
    # Row 0 (0..10)
    for u in range(10):
        edges.append((u, u + 1))
    # Row 0 <-> Row 1 bridges
    edges.extend([(0, 11), (11, 14), (4, 12), (12, 18), (8, 13), (13, 22)])
    # Row 1 (14..24)
    for u in range(14, 24):
        edges.append((u, u + 1))
    # Row 1 <-> Row 2 bridges
    edges.extend([(16, 25), (25, 28), (20, 26), (26, 32), (24, 27), (27, 36)])
    # Row 2 (28..36)
    for u in range(28, 36):
        edges.append((u, u + 1))

    n_nodes = 37
    _verify_heavy_hex_invariants(n_nodes, edges)
    return n_nodes, edges


def _verify_heavy_hex_invariants(n_nodes: int, edges: list[tuple[int, int]]) -> None:
    adj: list[list[int]] = [[] for _ in range(n_nodes)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    degs = [len(a) for a in adj]
    assert max(degs) == 3, f"Expected max degree 3, got {max(degs)}"
    # No two degree-3 vertices adjacent (characteristic of heavy-hex)
    for u, v in edges:
        assert not (degs[u] == 3 and degs[v] == 3), f"Adjacent deg-3 nodes {(u, v)}"
    # Bipartite check via BFS 2-coloring
    color = [-1] * n_nodes
    for s in range(n_nodes):
        if color[s] != -1:
            continue
        color[s] = 0
        q = deque([s])
        while q:
            cur = q.popleft()
            for nb in adj[cur]:
                if color[nb] == -1:
                    color[nb] = 1 - color[cur]
                    q.append(nb)
                else:
                    assert color[nb] != color[cur], "Graph is not bipartite!"


HERON_N_PHYS, HERON_EDGES = build_heron_heavy_hex_37q()
HERON_EDGE_SET = {tuple(sorted(e)) for e in HERON_EDGES}
HERON_ADJ: dict[int, list[int]] = {i: [] for i in range(HERON_N_PHYS)}
for _u, _v in HERON_EDGES:
    HERON_ADJ[_u].append(_v)
    HERON_ADJ[_v].append(_u)

# Optimal heavy-hex layout: places m[1] on degree-3 hub 18, c[0] on bridge 12, a[0] on deg-3 hub 4
HERON_LAYOUT_OPTIMAL_HUB: dict[int, int] = {
    0: 17,  # m[0]
    1: 18,  # m[1] (deg-3 hub: 17, 19, 12)
    2: 19,  # m[2]
    3: 20,  # m[3]
    4: 12,  # c[0]
    5: 4,   # a[0] (deg-3 hub: 3, 5, 12)
    6: 5,   # a[1]
}

# Naive 1D linear placement along Row 0 (demonstrates layout sensitivity)
HERON_LAYOUT_LINEAR: dict[int, int] = {
    0: 0,
    1: 1,
    2: 2,
    3: 3,
    4: 4,
    5: 5,
    6: 6,
}


def shortest_path_bfs(src: int, dst: int, adj: dict[int, list[int]]) -> list[int]:
    if src == dst:
        return [src]
    parent = {src: -1}
    q = deque([src])
    while q:
        cur = q.popleft()
        for nb in adj[cur]:
            if nb not in parent:
                parent[nb] = cur
                if nb == dst:
                    path = [dst]
                    while parent[path[-1]] != -1:
                        path.append(parent[path[-1]])
                    path.reverse()
                    return path
                q.append(nb)
    raise RuntimeError(f"Disconnected nodes {src}, {dst}")


# ---------------------------------------------------------------------------
# Scheduled Circuit Intermediate Representation (Logical + Routed)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class GateOp:
    """
    Elementary operation on logical qubits (0..6) plus physical chip & slot coordinates.
    """
    kind: str
    op_name: str
    q1: int
    q2: int = -1
    angle: float = 0.0
    p1: int = -1
    p2: int = -1
    s1: int = -1
    s2: int = -1
    no_1q_noise: bool = False
    is_swap_decomposed: bool = False


@dataclass
class CompiledCycle:
    cycle_idx: int
    ops: list[GateOp]
    logical_2q_count: int
    swaps_inserted: int
    routed_2q_count: int
    routed_2q_depth: int
    layers: list[list[GateOp]]
    op_spectator_pairs: list[tuple[tuple[int, int], ...]]
    end_phys_of: dict[int, int]
    start_slot_of_log: tuple[int, ...]
    end_slot_of_log: tuple[int, ...]


def schwinger_pauli_coeffs(theta: float) -> tuple[list[float], dict[tuple[int, int], float]]:
    z_coeff = [0.0] * N_SITES
    zz_coeff = {(0, 1): 0.0, (0, 2): 0.0, (1, 2): 0.0}
    for k in range(N_SITES):
        z_coeff[k] += 0.5 * M_MASS * SIGNS_K[k]
    w = 0.5 * (G_COUP ** 2) * A_LAT
    for j in range(N_SITES - 1):
        c_j = theta / (2.0 * math.pi) + sum(0.5 * SIGNS_K[k] for k in range(j + 1))
        for k in range(j + 1):
            z_coeff[k] += w * c_j
        for k1 in range(j + 1):
            for k2 in range(k1 + 1, j + 1):
                zz_coeff[(k1, k2)] += w * 0.5
    return z_coeff, zz_coeff


def cycle_schedule(cycle_idx: int) -> tuple[float, float]:
    return math.pi * (0.5 + 0.4 * cycle_idx), 0.65 + 0.45 * cycle_idx


def generate_logical_cycle_ops(
    cycle_idx: int,
    variant: str,
    native_ms: bool,
    theta_c: float = 0.5 * math.pi,
    skip_trotter: bool = False,
) -> list[GateOp]:
    """Build exact logical gate sequence for one Setspace Schwinger cycle."""
    th_t, dt_t = cycle_schedule(cycle_idx)
    zc, zzc = schwinger_pauli_coeffs(th_t)
    hop_ang = dt_t / (2.0 * A_LAT)
    links = [(0, 1), (2, 3), (1, 2)]
    zz_pairs = [(0, 1), (0, 2), (1, 2)]
    ops: list[GateOp] = []

    def add_diag(sgn: float) -> None:
        if sgn > 0:
            for q in range(N_SITES):
                ops.append(GateOp("1q", "rz", q, angle=sgn * 2.0 * zc[q] * dt_t, no_1q_noise=True))
            for q1, q2 in zz_pairs:
                ang = sgn * 2.0 * zzc[(q1, q2)] * dt_t
                if native_ms:
                    ops.append(GateOp("rzz", "rzz", q1, q2, angle=ang))
                else:
                    ops.append(GateOp("cx", "cx", q1, q2))
                    ops.append(GateOp("1q", "rz", q2, angle=ang, no_1q_noise=True))
                    ops.append(GateOp("cx", "cx", q1, q2))
        else:
            for q1, q2 in reversed(zz_pairs):
                ang = sgn * 2.0 * zzc[(q1, q2)] * dt_t
                if native_ms:
                    ops.append(GateOp("rzz", "rzz", q1, q2, angle=ang))
                else:
                    ops.append(GateOp("cx", "cx", q1, q2))
                    ops.append(GateOp("1q", "rz", q2, angle=ang, no_1q_noise=True))
                    ops.append(GateOp("cx", "cx", q1, q2))
            for q in range(N_SITES):
                ops.append(GateOp("1q", "rz", q, angle=sgn * 2.0 * zc[q] * dt_t, no_1q_noise=True))

    def add_hop(sgn: float) -> None:
        order = links if sgn > 0 else list(reversed(links))
        for q1, q2 in order:
            ops.append(GateOp("1q", "rx", q1, angle=-0.5 * math.pi))
            ops.append(GateOp("1q", "rz", q1, angle=-0.5 * math.pi, no_1q_noise=True))
            ops.append(GateOp("cx", "cx", q1, q2))
            ops.append(GateOp("1q", "ry", q1, angle=-sgn * hop_ang))
            ops.append(GateOp("1q", "ry", q2, angle=-sgn * hop_ang))
            ops.append(GateOp("cx", "cx", q1, q2))
            ops.append(GateOp("1q", "rz", q1, angle=+0.5 * math.pi, no_1q_noise=True))
            ops.append(GateOp("1q", "rx", q1, angle=+0.5 * math.pi))

    if not skip_trotter:
        add_diag(+1.0)
        add_hop(+1.0)

    # Setspace / Null C1 coin-matter-ancilla coupling
    ops.append(GateOp("1q", "ry", 4, angle=theta_c))
    ops.append(GateOp("1q", "h", 1))
    ops.append(GateOp("cx", "cx", 4, 1))
    ops.append(GateOp("1q", "h", 1))
    if variant == "setspace":
        ops.append(GateOp("cx", "cx", 4, 5))
        ops.append(GateOp("cx", "cx", 5, 6))
    elif variant == "null_c1":
        ops.append(GateOp("1q", "x", 4))
        ops.append(GateOp("cx", "cx", 4, 5))
        ops.append(GateOp("1q", "x", 4))
        ops.append(GateOp("cx", "cx", 4, 6))
    else:
        raise ValueError(f"Unknown variant: {variant}")

    if not skip_trotter:
        add_hop(-1.0)
        add_diag(-1.0)

    ops.append(GateOp("mcmr", "mcmr", 4))
    return ops


def compile_and_route_cycles(
    max_M: int,
    variant: str,
    topology: str,
    native_ms: bool,
    skip_trotter: bool = False,
) -> list[CompiledCycle]:
    """
    Compile M=1..max_M cycles for either:
      - 'all_to_all' (H2-1, 0 SWAPs)
      - 'logical_unrouted' (P2-2A baseline Heron unrouted 27 CX/cyc)
      - 'heron_optimal_hub' (IBM Heron 37q heavy-hex, m[1] on deg-3 hub, explicit SWAP routing + CZ compilation)
      - 'heron_linear' (IBM Heron 37q heavy-hex, naive 1D chain layout, explicit SWAP routing + CZ compilation)
    """
    if topology == "heron_optimal_hub":
        init_map = dict(HERON_LAYOUT_OPTIMAL_HUB)
        use_heavy_hex = True
    elif topology == "heron_linear":
        init_map = dict(HERON_LAYOUT_LINEAR)
        use_heavy_hex = True
    elif topology in ("all_to_all", "logical_unrouted"):
        init_map = {q: q for q in range(N_QUBITS)}
        use_heavy_hex = False
    else:
        raise ValueError(f"Unknown topology: {topology}")

    phys_of = dict(init_map)
    log_of: dict[int, int] = {p: q for q, p in phys_of.items()}
    slot_of_phys: dict[int, int] = {init_map[q]: q for q in range(N_QUBITS)}

    compiled: list[CompiledCycle] = []

    for cyc in range(1, max_M + 1):
        start_slots = tuple(slot_of_phys[phys_of[q]] for q in range(N_QUBITS))
        raw_ops = generate_logical_cycle_ops(cyc, variant=variant, native_ms=native_ms, skip_trotter=skip_trotter)
        logical_2q = sum(1 for g in raw_ops if g.kind in ("cx", "rzz", "cz"))
        routed_ops: list[GateOp] = []
        spectators_list: list[tuple[tuple[int, int], ...]] = []
        swaps_ins = 0

        def current_spectators(q1: int, q2: int) -> tuple[tuple[int, int], ...]:
            if not use_heavy_hex:
                edges = LOGICAL_HW_EDGES
                out = []
                for u, v in edges:
                    if (u in (q1, q2)) != (v in (q1, q2)):
                        out.append((slot_of_phys[phys_of[u]], slot_of_phys[phys_of[v]]))
                return tuple(out)
            p1, p2 = phys_of[q1], phys_of[q2]
            out_hh: list[tuple[int, int]] = []
            for nb in HERON_ADJ[p1]:
                if nb != p2 and nb in log_of:
                    out_hh.append((slot_of_phys[p1], slot_of_phys[nb]))
            for nb in HERON_ADJ[p2]:
                if nb != p1 and nb in log_of:
                    out_hh.append((slot_of_phys[p2], slot_of_phys[nb]))
            return tuple(out_hh)

        def emit_native_cx(c_log: int, t_log: int, is_swap: bool) -> None:
            pc, pt = phys_of[c_log], phys_of[t_log]
            sc, st = slot_of_phys[pc], slot_of_phys[pt]
            if use_heavy_hex:
                routed_ops.append(GateOp("1q", "h", t_log, p1=pt, s1=st, no_1q_noise=False, is_swap_decomposed=is_swap))
                spectators_list.append(())
                routed_ops.append(GateOp("cz", "cz", c_log, t_log, p1=pc, p2=pt, s1=sc, s2=st, is_swap_decomposed=is_swap))
                spectators_list.append(current_spectators(c_log, t_log))
                routed_ops.append(GateOp("1q", "h", t_log, p1=pt, s1=st, no_1q_noise=False, is_swap_decomposed=is_swap))
                spectators_list.append(())
            else:
                routed_ops.append(GateOp("cx", "cx", c_log, t_log, p1=pc, p2=pt, s1=sc, s2=st, is_swap_decomposed=is_swap))
                spectators_list.append(current_spectators(c_log, t_log))

        def do_phys_swap(pa: int, pb: int) -> None:
            """Insert SWAP between adjacent physical qubits pa and pb (3 CX = 3 CZ + 6 H)."""
            nonlocal swaps_ins
            swaps_ins += 1
            qa = log_of.get(pa, -1)
            qb = log_of.get(pb, -1)
            if qa != -1 and qb != -1:
                emit_native_cx(qa, qb, is_swap=True)
                emit_native_cx(qb, qa, is_swap=True)
                emit_native_cx(qa, qb, is_swap=True)
                phys_of[qa], phys_of[qb] = pb, pa
                log_of[pa], log_of[pb] = qb, qa
            else:
                raise RuntimeError(f"Unexpected SWAP across unoccupied qubit ({pa}, {pb})")

        for idx_op, op in enumerate(raw_ops):
            if op.kind == "1q":
                p1 = phys_of[op.q1]
                routed_ops.append(GateOp("1q", op.op_name, op.q1, angle=op.angle, p1=p1, s1=slot_of_phys[p1], no_1q_noise=op.no_1q_noise))
                spectators_list.append(())
            elif op.kind == "mcmr":
                routed_ops.append(op)
                spectators_list.append(())
            elif op.kind in ("cx", "rzz", "cz"):
                if not use_heavy_hex:
                    p1, p2 = phys_of[op.q1], phys_of[op.q2]
                    routed_ops.append(GateOp(op.kind, op.op_name, op.q1, op.q2, angle=op.angle, p1=p1, p2=p2, s1=slot_of_phys[p1], s2=slot_of_phys[p2]))
                    spectators_list.append(current_spectators(op.q1, op.q2))
                else:
                    # Heavy-hex explicit routing: check if (phys_of[q1], phys_of[q2]) is an edge
                    p1, p2 = phys_of[op.q1], phys_of[op.q2]
                    if tuple(sorted((p1, p2))) not in HERON_EDGE_SET:
                        # Restrict routing subgraph to occupied active qubits (keeps 7q patch self-contained)
                        occupied_adj = {
                            p: [nb for nb in HERON_ADJ[p] if nb in log_of]
                            for p in log_of
                        }
                        path = shortest_path_bfs(p1, p2, occupied_adj)
                        # Look ahead at next 2Q gate to decide whether to move q1 toward q2 or q2 toward q1
                        next_pair = None
                        for fut in raw_ops[idx_op + 1 :]:
                            if fut.kind in ("cx", "rzz", "cz") and (fut.q1, fut.q2) != (op.q1, op.q2):
                                next_pair = (fut.q1, fut.q2)
                                break
                        # Default: step q1 along path up to path[-2]
                        # Evaluate distance score for moving q1 to path[-2] vs moving q2 to path[1]
                        move_q1 = True
                        if len(path) == 3 and next_pair is not None:
                            # Test cost of having q1 at path[1] vs q2 at path[1] for next_pair
                            mid = path[1]
                            q_mid = log_of[mid]
                            # Option A: swap q1 with q_mid -> q1 moves to mid, q_mid moves to p1
                            # Option B: swap q2 with q_mid -> q2 moves to mid, q_mid moves to p2
                            def dist_after(swap_a: int, swap_b: int) -> int:
                                tmp_phys = dict(phys_of)
                                qa_, qb_ = log_of[swap_a], log_of[swap_b]
                                tmp_phys[qa_], tmp_phys[qb_] = swap_b, swap_a
                                return len(shortest_path_bfs(tmp_phys[next_pair[0]], tmp_phys[next_pair[1]], occupied_adj))
                            if dist_after(p2, mid) < dist_after(p1, mid):
                                move_q1 = False
                        if move_q1:
                            for k in range(len(path) - 2):
                                do_phys_swap(path[k], path[k + 1])
                        else:
                            for k in range(len(path) - 1, 1, -1):
                                do_phys_swap(path[k], path[k - 1])

                    assert tuple(sorted((phys_of[op.q1], phys_of[op.q2]))) in HERON_EDGE_SET
                    emit_native_cx(op.q1, op.q2, is_swap=False)
            else:
                raise ValueError(f"Unknown op kind: {op.kind}")

        q_2q_depth = [0] * N_QUBITS
        max_2q_depth = 0
        layers_dict: dict[int, list[GateOp]] = {}
        for g in routed_ops:
            if g.kind in ("cx", "cz", "rzz"):
                d = max(q_2q_depth[g.s1], q_2q_depth[g.s2]) + 1
                q_2q_depth[g.s1] = d
                q_2q_depth[g.s2] = d
                max_2q_depth = max(max_2q_depth, d)
                layers_dict.setdefault(d, []).append(g)

        routed_2q_cnt = sum(1 for g in routed_ops if g.kind in ("cx", "cz", "rzz"))
        layers = [layers_dict[d] for d in sorted(layers_dict.keys())]
        end_slots = tuple(slot_of_phys[phys_of[q]] for q in range(N_QUBITS))
        compiled.append(
            CompiledCycle(
                cycle_idx=cyc,
                ops=routed_ops,
                logical_2q_count=logical_2q,
                swaps_inserted=swaps_ins,
                routed_2q_count=routed_2q_cnt,
                routed_2q_depth=max_2q_depth,
                layers=layers,
                op_spectator_pairs=spectators_list,
                end_phys_of=dict(phys_of),
                start_slot_of_log=start_slots,
                end_slot_of_log=end_slots,
            )
        )

    return compiled


# ---------------------------------------------------------------------------
# Noise Profile Specification (P3-3a Extended)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class NoiseProfileP3:
    name: str
    native_ms: bool
    topology: str  # 'all_to_all', 'logical_unrouted', 'heron_optimal_hub', 'heron_linear'
    p1q: float
    p2q: float
    p_mcmr: float  # Used for legacy symmetric p_rst = 0.5*p_mcmr (and p_ro if asym not set)
    # Asymmetric T1 readout errors: P(0|1) and P(1|0)
    p01_ro: float = 0.0
    p10_ro: float = 0.0
    p_rst: float | None = None  # If None, defaults to 0.5 * p_mcmr
    # Coherent ZZ crosstalk (radians)
    theta_zz_2q: float = 0.0
    theta_zz_mcmr: float = 0.0
    # Systematic fractional over-rotation
    eps_1q: float = 0.0
    eps_2q: float = 0.0
    # Decoherence T1, T2 and gate/MCMR durations (seconds)
    t1: float = math.inf
    t2: float = math.inf
    t_2q: float = 0.0
    t_mcmr: float = 0.0
    # Dynamical decoupling during MCMR: 'none', 'xy4_uniform', 'xy4_staggered'
    dd_mode: str = "none"
    theta_z_static_mcmr: float = 0.0
    # Qutrit |2> leakage parameters
    leak_model: str = "transmon_cz"  # 'transmon_cz' or 'ion_ms'
    l1_2q: float = 0.0               # Average computational -> |2> leakage per 2Q gate
    l2_seep: float = 0.0             # Seepage probability per 2Q gate from leaked subspace
    p_read_1_given_2: float = 1.0    # |2> misassigned as '1' during readout
    p_leak_reset: float = 0.0        # Prob standard reset clears |2> -> |0> (0.0 = stuck in |2>)
    gamma21_factor: float = 2.0      # Transmon |2>->|1> T1 multiplier (2.0 for transmon, 0.0 for ion clock)
    # Leakage mitigation ablations
    lru_ancilla_eff: float = 0.0     # Ancilla LRU (DQLR) efficiency during MCMR reset (0..1)
    lru_matter_eff: float = 0.0      # Matter LRU efficiency at cycle end (0..1)
    heralded_erasure_eff: float = 0.0  # Erasure detection efficiency on |2> (0..1)
    # Controls
    skip_trotter: bool = False
    # Use native CZ (ZZ over-rotation) vs legacy CR/ECR (ZX over-rotation) on non-MS hardware
    cz_native_overrot: bool = True
    # Use parallel 2Q layer timing (depth_2q * t_2q) vs sequential (n_2q * t_2q) for T1/T2
    parallel_2q_timing: bool = False


def get_p_rst(prof: NoiseProfileP3) -> float:
    return (0.5 * prof.p_mcmr) if prof.p_rst is None else prof.p_rst


def heron_zz_angles(nu_zz_hz: float, t_2q: float = 68e-9, t_mcmr: float = 1.2e-6) -> tuple[float, float]:
    return 2.0 * math.pi * nu_zz_hz * t_2q, 2.0 * math.pi * nu_zz_hz * t_mcmr


# ---------------------------------------------------------------------------
# Readout Confusion Matrix & M3 / Inverse-Confusion Mitigation + Delta-Method Var
# ---------------------------------------------------------------------------

def build_readout_matrix_2x2(p01: float, p10: float) -> np.ndarray:
    """C[obs, true] = P(obs | true)."""
    return np.array([[1.0 - p10, p01], [p10, 1.0 - p01]], dtype=np.float64)


def compute_raw_and_m3_from_joint_table(
    joint_obs: np.ndarray,
    M: int,
    p01_cal: float,
    p10_cal: float,
    n_shots: int,
) -> dict[str, float]:
    """
    Given exact joint probability table `joint_obs` of shape (2*M + 1, 16), where
    axis 0 is `k_a` (number of '1' bits in the 2*M ancilla outcomes a_hist) and
    axis 1 is `m_idx` (4-bit observed final matter outcome 0..15):
      - Computes exact RAW Delta_LA and per-shot variance.
      - Computes exact M3 / inverse-confusion mitigated Delta_LA and exact
        delta-method shot-noise variance Var(nabla g . W) / n_shots.
    """
    assert joint_obs.shape == (2 * M + 1, 16)
    tot = float(np.sum(joint_obs))
    assert abs(tot - 1.0) < 1e-7, f"Joint table sum != 1: {tot}"

    # --- Raw metrics ---
    p_zero_raw = float(np.sum(joint_obs[0, :]))
    p_nz_raw = float(np.sum(joint_obs[1:, :]))
    l0_raw = float(joint_obs[0, NEEL_IDX] / p_zero_raw) if p_zero_raw > 1e-12 else 0.0
    l1_raw = float(np.sum(joint_obs[1:, NEEL_IDX]) / p_nz_raw) if p_nz_raw > 1e-12 else 0.0
    d_la_raw = l0_raw - l1_raw
    var_scaled_raw = (
        (l0_raw * (1.0 - l0_raw)) / max(p_zero_raw, 1e-12)
        + (l1_raw * (1.0 - l1_raw)) / max(p_nz_raw, 1e-12)
    )
    se_shot_raw = math.sqrt(var_scaled_raw / n_shots)

    # --- M3 / Inverse-confusion linear mitigation + exact delta-method variance ---
    C_cal = build_readout_matrix_2x2(p01_cal, p10_cal)
    C_inv = np.linalg.inv(C_cal)
    # Dual weights for ancilla bitstring having all 2M bits == 0, given k_a observed '1's:
    u00, u01 = C_inv[0, 0], C_inv[0, 1]
    ka_arr = np.arange(2 * M + 1, dtype=np.int64)
    w_z = (u00 ** (2 * M - ka_arr)) * (u01 ** ka_arr)  # shape (2M+1,)

    # Dual weights for matter bitstring == NEEL_IDX (1, 0, 1, 0):
    w_n = np.empty(16, dtype=np.float64)
    neel_bits = ((NEEL_IDX >> 3) & 1, (NEEL_IDX >> 2) & 1, (NEEL_IDX >> 1) & 1, NEEL_IDX & 1)
    for m_idx in range(16):
        val = 1.0
        for bit_pos in range(4):
            obs_b = (m_idx >> (3 - bit_pos)) & 1
            val *= C_inv[neel_bits[bit_pos], obs_b]
        w_n[m_idx] = val

    # Grid of weights on (k_a, m_idx): W_A = w_z * w_n, W_B = w_z, W_C = (1 - w_z) * w_n
    WZ = w_z[:, None]
    WN = w_n[None, :]
    W_A = WZ * WN
    W_B = np.broadcast_to(WZ, (2 * M + 1, 16))
    W_C = (1.0 - WZ) * WN

    A = float(np.sum(joint_obs * W_A))
    B = float(np.sum(joint_obs * W_B))
    C = float(np.sum(joint_obs * W_C))
    B_clamped = min(max(B, 1e-6), 1.0 - 1e-6)
    l0_mit = A / B_clamped
    l1_mit = C / (1.0 - B_clamped)
    d_la_mit = l0_mit - l1_mit

    # Gradient of g(A, B, C) = A/B - C/(1-B)
    dg_dA = 1.0 / B_clamped
    dg_dB = -A / (B_clamped ** 2) - C / ((1.0 - B_clamped) ** 2)
    dg_dC = -1.0 / (1.0 - B_clamped)

    Z_score = dg_dA * W_A + dg_dB * W_B + dg_dC * W_C
    ez = float(np.sum(joint_obs * Z_score))
    var_z = max(0.0, float(np.sum(joint_obs * ((Z_score - ez) ** 2))))
    se_shot_mit = math.sqrt(var_z / n_shots)

    return {
        "P_all_zero_raw": p_zero_raw,
        "L_zero_raw": l0_raw,
        "L_nonzero_raw": l1_raw,
        "Delta_LA_raw": d_la_raw,
        "SE_shot_raw": se_shot_raw,
        "P_all_zero_mit": B,
        "L_zero_mit": l0_mit,
        "L_nonzero_mit": l1_mit,
        "Delta_LA_mit": d_la_mit,
        "SE_shot_mit": se_shot_mit,
    }


# ---------------------------------------------------------------------------
# Engine 1: Exact 7-Qubit (128x128) Routed Density-Matrix Simulator
# ---------------------------------------------------------------------------

I2 = np.eye(2, dtype=np.complex128)
X2 = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=np.complex128)
Y2 = np.array([[0.0, -1.0j], [1.0j, 0.0]], dtype=np.complex128)
Z2 = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=np.complex128)
H2 = np.array([[1.0, 1.0], [1.0, -1.0]], dtype=np.complex128) / math.sqrt(2.0)
CX2 = np.array(
    [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]],
    dtype=np.complex128,
)
CZ2 = np.diag([1.0, 1.0, 1.0, -1.0]).astype(np.complex128)
ZZ_DIAG2 = np.array([1.0, -1.0, -1.0, 1.0], dtype=np.float64)
ZX2 = np.kron(Z2, X2)


def rx2(theta: float) -> np.ndarray:
    c, s = math.cos(0.5 * theta), math.sin(0.5 * theta)
    return np.array([[c, -1.0j * s], [-1.0j * s, c]], dtype=np.complex128)


def ry2(theta: float) -> np.ndarray:
    c, s = math.cos(0.5 * theta), math.sin(0.5 * theta)
    return np.array([[c, -s], [s, c]], dtype=np.complex128)


def rz2(theta: float) -> np.ndarray:
    return np.diag([np.exp(-0.5j * theta), np.exp(0.5j * theta)]).astype(np.complex128)


def rzz2(theta: float) -> np.ndarray:
    return np.diag(np.exp(-0.5j * theta * ZZ_DIAG2)).astype(np.complex128)


def cz_overrot_4x4(eps_2q: float) -> np.ndarray:
    if eps_2q == 0.0:
        return CZ2
    # Native CZ = exp(-i (pi/4) (I - Z1 - Z2 + Z1 Z2)); fractional ZZ over-rotation
    ang = 0.25 * math.pi * eps_2q
    return np.diag(np.exp(-1.0j * ang * ZZ_DIAG2)).astype(np.complex128) @ CZ2


def cx_overrot_4x4(eps_2q: float, native_ms: bool) -> np.ndarray:
    if eps_2q == 0.0:
        return CX2
    ang = 0.25 * math.pi * eps_2q
    if native_ms:
        return np.diag(np.exp(1.0j * ang * ZZ_DIAG2)).astype(np.complex128) @ CX2
    return (math.cos(ang) * np.eye(4, dtype=np.complex128) - 1.0j * math.sin(ang) * ZX2) @ CX2


def h_overrot_2x2(eps_1q: float) -> np.ndarray:
    if eps_1q == 0.0:
        return H2
    return 1.0j * (rz2(0.5 * math.pi) @ rx2(0.5 * math.pi * (1.0 + eps_1q)) @ rz2(0.5 * math.pi))


def _build_zz_signs_7q() -> dict[tuple[int, int], np.ndarray]:
    states = np.arange(DIM_QUBIT, dtype=np.int64)
    signs: dict[tuple[int, int], np.ndarray] = {}
    for i in range(N_QUBITS):
        zi = 1.0 - 2.0 * ((states >> (6 - i)) & 1)
        for j in range(i + 1, N_QUBITS):
            zj = 1.0 - 2.0 * ((states >> (6 - j)) & 1)
            signs[(i, j)] = zi * zj
    return signs


_ZZ_SIGNS_7Q = _build_zz_signs_7q()


def apply_zz_7q(rho: np.ndarray, q1: int, q2: int, theta_zz: float) -> np.ndarray:
    if theta_zz == 0.0:
        return rho
    pair = (q1, q2) if q1 < q2 else (q2, q1)
    phases = np.exp(-0.5j * theta_zz * _ZZ_SIGNS_7Q[pair])
    return rho * (phases[None, :, None] * phases.conj()[None, None, :])


def apply_1q_7q(rho: np.ndarray, U: np.ndarray, q: int, p1q: float = 0.0) -> np.ndarray:
    B = rho.shape[0]
    a = 1 << q
    b = 1 << (6 - q)
    R = rho.reshape(B, a, 2, b, 128)
    R0, R1 = R[:, :, 0, :, :], R[:, :, 1, :, :]
    Rl = np.empty_like(R)
    Rl[:, :, 0, :, :] = U[0, 0] * R0 + U[0, 1] * R1
    Rl[:, :, 1, :, :] = U[1, 0] * R0 + U[1, 1] * R1

    Rl = Rl.reshape(B, 128, a, 2, b)
    Uc = U.conj()
    C0, C1 = Rl[:, :, :, 0, :], Rl[:, :, :, 1, :]
    Rr = np.empty_like(Rl)
    Rr[:, :, :, 0, :] = Uc[0, 0] * C0 + Uc[0, 1] * C1
    Rr[:, :, :, 1, :] = Uc[1, 0] * C0 + Uc[1, 1] * C1
    res = Rr.reshape(B, 128, 128)

    if p1q > 0.0:
        rt = res.reshape(B, a, 2, b, a, 2, b)
        tr_q = rt[:, :, 0, :, :, 0, :] + rt[:, :, 1, :, :, 1, :]
        w = (4.0 / 3.0) * p1q
        res = (1.0 - w) * res
        dep = res.reshape(B, a, 2, b, a, 2, b)
        dep[:, :, 0, :, :, 0, :] += 0.5 * w * tr_q
        dep[:, :, 1, :, :, 1, :] += 0.5 * w * tr_q
    return res


def apply_2q_7q(rho: np.ndarray, G4: np.ndarray, q1: int, q2: int, p2q: float = 0.0) -> np.ndarray:
    B = rho.shape[0]
    if q1 > q2:
        q1, q2 = q2, q1
        perm = [0, 2, 1, 3]
        G4 = G4[np.ix_(perm, perm)]
    a = 1 << q1
    b = 1 << (q2 - q1 - 1)
    c = 1 << (6 - q2)

    R = rho.reshape(B, a, 2, b, 2, c, 128)
    s = (R[:, :, 0, :, 0, :, :], R[:, :, 0, :, 1, :, :], R[:, :, 1, :, 0, :, :], R[:, :, 1, :, 1, :, :])
    Rl = np.empty_like(R)
    for i in range(4):
        bi, bj = i >> 1, i & 1
        Rl[:, :, bi, :, bj, :, :] = G4[i, 0] * s[0] + G4[i, 1] * s[1] + G4[i, 2] * s[2] + G4[i, 3] * s[3]

    Rl = Rl.reshape(B, 128, a, 2, b, 2, c)
    sc = (Rl[:, :, :, 0, :, 0, :], Rl[:, :, :, 0, :, 1, :], Rl[:, :, :, 1, :, 0, :], Rl[:, :, :, 1, :, 1, :])
    Gc = G4.conj()
    Rr = np.empty_like(Rl)
    for i in range(4):
        bi, bj = i >> 1, i & 1
        Rr[:, :, :, bi, :, bj, :] = Gc[i, 0] * sc[0] + Gc[i, 1] * sc[1] + Gc[i, 2] * sc[2] + Gc[i, 3] * sc[3]
    res = Rr.reshape(B, 128, 128)

    if p2q > 0.0:
        rt = res.reshape(B, a, 2, b, 2, c, a, 2, b, 2, c)
        tr12 = (
            rt[:, :, 0, :, 0, :, :, 0, :, 0, :]
            + rt[:, :, 0, :, 1, :, :, 0, :, 1, :]
            + rt[:, :, 1, :, 0, :, :, 1, :, 0, :]
            + rt[:, :, 1, :, 1, :, :, 1, :, 1, :]
        )
        w = (16.0 / 15.0) * p2q
        res = (1.0 - w) * res
        dep = res.reshape(B, a, 2, b, 2, c, a, 2, b, 2, c)
        for k in range(4):
            bi, bj = k >> 1, k & 1
            dep[:, :, bi, :, bj, :, :, bi, :, bj, :] += 0.25 * w * tr12
    return res


def apply_t1_t2_7q(rho: np.ndarray, q: int, dt: float, t1: float, t2: float) -> np.ndarray:
    if dt <= 0.0 or (math.isinf(t1) and math.isinf(t2)):
        return rho
    gamma1 = 0.0 if math.isinf(t1) else (1.0 - math.exp(-dt / t1))
    inv_t1 = 0.0 if math.isinf(t1) else (1.0 / t1)
    inv_t2 = 0.0 if math.isinf(t2) else (1.0 / t2)
    inv_tphi = max(0.0, inv_t2 - 0.5 * inv_t1)
    coh_total = math.sqrt(1.0 - gamma1) * math.exp(-dt * inv_tphi)

    B = rho.shape[0]
    a = 1 << q
    b = 1 << (6 - q)
    out = rho.copy()
    rt = out.reshape(B, a, 2, b, a, 2, b)
    if gamma1 > 0.0:
        r11 = rt[:, :, 1, :, :, 1, :].copy()
        rt[:, :, 0, :, :, 0, :] += gamma1 * r11
        rt[:, :, 1, :, :, 1, :] = (1.0 - gamma1) * r11
    if coh_total < 1.0:
        rt[:, :, 0, :, :, 1, :] *= coh_total
        rt[:, :, 1, :, :, 0, :] *= coh_total
    return out


def apply_idle_t1_t2_subset_7q(rho: np.ndarray, qubits: tuple[int, ...], dt: float, t1: float, t2: float) -> np.ndarray:
    if dt <= 0.0 or (math.isinf(t1) and math.isinf(t2)):
        return rho
    for q in qubits:
        rho = apply_t1_t2_7q(rho, q, dt, t1, t2)
    return rho


def _matter_edges_at_mcmr(end_phys_of: dict[int, int], topology: str) -> tuple[tuple[int, int], ...]:
    if topology in ("all_to_all", "logical_unrouted"):
        return MATTER_LOGICAL_EDGES
    phys_to_mat = {end_phys_of[q]: q for q in range(N_SITES)}
    edges: list[tuple[int, int]] = []
    for p1, m1 in phys_to_mat.items():
        for nb in HERON_ADJ[p1]:
            if nb in phys_to_mat and m1 < phys_to_mat[nb]:
                edges.append((m1, phys_to_mat[nb]))
    return tuple(edges)


def apply_mcmr_idle_matter_7q(rho: np.ndarray, prof: NoiseProfileP3, matter_edges: tuple[tuple[int, int], ...]) -> np.ndarray:
    if prof.dd_mode == "none":
        if prof.theta_z_static_mcmr != 0.0:
            for q in range(N_SITES):
                rho = apply_1q_7q(rho, rz2(prof.theta_z_static_mcmr), q, 0.0)
        for u, v in matter_edges:
            rho = apply_zz_7q(rho, u, v, prof.theta_zz_mcmr)
        return apply_idle_t1_t2_subset_7q(rho, (0, 1, 2, 3), prof.t_mcmr, prof.t1, prof.t2)

    if prof.dd_mode == "xy4_staggered":
        dt_q = 0.25 * prof.t_mcmr
        zz_q = 0.25 * prof.theta_zz_mcmr
        zs_q = 0.25 * prof.theta_z_static_mcmr
        steps = [
            ((0, 2), rx2(math.pi * (1.0 + prof.eps_1q))),
            ((1, 3), ry2(math.pi * (1.0 + prof.eps_1q))),
            ((0, 2), rx2(-math.pi * (1.0 + prof.eps_1q))),
            ((1, 3), ry2(-math.pi * (1.0 + prof.eps_1q))),
        ]
        for qs, p_mat in steps:
            if zs_q != 0.0:
                for q in range(N_SITES):
                    rho = apply_1q_7q(rho, rz2(zs_q), q, 0.0)
            for u, v in matter_edges:
                rho = apply_zz_7q(rho, u, v, zz_q)
            rho = apply_idle_t1_t2_subset_7q(rho, (0, 1, 2, 3), dt_q, prof.t1, prof.t2)
            for q in qs:
                rho = apply_1q_7q(rho, p_mat, q, prof.p1q)
        return rho

    raise ValueError(f"Unknown dd_mode: {prof.dd_mode}")


def _permute_rho_7q(rho: np.ndarray, slot_of_log: tuple[int, ...], inverse: bool = False) -> np.ndarray:
    """Permute 7-qubit density matrix between physical slots and logical order."""
    if slot_of_log == (0, 1, 2, 3, 4, 5, 6):
        return rho
    B = rho.shape[0]
    if inverse:
        perm = [0] * N_QUBITS
        for l_idx, s_idx in enumerate(slot_of_log):
            perm[s_idx] = l_idx
    else:
        perm = list(slot_of_log)
    axes = [0] + [1 + p for p in perm] + [8 + p for p in perm]
    return np.transpose(rho.reshape((B,) + (2,) * 14), axes).reshape(B, 128, 128)


def _permute_psi_qutrit(psi: np.ndarray, slot_of_log: tuple[int, ...], inverse: bool = False) -> np.ndarray:
    """Permute 7-qutrit statevector between physical slots and logical order."""
    if slot_of_log == (0, 1, 2, 3, 4, 5, 6):
        return psi
    B = psi.shape[0]
    if inverse:
        perm = [0] * N_QUBITS
        for l_idx, s_idx in enumerate(slot_of_log):
            perm[s_idx] = l_idx
    else:
        perm = list(slot_of_log)
    axes = [0] + [1 + p for p in perm]
    return np.transpose(psi.reshape((B,) + (3,) * N_QUBITS), axes).reshape(B, DIM_QUTRIT)


def evaluate_7q_routed_exact(
    variant: str,
    max_M: int,
    prof: NoiseProfileP3,
    compiled_cycles: list[CompiledCycle] | None = None,
    n_shots: int = 4096,
    p01_cal: float | None = None,
    p10_cal: float | None = None,
) -> dict[int, dict[str, Any]]:
    """
    Exact 7-qubit (128x128) density-matrix propagation across M = 1..max_M cycles
    with explicit routing, asymmetric T1 readout confusion, and M3 calibration tracking.
    """
    assert prof.l1_2q == 0.0, "Use evaluate_7q_qutrit_mc for L1 > 0 leakage simulations."
    if compiled_cycles is None:
        compiled_cycles = compile_and_route_cycles(
            max_M, variant=variant, topology=prof.topology,
            native_ms=prof.native_ms, skip_trotter=prof.skip_trotter,
        )

    p01_c = prof.p01_ro if p01_cal is None else p01_cal
    p10_c = prof.p10_ro if p10_cal is None else p10_cal

    p_rst = get_p_rst(prof)
    rho_1rst = np.diag([1.0 - p_rst, p_rst]).astype(np.complex128)
    rho_ca_init = np.kron(np.kron(rho_1rst, rho_1rst), rho_1rst)

    R1_anc = build_readout_matrix_2x2(prof.p01_ro, prof.p10_ro)
    R3_anc = np.kron(np.kron(R1_anc, R1_anc), R1_anc)
    R1_mat = build_readout_matrix_2x2(prof.p01_ro, prof.p10_ro)
    R4_mat = np.kron(np.kron(R1_mat, R1_mat), np.kron(R1_mat, R1_mat))  # 16x16

    y_meta = []
    for y in range(8):
        c_b = (y >> 2) & 1
        a0_b = (y >> 1) & 1
        a1_b = y & 1
        dn = 1 - 2 * c_b
        dd = a0_b + a1_b
        dq = 1 - dn - dd
        y_meta.append((dq, a0_b + a1_b))

    cz_noisy = cz_overrot_4x4(prof.eps_2q) if prof.cz_native_overrot else (
        np.kron(I2, H2) @ cx_overrot_4x4(prof.eps_2q, prof.native_ms) @ np.kron(I2, H2)
    )
    cx_noisy = cx_overrot_4x4(prof.eps_2q, prof.native_ms)
    h_noisy = h_overrot_2x2(prof.eps_1q)
    x_noisy = rx2(math.pi * (1.0 + prof.eps_1q))

    rho0_m = np.zeros((16, 16), dtype=np.complex128)
    rho0_m[NEEL_IDX, NEEL_IDX] = 1.0
    # Bucket key: (q_cur, ka_cur) where ka_cur = count of observed '1' bits in a_hist
    buckets: dict[tuple[int, int], np.ndarray] = {(0, 0): rho0_m}
    results: dict[int, dict[str, Any]] = {}

    for cyc_obj in compiled_cycles:
        cyc = cyc_obj.cycle_idx
        keys = list(buckets.keys())
        B = len(keys)
        rho_m_batch = np.stack([buckets[k] for k in keys], axis=0)
        rho_7q = np.einsum("Bij,kl->Bikjl", rho_m_batch, rho_ca_init).reshape(B, 128, 128)
        # Map logical register order -> cycle-start physical slots
        rho_7q = _permute_rho_7q(rho_7q, cyc_obj.start_slot_of_log, inverse=True)

        for op, spec_pairs in zip(cyc_obj.ops, cyc_obj.op_spectator_pairs):
            if op.kind == "1q":
                p1q_eff = 0.0 if op.no_1q_noise else prof.p1q
                if op.op_name == "rz":
                    u = rz2(op.angle)
                elif op.op_name == "rx":
                    u = rx2(op.angle * (1.0 + prof.eps_1q))
                elif op.op_name == "ry":
                    u = ry2(op.angle * (1.0 + prof.eps_1q))
                elif op.op_name == "h":
                    u = h_noisy
                elif op.op_name == "x":
                    u = x_noisy
                else:
                    raise ValueError(op.op_name)
                rho_7q = apply_1q_7q(rho_7q, u, op.s1, p1q_eff)
            elif op.kind in ("cz", "cx", "rzz"):
                if op.kind == "cz":
                    g4 = cz_noisy
                elif op.kind == "cx":
                    g4 = cx_noisy
                else:
                    g4 = rzz2(op.angle * (1.0 + prof.eps_2q))
                rho_7q = apply_2q_7q(rho_7q, g4, op.s1, op.s2, prof.p2q)
                if prof.theta_zz_2q != 0.0:
                    rho_7q = apply_zz_7q(rho_7q, op.s1, op.s2, prof.theta_zz_2q)
                    for su, sv in spec_pairs:
                        rho_7q = apply_zz_7q(rho_7q, su, sv, prof.theta_zz_2q)
                if not prof.parallel_2q_timing and prof.t_2q > 0.0:
                    rho_7q = apply_idle_t1_t2_subset_7q(rho_7q, (0, 1, 2, 3, 4, 5, 6), prof.t_2q, prof.t1, prof.t2)
            elif op.kind == "mcmr":
                if prof.parallel_2q_timing and prof.t_2q > 0.0:
                    rho_7q = apply_idle_t1_t2_subset_7q(
                        rho_7q, (0, 1, 2, 3, 4, 5, 6), cyc_obj.routed_2q_depth * prof.t_2q, prof.t1, prof.t2
                    )
                # Permute physical slots -> logical order (m0..m3, c0, a0, a1) before MCMR idle & projection
                rho_7q = _permute_rho_7q(rho_7q, cyc_obj.end_slot_of_log, inverse=False)
                mat_edges = _matter_edges_at_mcmr(cyc_obj.end_phys_of, prof.topology)
                rho_7q = apply_mcmr_idle_matter_7q(rho_7q, prof, mat_edges)

        # Project (c, a0, a1) onto 8 outcomes & fold in asymmetric readout R3_anc
        rt = rho_7q.reshape(B, 16, 8, 16, 8)
        true_m = np.einsum("Bmbnb->Bbmn", rt)
        obs_m = np.einsum("yb,Bbmn->Bymn", R3_anc, true_m)

        next_buckets: dict[tuple[int, int], np.ndarray] = {}
        for idx_b, (q_cur, ka_cur) in enumerate(keys):
            for y in range(8):
                mat_y = obs_m[idx_b, y]
                if float(np.max(np.abs(mat_y))) < 1e-16:
                    continue
                dq, d_ka = y_meta[y]
                k_new = (q_cur + dq, ka_cur + d_ka)
                if k_new in next_buckets:
                    next_buckets[k_new] += mat_y
                else:
                    next_buckets[k_new] = mat_y.copy()
        buckets = next_buckets

        # Build exact joint_obs (2*cyc + 1, 16) + Q2 moments
        joint_obs = np.zeros((2 * cyc + 1, 16), dtype=np.float64)
        exp_q2 = 0.0
        exp_q4 = 0.0
        p_tot = 0.0
        for (q_mu, ka_val), mat in buckets.items():
            diag_true_m = np.real(np.diag(mat))
            p_b = float(np.sum(diag_true_m))
            if p_b <= 0.0:
                continue
            p_obs_m = R4_mat @ diag_true_m
            joint_obs[ka_val, :] += p_obs_m
            p_tot += p_b
            exp_q2 += p_b * (q_mu ** 2)
            exp_q4 += p_b * (q_mu ** 4)

        assert abs(p_tot - 1.0) < 1e-8, f"Trace drift in {prof.name} cyc={cyc}: {p_tot}"
        la_stats = compute_raw_and_m3_from_joint_table(joint_obs, cyc, p01_c, p10_c, n_shots)
        la_stats.update({
            "M": cyc,
            "exp_Q2": exp_q2,
            "var_Q2_per_shot": max(0.0, exp_q4 - exp_q2 ** 2),
            "routed_2q_per_cycle": cyc_obj.routed_2q_count,
            "routed_2q_depth_per_cycle": cyc_obj.routed_2q_depth,
            "swaps_per_cycle": cyc_obj.swaps_inserted,
        })
        results[cyc] = la_stats

    return results


def _scale_profile_p3(prof: NoiseProfileP3, factor: float) -> NoiseProfileP3:
    """Scale stochastic & drifting hardware error rates by `factor` (holding fixed eps_rot)."""
    return replace(
        prof,
        p1q=factor * prof.p1q,
        p2q=factor * prof.p2q,
        p_mcmr=factor * prof.p_mcmr,
        p01_ro=factor * prof.p01_ro,
        p10_ro=factor * prof.p10_ro,
        p_rst=(factor * prof.p_rst) if prof.p_rst is not None else None,
        theta_zz_2q=factor * prof.theta_zz_2q,
        theta_zz_mcmr=factor * prof.theta_zz_mcmr,
        t1=(prof.t1 / factor) if (factor > 0.0 and not math.isinf(prof.t1)) else math.inf,
        t2=(prof.t2 / factor) if (factor > 0.0 and not math.isinf(prof.t2)) else math.inf,
        theta_z_static_mcmr=factor * prof.theta_z_static_mcmr,
        l1_2q=factor * prof.l1_2q,
    )


def compute_snr_exact_p3(
    prof: NoiseProfileP3,
    n_shots: int = 4096,
    max_M: int = 4,
    drift_frac: float = 0.20,
    include_c1: bool = True,
) -> dict[int, dict[str, Any]]:
    """Exact Engine 1 SNR computation for both Raw and M3-mitigated (fixed calibration matrix)."""
    compiled_set = compile_and_route_cycles(max_M, "setspace", prof.topology, prof.native_ms, prof.skip_trotter)
    p_hi = _scale_profile_p3(prof, 1.0 + drift_frac)
    p_lo = _scale_profile_p3(prof, max(0.0, 1.0 - drift_frac))

    # Nominal calibration matrix held fixed across drift evaluation (realistic QPU calibration!)
    s_nom = evaluate_7q_routed_exact("setspace", max_M, prof, compiled_set, n_shots, prof.p01_ro, prof.p10_ro)
    s_hi = evaluate_7q_routed_exact("setspace", max_M, p_hi, compiled_set, n_shots, prof.p01_ro, prof.p10_ro)
    s_lo = evaluate_7q_routed_exact("setspace", max_M, p_lo, compiled_set, n_shots, prof.p01_ro, prof.p10_ro)

    if include_c1:
        compiled_c1 = compile_and_route_cycles(max_M, "null_c1", prof.topology, prof.native_ms, prof.skip_trotter)
        c_nom = evaluate_7q_routed_exact("null_c1", max_M, prof, compiled_c1, n_shots, prof.p01_ro, prof.p10_ro)
        c_hi = evaluate_7q_routed_exact("null_c1", max_M, p_hi, compiled_c1, n_shots, prof.p01_ro, prof.p10_ro)
    else:
        c_nom = c_hi = None

    out: dict[int, dict[str, Any]] = {}
    for m in range(1, max_M + 1):
        d_raw = s_nom[m]["Delta_LA_raw"]
        sig_shot_raw = s_nom[m]["SE_shot_raw"]
        sig_sys_raw = 0.5 * abs(s_hi[m]["Delta_LA_raw"] - s_lo[m]["Delta_LA_raw"])
        sig_tot_raw = math.sqrt(sig_shot_raw ** 2 + sig_sys_raw ** 2)
        snr_raw = (d_raw / sig_tot_raw) if (d_raw > 0.0 and sig_tot_raw > 0.0) else 0.0

        d_mit = s_nom[m]["Delta_LA_mit"]
        sig_shot_mit = s_nom[m]["SE_shot_mit"]
        sig_sys_mit = 0.5 * abs(s_hi[m]["Delta_LA_mit"] - s_lo[m]["Delta_LA_mit"])
        sig_tot_mit = math.sqrt(sig_shot_mit ** 2 + sig_sys_mit ** 2)
        snr_mit = (d_mit / sig_tot_mit) if (d_mit > 0.0 and sig_tot_mit > 0.0) else 0.0

        row: dict[str, Any] = {
            "M": m,
            "P_all_zero_raw": s_nom[m]["P_all_zero_raw"],
            "L_zero_raw": s_nom[m]["L_zero_raw"],
            "L_nonzero_raw": s_nom[m]["L_nonzero_raw"],
            "Delta_LA_raw": d_raw,
            "SE_shot_raw": sig_shot_raw,
            "sig_sys_raw": sig_sys_raw,
            "sig_tot_raw": sig_tot_raw,
            "SNR_LA_raw": snr_raw,
            "Gate0D_raw": "PASS" if (d_raw > 0.0 and snr_raw >= 2.0) else "FAIL",
            "P_all_zero_mit": s_nom[m]["P_all_zero_mit"],
            "Delta_LA_mit": d_mit,
            "SE_shot_mit": sig_shot_mit,
            "sig_sys_mit": sig_sys_mit,
            "sig_tot_mit": sig_tot_mit,
            "SNR_LA_mit": snr_mit,
            "Gate0D_mit": "PASS" if (d_mit > 0.0 and snr_mit >= 2.0) else "FAIL",
            "Q2_set": s_nom[m]["exp_Q2"],
        }
        if include_c1 and c_nom is not None and c_hi is not None:
            d_q2 = c_nom[m]["exp_Q2"] - s_nom[m]["exp_Q2"]
            sig_shot_q2 = math.sqrt((c_nom[m]["var_Q2_per_shot"] + s_nom[m]["var_Q2_per_shot"]) / n_shots)
            sig_sys_q2 = math.sqrt(
                (s_hi[m]["exp_Q2"] - s_nom[m]["exp_Q2"]) ** 2
                + (c_hi[m]["exp_Q2"] - c_nom[m]["exp_Q2"]) ** 2
            )
            sig_tot_q2 = math.sqrt(sig_shot_q2 ** 2 + sig_sys_q2 ** 2)
            row.update({
                "Q2_c1": c_nom[m]["exp_Q2"],
                "Delta_Q2": d_q2,
                "sig_sys_Q2": sig_sys_q2,
                "sig_tot_Q2": sig_tot_q2,
                "SNR_Q2": abs(d_q2) / sig_tot_q2 if sig_tot_q2 > 0.0 else float("inf"),
            })
        out[m] = row
    return out


# ---------------------------------------------------------------------------
# Engine 2: Batched 7-Qutrit (3^7 = 2187) Kraus-Trajectory Simulator
# ---------------------------------------------------------------------------

def _embed_1q_qutrit(U2: np.ndarray) -> np.ndarray:
    U3 = np.eye(3, dtype=np.complex128)
    U3[:2, :2] = U2
    return U3


def _build_qutrit_basis_digits() -> np.ndarray:
    """Return array of shape (2187, 7) with qutrit digits in {0, 1, 2}."""
    idx = np.arange(DIM_QUTRIT, dtype=np.int64)
    digits = np.empty((DIM_QUTRIT, N_QUBITS), dtype=np.int8)
    for q in range(N_QUBITS):
        digits[:, q] = (idx // POW3[q]) % 3
    return digits


_QT_DIGITS = _build_qutrit_basis_digits()
# Precomputed 1Q Pauli masks & index permutations for fast in-place Kraus jumps
_QT_MASK_2 = [_QT_DIGITS[:, q] == 2 for q in range(N_QUBITS)]
_QT_MASK_1 = [_QT_DIGITS[:, q] == 1 for q in range(N_QUBITS)]
_QT_MASK_0 = [_QT_DIGITS[:, q] == 0 for q in range(N_QUBITS)]

# For each qubit q, indices of |0>, |1>, |2> slices in flattened 2187 state
_QT_IDX_0 = [np.flatnonzero(_QT_MASK_0[q]) for q in range(N_QUBITS)]
_QT_IDX_1 = [np.flatnonzero(_QT_MASK_1[q]) for q in range(N_QUBITS)]
_QT_IDX_2 = [np.flatnonzero(_QT_MASK_2[q]) for q in range(N_QUBITS)]

# Precomputed ZZ signs on {0, 1} subspace (|2> has Z=1 spectator or 0 phase)
_QT_ZZ_PHASE_CACHE: dict[tuple[int, int, float], np.ndarray] = {}


def _get_zz_mask_qutrit(q1: int, q2: int) -> np.ndarray:
    z1 = np.where(_QT_DIGITS[:, q1] == 1, -1.0, np.where(_QT_DIGITS[:, q1] == 0, 1.0, 0.0))
    z2 = np.where(_QT_DIGITS[:, q2] == 1, -1.0, np.where(_QT_DIGITS[:, q2] == 0, 1.0, 0.0))
    return z1 * z2


_QT_ZZ_SIGNS: dict[tuple[int, int], np.ndarray] = {
    (i, j): _get_zz_mask_qutrit(i, j) for i in range(N_QUBITS) for j in range(i + 1, N_QUBITS)
}

# Precomputed CZ / RZZ / over-rotated CZ diagonal vectors (2187,)
_QT_MASK_11: dict[tuple[int, int], np.ndarray] = {
    (i, j): (_QT_MASK_1[i] & _QT_MASK_1[j]) for i in range(N_QUBITS) for j in range(i + 1, N_QUBITS)
}
_QT_MASK_COMP2: dict[tuple[int, int], np.ndarray] = {
    (i, j): ((~_QT_MASK_2[i]) & (~_QT_MASK_2[j])) for i in range(N_QUBITS) for j in range(i + 1, N_QUBITS)
}

# Precomputed 4-qutrit matter indices (3^4 = 81) and bitstring classification
_MATTER_DIGITS = np.empty((81, 4), dtype=np.int8)
for _m_i in range(81):
    for _q in range(4):
        _MATTER_DIGITS[_m_i, _q] = (_m_i // (3 ** (3 - _q))) % 3
_MATTER_HAS_LEAK = np.any(_MATTER_DIGITS == 2, axis=1)  # shape (81,)

# Build 2Q Pauli operators on qutrit space (embedded on {0,1}, identity on |2>) for sparse jump application
_PAULI_1Q = (
    np.eye(3, dtype=np.complex128),
    np.array([[0, 1, 0], [1, 0, 0], [0, 0, 1]], dtype=np.complex128),
    np.array([[0, -1j, 0], [1j, 0, 0], [0, 0, 1]], dtype=np.complex128),
    np.array([[1, 0, 0], [0, -1, 0], [0, 0, 1]], dtype=np.complex128),
)
_PAULI_2Q_LIST = [(i, j) for i in range(4) for j in range(4) if not (i == 0 and j == 0)]

# Precomputed 2Q index maps for fast in-place |11> <-> |02>, |20>, etc. jumps
def _build_pair_state_masks(q1: int, q2: int) -> dict[tuple[int, int], np.ndarray]:
    if q1 > q2:
        q1, q2 = q2, q1
    d1, d2 = _QT_DIGITS[:, q1], _QT_DIGITS[:, q2]
    return {(a, b): np.flatnonzero((d1 == a) & (d2 == b)) for a in range(3) for b in range(3)}


_PAIR_MASKS: dict[tuple[int, int], dict[tuple[int, int], np.ndarray]] = {
    (i, j): _build_pair_state_masks(i, j) for i in range(N_QUBITS) for j in range(i + 1, N_QUBITS)
}


def apply_1q_psi(psi: np.ndarray, U3: np.ndarray, q: int) -> np.ndarray:
    """Apply 3x3 unitary U3 on qutrit q to batch psi of shape (B, 2187)."""
    B = psi.shape[0]
    a = 3 ** q
    b = POW3[q]
    p = psi.reshape(B, a, 3, b)
    r0, r1, r2 = p[:, :, 0, :], p[:, :, 1, :], p[:, :, 2, :]
    out = np.empty_like(p)
    out[:, :, 0, :] = U3[0, 0] * r0 + U3[0, 1] * r1 + U3[0, 2] * r2
    out[:, :, 1, :] = U3[1, 0] * r0 + U3[1, 1] * r1 + U3[1, 2] * r2
    if U3[2, 0] == 0.0 and U3[2, 1] == 0.0:
        out[:, :, 2, :] = U3[2, 2] * r2
    else:
        out[:, :, 2, :] = U3[2, 0] * r0 + U3[2, 1] * r1 + U3[2, 2] * r2
    return out.reshape(B, DIM_QUTRIT)


def apply_1q_psi_subset(psi: np.ndarray, idx_rows: np.ndarray, U3: np.ndarray, q: int) -> None:
    """In-place 3x3 unitary on qutrit q for a small subset of trajectory rows."""
    if len(idx_rows) == 0:
        return
    sub = apply_1q_psi(psi[idx_rows], U3, q)
    psi[idx_rows] = sub


def apply_1q_depol_jumps(psi: np.ndarray, q: int, p1q: float, rng: np.random.Generator) -> None:
    if p1q <= 0.0:
        return
    B = psi.shape[0]
    u = rng.random(B)
    hit = np.flatnonzero(u < p1q)
    if len(hit) == 0:
        return
    # Pick X(1), Y(2), Z(3) uniformly
    choices = rng.integers(1, 4, size=len(hit))
    for p_idx in (1, 2, 3):
        rows = hit[choices == p_idx]
        if len(rows) > 0:
            apply_1q_psi_subset(psi, rows, _PAULI_1Q[p_idx], q)


def apply_2q_depol_jumps(psi: np.ndarray, q1: int, q2: int, p2q: float, rng: np.random.Generator) -> None:
    if p2q <= 0.0:
        return
    B = psi.shape[0]
    u = rng.random(B)
    hit = np.flatnonzero(u < p2q)
    if len(hit) == 0:
        return
    choices = rng.integers(0, 15, size=len(hit))
    for k, r in zip(choices, hit):
        p_a, p_b = _PAULI_2Q_LIST[k]
        if p_a != 0:
            psi[r : r + 1] = apply_1q_psi(psi[r : r + 1], _PAULI_1Q[p_a], q1)
        if p_b != 0:
            psi[r : r + 1] = apply_1q_psi(psi[r : r + 1], _PAULI_1Q[p_b], q2)


def apply_2q_leakage_channel(
    psi: np.ndarray,
    q1: int,
    q2: int,
    prof: NoiseProfileP3,
    rng: np.random.Generator,
) -> None:
    """Exact MCWF Kraus channel for 2Q leakage L1 & seepage L2 on (q1, q2)."""
    l1, l2 = prof.l1_2q, prof.l2_seep
    if l1 <= 0.0 and l2 <= 0.0:
        return

    B = psi.shape[0]
    qa, qb = (q1, q2) if q1 < q2 else (q2, q1)
    masks = _PAIR_MASKS[(qa, qb)]

    if prof.leak_model == "transmon_cz":
        # Transmon CZ avoided crossing: |11> -> |02> (2*L1), |11> -> |20> (2*L1)
        # Total leakage from |11> = 4*L1 (computational average = L1).
        # Seepage: each leaked state s in {|02>,|20>,|12>,|21>,|22>} -> |11> with prob L2.
        p11 = float(4.0 * l1)
        assert p11 < 0.99, f"Unphysical 4*L1={p11}"
        m11 = masks[(1, 1)]
        m02, m20, m12, m21, m22 = masks[(0, 2)], masks[(2, 0)], masks[(1, 2)], masks[(2, 1)], masks[(2, 2)]

        # Compute exact state norms on |11> and leaked subspace
        w11 = np.sum(np.abs(psi[:, m11]) ** 2, axis=1)
        leak_idx = np.concatenate([m02, m20, m12, m21, m22])
        w_leak = np.sum(np.abs(psi[:, leak_idx]) ** 2, axis=1)

        p_leak02 = 2.0 * l1 * w11
        p_leak20 = 2.0 * l1 * w11
        p_seep = l2 * w_leak
        p_jump_tot = p_leak02 + p_leak20 + p_seep

        # Fast path: only trajectories where p_jump_tot > 0 can jump; others apply K0 (no-op if w11==0 and w_leak==0)
        u = rng.random(B)
        jumped = u < p_jump_tot
        no_jump = ~jumped

        # No-jump trajectories: apply K0 and renormalize
        if np.any(no_jump):
            s11 = math.sqrt(max(0.0, 1.0 - p11))
            s_lk = math.sqrt(max(0.0, 1.0 - l2))
            if s11 != 1.0:
                psi[np.ix_(no_jump, m11)] *= s11
            if s_lk != 1.0:
                psi[np.ix_(no_jump, leak_idx)] *= s_lk
            norms = np.sqrt(np.maximum(1.0 - p_jump_tot[no_jump], 1e-18))
            psi[no_jump] /= norms[:, None]

        # Jumped trajectories
        j_rows = np.flatnonzero(jumped)
        for r in j_rows:
            ur = u[r]
            if ur < p_leak02[r]:
                vec = psi[r, m11].copy()
                psi[r, :] = 0.0
                psi[r, m02] = vec
            elif ur < p_leak02[r] + p_leak20[r]:
                vec = psi[r, m11].copy()
                psi[r, :] = 0.0
                psi[r, m20] = vec
            else:
                # Choose specific leaked sector s -> |11> proportional to ||psi_s||^2
                secs = (m02, m20, m12, m21, m22)
                sw = np.array([float(np.sum(np.abs(psi[r, ms]) ** 2)) for ms in secs])
                s_tot = float(np.sum(sw))
                if s_tot > 1e-18:
                    pick = int(rng.choice(5, p=sw / s_tot))
                    vec = psi[r, secs[pick]].copy()
                    psi[r, :] = 0.0
                    psi[r, m11] = vec
            nrm = float(np.linalg.norm(psi[r]))
            if nrm > 1e-18:
                psi[r] /= nrm

    elif prof.leak_model == "ion_ms":
        # Trapped-ion spontaneous Raman scattering during MS gate: each qubit leaks |0>,|1> -> |2> with prob L1/2
        # Seepage |2> -> |0>, |1> with prob L2/2 each.
        p_lk_1q = 0.5 * l1
        for q in (q1, q2):
            i0, i1, i2 = _QT_IDX_0[q], _QT_IDX_1[q], _QT_IDX_2[q]
            w0 = np.sum(np.abs(psi[:, i0]) ** 2, axis=1)
            w1 = np.sum(np.abs(psi[:, i1]) ** 2, axis=1)
            w2 = np.sum(np.abs(psi[:, i2]) ** 2, axis=1)
            p_02 = p_lk_1q * w0
            p_12 = p_lk_1q * w1
            p_20 = 0.5 * l2 * w2
            p_21 = 0.5 * l2 * w2
            p_tot = p_02 + p_12 + p_20 + p_21
            u = rng.random(B)
            jumped = u < p_tot
            no_jump = ~jumped
            if np.any(no_jump):
                sc = math.sqrt(max(0.0, 1.0 - p_lk_1q))
                sl = math.sqrt(max(0.0, 1.0 - l2))
                if sc != 1.0:
                    psi[np.ix_(no_jump, i0)] *= sc
                    psi[np.ix_(no_jump, i1)] *= sc
                if sl != 1.0:
                    psi[np.ix_(no_jump, i2)] *= sl
                psi[no_jump] /= np.sqrt(np.maximum(1.0 - p_tot[no_jump], 1e-18))[:, None]
            for r in np.flatnonzero(jumped):
                ur = u[r]
                if ur < p_02[r]:
                    v = psi[r, i0].copy(); psi[r, :] = 0.0; psi[r, i2] = v
                elif ur < p_02[r] + p_12[r]:
                    v = psi[r, i1].copy(); psi[r, :] = 0.0; psi[r, i2] = v
                elif ur < p_02[r] + p_12[r] + p_20[r]:
                    v = psi[r, i2].copy(); psi[r, :] = 0.0; psi[r, i0] = v
                else:
                    v = psi[r, i2].copy(); psi[r, :] = 0.0; psi[r, i1] = v
                nrm = float(np.linalg.norm(psi[r]))
                if nrm > 1e-18:
                    psi[r] /= nrm
    else:
        raise ValueError(f"Unknown leak_model: {prof.leak_model}")


def apply_t1_t2_qutrit_mc(
    psi: np.ndarray,
    qubits: tuple[int, ...],
    dt: float,
    prof: NoiseProfileP3,
    rng: np.random.Generator,
) -> None:
    """Exact MCWF qutrit T1 (|1>->|0> at 1/T1, |2>->|1> at gamma21_factor/T1) + pure dephasing."""
    if dt <= 0.0 or (math.isinf(prof.t1) and math.isinf(prof.t2)):
        return
    t1, t2 = prof.t1, prof.t2
    g10 = 0.0 if math.isinf(t1) else (1.0 - math.exp(-dt / t1))
    g21 = 0.0 if (math.isinf(t1) or prof.gamma21_factor <= 0.0) else (1.0 - math.exp(-prof.gamma21_factor * dt / t1))
    inv_t1 = 0.0 if math.isinf(t1) else (1.0 / t1)
    inv_t2 = 0.0 if math.isinf(t2) else (1.0 / t2)
    inv_tphi = max(0.0, inv_t2 - 0.5 * inv_t1)
    p_phi = 0.5 * (1.0 - math.exp(-dt * inv_tphi))
    B = psi.shape[0]

    for q in qubits:
        if g10 > 0.0 or g21 > 0.0:
            i0, i1, i2 = _QT_IDX_0[q], _QT_IDX_1[q], _QT_IDX_2[q]
            w1 = np.sum(np.abs(psi[:, i1]) ** 2, axis=1)
            w2 = np.sum(np.abs(psi[:, i2]) ** 2, axis=1)
            p_j10 = g10 * w1
            p_j21 = g21 * w2
            p_tot = p_j10 + p_j21
            u = rng.random(B)
            jumped = u < p_tot
            no_jump = ~jumped
            if np.any(no_jump):
                if g10 > 0.0:
                    psi[np.ix_(no_jump, i1)] *= math.sqrt(max(0.0, 1.0 - g10))
                if g21 > 0.0:
                    psi[np.ix_(no_jump, i2)] *= math.sqrt(max(0.0, 1.0 - g21))
                psi[no_jump] /= np.sqrt(np.maximum(1.0 - p_tot[no_jump], 1e-18))[:, None]
            for r in np.flatnonzero(jumped):
                if u[r] < p_j10[r]:
                    v = psi[r, i1].copy(); psi[r, :] = 0.0; psi[r, i0] = v
                else:
                    v = psi[r, i2].copy(); psi[r, :] = 0.0; psi[r, i1] = v
                nrm = float(np.linalg.norm(psi[r]))
                if nrm > 1e-18:
                    psi[r] /= nrm

        if p_phi > 0.0:
            hit = np.flatnonzero(rng.random(B) < p_phi)
            if len(hit) > 0:
                apply_1q_psi_subset(psi, hit, _PAULI_1Q[3], q)


def apply_mcmr_idle_qutrit_mc(
    psi: np.ndarray,
    prof: NoiseProfileP3,
    matter_edges: tuple[tuple[int, int], ...],
    rng: np.random.Generator,
) -> np.ndarray:
    if prof.dd_mode == "none":
        if prof.theta_z_static_mcmr != 0.0:
            uz = _embed_1q_qutrit(rz2(prof.theta_z_static_mcmr))
            for q in range(N_SITES):
                psi = apply_1q_psi(psi, uz, q)
        for u, v in matter_edges:
            if prof.theta_zz_mcmr != 0.0:
                pair = (u, v) if u < v else (v, u)
                psi *= np.exp(-0.5j * prof.theta_zz_mcmr * _QT_ZZ_SIGNS[pair])[None, :]
        apply_t1_t2_qutrit_mc(psi, (0, 1, 2, 3), prof.t_mcmr, prof, rng)
        return psi

    if prof.dd_mode == "xy4_staggered":
        dt_q = 0.25 * prof.t_mcmr
        zz_q = 0.25 * prof.theta_zz_mcmr
        zs_q = 0.25 * prof.theta_z_static_mcmr
        steps = [
            ((0, 2), _embed_1q_qutrit(rx2(math.pi * (1.0 + prof.eps_1q)))),
            ((1, 3), _embed_1q_qutrit(ry2(math.pi * (1.0 + prof.eps_1q)))),
            ((0, 2), _embed_1q_qutrit(rx2(-math.pi * (1.0 + prof.eps_1q)))),
            ((1, 3), _embed_1q_qutrit(ry2(-math.pi * (1.0 + prof.eps_1q)))),
        ]
        for qs, p_mat in steps:
            if zs_q != 0.0:
                uz = _embed_1q_qutrit(rz2(zs_q))
                for q in range(N_SITES):
                    psi = apply_1q_psi(psi, uz, q)
            if zz_q != 0.0:
                for u, v in matter_edges:
                    pair = (u, v) if u < v else (v, u)
                    psi *= np.exp(-0.5j * zz_q * _QT_ZZ_SIGNS[pair])[None, :]
            apply_t1_t2_qutrit_mc(psi, (0, 1, 2, 3), dt_q, prof, rng)
            for q in qs:
                psi = apply_1q_psi(psi, p_mat, q)
                apply_1q_depol_jumps(psi, q, prof.p1q, rng)
        return psi

    raise ValueError(f"Unknown dd_mode: {prof.dd_mode}")


def _qutrit_worker_batch(args: tuple) -> dict[str, Any]:
    """Run one batch of B qutrit trajectories across M = 1..max_M simultaneously."""
    (
        batch_size,
        seed,
        max_M,
        prof,
        compiled_cycles,
    ) = args
    rng = np.random.default_rng(seed)
    B = batch_size
    p_rst = get_p_rst(prof)

    # Precompute 1Q unitary gates
    u_h = _embed_1q_qutrit(h_overrot_2x2(prof.eps_1q))
    u_x = _embed_1q_qutrit(rx2(math.pi * (1.0 + prof.eps_1q)))

    # Precompute diagonal 2Q phase vectors for every (q1, q2) pair
    def get_cz_diag(q1: int, q2: int) -> np.ndarray:
        pair = (q1, q2) if q1 < q2 else (q2, q1)
        vec = np.ones(DIM_QUTRIT, dtype=np.complex128)
        vec[_QT_MASK_11[pair]] = -1.0
        if prof.eps_2q != 0.0 and prof.cz_native_overrot:
            ang = 0.25 * math.pi * prof.eps_2q
            vec[_QT_MASK_COMP2[pair]] *= np.exp(-1.0j * ang * _QT_ZZ_SIGNS[pair][_QT_MASK_COMP2[pair]])
        return vec

    def get_rzz_diag(q1: int, q2: int, ang: float) -> np.ndarray:
        pair = (q1, q2) if q1 < q2 else (q2, q1)
        vec = np.ones(DIM_QUTRIT, dtype=np.complex128)
        comp = _QT_MASK_COMP2[pair]
        vec[comp] = np.exp(-0.5j * ang * (1.0 + prof.eps_2q) * _QT_ZZ_SIGNS[pair][comp])
        return vec

    # Initialize |m=1010, c=0, a0=0, a1=0> with reset noise on c, a
    psi = np.zeros((B, DIM_QUTRIT), dtype=np.complex128)
    for r in range(B):
        c0 = 1 if rng.random() < p_rst else 0
        a0 = 1 if rng.random() < p_rst else 0
        a1 = 1 if rng.random() < p_rst else 0
        # NEEL_IDX = 1010 -> q0=1, q1=0, q2=1, q3=0
        idx = 1 * POW3[0] + 0 * POW3[1] + 1 * POW3[2] + 0 * POW3[3] + c0 * POW3[4] + a0 * POW3[5] + a1 * POW3[6]
        psi[r, idx] = 1.0

    # Per-trajectory cumulative tracking across M = 1..max_M
    ka_tot = np.zeros(B, dtype=np.int64)
    erased_anc = np.zeros(B, dtype=bool)
    q_sum = np.zeros(B, dtype=np.int64)

    # Precompute 4-qutrit matter -> observed 4-bit confusion matrix (16 x 81)
    # P(m_obs_bit | qutrit state in {0,1,2}):
    M_1q_3 = np.array([
        [1.0 - prof.p10_ro, prof.p01_ro, 1.0 - prof.p_read_1_given_2],
        [prof.p10_ro, 1.0 - prof.p01_ro, prof.p_read_1_given_2],
    ], dtype=np.float64)
    M_4q_3 = np.kron(np.kron(M_1q_3, M_1q_3), np.kron(M_1q_3, M_1q_3))  # (16, 81)

    # Collect per-cycle accumulations:
    # joint_obs[m] of shape (2*m + 1, 16) across non-erased (or all) trajectories
    joint_obs_all = {m: np.zeros((2 * m + 1, 16), dtype=np.float64) for m in range(1, max_M + 1)}
    joint_obs_noerase = {m: np.zeros((2 * m + 1, 16), dtype=np.float64) for m in range(1, max_M + 1)}
    # Also store per-trajectory Rao-Blackwellized (ka, p_neel, erased) for exact MC error bars!
    per_traj_stats = {m: {} for m in range(1, max_M + 1)}

    for cyc_obj in compiled_cycles:
        cyc = cyc_obj.cycle_idx
        for op, spec_pairs in zip(cyc_obj.ops, cyc_obj.op_spectator_pairs):
            if op.kind == "1q":
                p1q_eff = 0.0 if op.no_1q_noise else prof.p1q
                if op.op_name == "rz":
                    u = _embed_1q_qutrit(rz2(op.angle))
                elif op.op_name == "rx":
                    u = _embed_1q_qutrit(rx2(op.angle * (1.0 + prof.eps_1q)))
                elif op.op_name == "ry":
                    u = _embed_1q_qutrit(ry2(op.angle * (1.0 + prof.eps_1q)))
                elif op.op_name == "h":
                    u = u_h
                elif op.op_name == "x":
                    u = u_x
                else:
                    raise ValueError(op.op_name)
                psi = apply_1q_psi(psi, u, op.s1)
                apply_1q_depol_jumps(psi, op.s1, p1q_eff, rng)
            elif op.kind in ("cz", "cx", "rzz"):
                if op.kind == "cz":
                    psi *= get_cz_diag(op.s1, op.s2)[None, :]
                elif op.kind == "cx":
                    psi = apply_1q_psi(psi, _embed_1q_qutrit(H2), op.s2)
                    psi *= get_cz_diag(op.s1, op.s2)[None, :]
                    psi = apply_1q_psi(psi, _embed_1q_qutrit(H2), op.s2)
                else:
                    psi *= get_rzz_diag(op.s1, op.s2, op.angle)[None, :]
                apply_2q_depol_jumps(psi, op.s1, op.s2, prof.p2q, rng)
                apply_2q_leakage_channel(psi, op.s1, op.s2, prof, rng)
                if prof.theta_zz_2q != 0.0:
                    p_act = (op.s1, op.s2) if op.s1 < op.s2 else (op.s2, op.s1)
                    psi *= np.exp(-0.5j * prof.theta_zz_2q * _QT_ZZ_SIGNS[p_act])[None, :]
                    for su, sv in spec_pairs:
                        ps = (su, sv) if su < sv else (sv, su)
                        psi *= np.exp(-0.5j * prof.theta_zz_2q * _QT_ZZ_SIGNS[ps])[None, :]
                if not prof.parallel_2q_timing and prof.t_2q > 0.0:
                    apply_t1_t2_qutrit_mc(psi, (0, 1, 2, 3, 4, 5, 6), prof.t_2q, prof, rng)
            elif op.kind == "mcmr":
                if prof.parallel_2q_timing and prof.t_2q > 0.0:
                    apply_t1_t2_qutrit_mc(psi, (0, 1, 2, 3, 4, 5, 6), cyc_obj.routed_2q_depth * prof.t_2q, prof, rng)
                # Permute physical slots -> logical order before MCMR idle & projection
                psi = _permute_psi_qutrit(psi, cyc_obj.end_slot_of_log, inverse=False)
                mat_edges = _matter_edges_at_mcmr(cyc_obj.end_phys_of, prof.topology)
                psi = apply_mcmr_idle_qutrit_mc(psi, prof, mat_edges, rng)

        # --- MCMR Projective Readout of (c0, a0, a1) in {0,1,2}^3 (27 states) ---
        p_view = psi.reshape(B, 81, 27)
        probs_ca = np.sum(np.abs(p_view) ** 2, axis=1)  # (B, 27)
        probs_ca /= np.maximum(np.sum(probs_ca, axis=1, keepdims=True), 1e-18)
        cdf_ca = np.cumsum(probs_ca, axis=1)
        u_ca = rng.random((B, 1))
        # Outcome s_ca in 0..26
        s_ca = np.sum(cdf_ca < u_ca, axis=1)
        s_ca = np.minimum(s_ca, 26)

        # Collapse statevector onto s_ca (pure 4-qutrit matter state in slot s_ca, moved to reset state)
        c_true = s_ca // 9
        a0_true = (s_ca // 3) % 3
        a1_true = s_ca % 3

        # Map true qutrit ancilla outcomes -> observed classical bits (or heralded erasure)
        def obs_bit_vec(true_v: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
            u_ro = rng.random(B)
            obs = np.empty(B, dtype=np.int64)
            erased = np.zeros(B, dtype=bool)
            m0 = true_v == 0
            m1 = true_v == 1
            m2 = true_v == 2
            obs[m0] = (u_ro[m0] < prof.p10_ro).astype(np.int64)
            obs[m1] = (u_ro[m1] >= prof.p01_ro).astype(np.int64)
            if prof.heralded_erasure_eff > 0.0:
                u_er = rng.random(B)
                det = m2 & (u_er < prof.heralded_erasure_eff)
                erased[det] = True
            obs[m2] = (u_ro[m2] < prof.p_read_1_given_2).astype(np.int64)
            return obs, erased

        c_obs, c_er = obs_bit_vec(c_true)
        a0_obs, a0_er = obs_bit_vec(a0_true)
        a1_obs, a1_er = obs_bit_vec(a1_true)
        ka_tot += a0_obs + a1_obs
        erased_anc |= (c_er | a0_er | a1_er)
        q_sum += 1 - (1 - 2 * c_obs) - (a0_obs + a1_obs)

        # Extract collapsed 81-dim matter statevector for each trajectory BEFORE reset
        psi_mat = p_view[np.arange(B), :, s_ca]  # (B, 81)
        psi_mat /= np.sqrt(np.maximum(np.sum(np.abs(psi_mat) ** 2, axis=1, keepdims=True), 1e-18))

        # Snapshot cycle `cyc` Rao-Blackwellized matter distribution (non-destructive)
        p_mat_81 = np.abs(psi_mat) ** 2  # (B, 81)
        p_mat_16 = p_mat_81 @ M_4q_3.T   # (B, 16)
        p_mat_leak = np.sum(p_mat_81[:, _MATTER_HAS_LEAK], axis=1)  # (B,)
        p_anc_leak_now = ((c_true == 2) | (a0_true == 2) | (a1_true == 2)).astype(np.float64)

        # Accumulate joint_obs_all[cyc] and joint_obs_noerase[cyc]
        for r in range(B):
            ka_r = int(ka_tot[r])
            joint_obs_all[cyc][ka_r] += p_mat_16[r]
            if not erased_anc[r]:
                # Also account for heralded erasure of leaked matter qubits at final readout!
                p_keep = 1.0 - prof.heralded_erasure_eff * float(p_mat_leak[r])
                if prof.heralded_erasure_eff > 0.0:
                    # Only non-leaked (81 - leaked) states survive final matter erasure check!
                    p_nonleak_81 = np.where(_MATTER_HAS_LEAK, 0.0, p_mat_81[r])
                    p_res_81 = p_nonleak_81 + (1.0 - prof.heralded_erasure_eff) * np.where(_MATTER_HAS_LEAK, p_mat_81[r], 0.0)
                    joint_obs_noerase[cyc][ka_r] += M_4q_3 @ p_res_81
                else:
                    joint_obs_noerase[cyc][ka_r] += p_mat_16[r]

        per_traj_stats[cyc] = {
            "p_mat_leak_mean": float(np.mean(p_mat_leak)),
            "p_anc_leak_mean": float(np.mean(p_anc_leak_now)),
            "p_any_leak_mean": float(np.mean(np.maximum(p_mat_leak, p_anc_leak_now))),
            "q2_sum": float(np.sum(q_sum ** 2)),
        }

        # Apply Reset (and optional Ancilla LRU + Matter LRU) before continuing to cycle cyc+1
        if cyc < max_M:
            def reset_anc_vec(true_v: np.ndarray) -> np.ndarray:
                out_v = np.empty(B, dtype=np.int64)
                u_r = rng.random(B)
                comp = true_v < 2
                out_v[comp] = (u_r[comp] < p_rst).astype(np.int64)
                m2 = true_v == 2
                # Without LRU: clears |2>->|0> only with prob p_leak_reset (default 0.0 -> stuck!)
                # With Ancilla LRU: clears |2>->|0> with prob lru_ancilla_eff
                p_clr = 1.0 - (1.0 - prof.p_leak_reset) * (1.0 - prof.lru_ancilla_eff)
                cleared = m2 & (u_r < p_clr)
                out_v[m2] = 2
                out_v[cleared] = 0
                return out_v

            c_next = reset_anc_vec(c_true)
            a0_next = reset_anc_vec(a0_true)
            a1_next = reset_anc_vec(a1_true)

            # Optional matter LRU at end of cycle (DQLR on matter qubits)
            if prof.lru_matter_eff > 0.0:
                # Apply MCWF Kraus on each matter qubit: |2> -> |0> with prob lru_matter_eff
                for q in range(N_SITES):
                    # Operate directly on 81-dim psi_mat (shape (B, 3^q, 3, 3^(3-q)))
                    aq = 3 ** q
                    bq = 3 ** (3 - q)
                    pm = psi_mat.reshape(B, aq, 3, bq)
                    w2_m = np.sum(np.abs(pm[:, :, 2, :]) ** 2, axis=(1, 2))
                    p_jm = prof.lru_matter_eff * w2_m
                    um = rng.random(B)
                    jm = um < p_jm
                    nj = ~jm
                    if np.any(nj):
                        pm[nj, :, 2, :] *= math.sqrt(max(0.0, 1.0 - prof.lru_matter_eff))
                        psi_mat[nj] /= np.sqrt(np.maximum(1.0 - p_jm[nj], 1e-18))[:, None]
                    for r in np.flatnonzero(jm):
                        v2 = pm[r, :, 2, :].copy()
                        pm[r] = 0.0
                        pm[r, :, 0, :] = v2
                        nrm = float(np.linalg.norm(psi_mat[r]))
                        if nrm > 1e-18:
                            psi_mat[r] /= nrm

            s_next = 9 * c_next + 3 * a0_next + a1_next
            psi.fill(0.0)
            p_view = psi.reshape(B, 81, 27)
            p_view[np.arange(B), :, s_next] = psi_mat
            # Permute logical order -> physical slots for next cycle
            psi = _permute_psi_qutrit(psi, cyc_obj.end_slot_of_log, inverse=True)

    return {
        "batch_size": B,
        "joint_obs_all": joint_obs_all,
        "joint_obs_noerase": joint_obs_noerase,
        "per_traj_stats": per_traj_stats,
    }


def evaluate_7q_qutrit_mc(
    variant: str,
    max_M: int,
    prof: NoiseProfileP3,
    n_traj: int = 16384,
    batch_size: int = 512,
    base_seed: int = 20261211,
    n_shots: int = 4096,
    p01_cal: float | None = None,
    p10_cal: float | None = None,
    max_workers: int = 8,
) -> dict[int, dict[str, Any]]:
    """Parallelized batched 7-qutrit Monte Carlo trajectory evaluator."""
    compiled_cycles = compile_and_route_cycles(
        max_M, variant=variant, topology=prof.topology,
        native_ms=prof.native_ms, skip_trotter=prof.skip_trotter,
    )
    p01_c = prof.p01_ro if p01_cal is None else p01_cal
    p10_c = prof.p10_ro if p10_cal is None else p10_cal

    tasks = []
    rem = n_traj
    idx = 0
    while rem > 0:
        b = min(batch_size, rem)
        tasks.append((b, base_seed + idx * 9973, max_M, prof, compiled_cycles))
        rem -= b
        idx += 1

    # Use single-thread BLAS inside worker processes
    old_omp = os.environ.get("OMP_NUM_THREADS")
    os.environ["OMP_NUM_THREADS"] = "1"
    os.environ["OPENBLAS_NUM_THREADS"] = "1"
    try:
        if max_workers > 1 and len(tasks) > 1:
            with ProcessPoolExecutor(max_workers=min(max_workers, len(tasks))) as pool:
                outs = list(pool.map(_qutrit_worker_batch, tasks))
        else:
            outs = [_qutrit_worker_batch(t) for t in tasks]
    finally:
        if old_omp is None:
            os.environ.pop("OMP_NUM_THREADS", None)
        else:
            os.environ["OMP_NUM_THREADS"] = old_omp

    results: dict[int, dict[str, Any]] = {}
    for m in range(1, max_M + 1):
        j_all = sum(o["joint_obs_all"][m] for o in outs) / n_traj
        j_ne_raw = sum(o["joint_obs_noerase"][m] for o in outs) / n_traj
        p_keep = float(np.sum(j_ne_raw))
        j_ne = (j_ne_raw / p_keep) if p_keep > 1e-12 else j_all

        stats_all = compute_raw_and_m3_from_joint_table(j_all, m, p01_c, p10_c, n_shots)
        n_eff = max(1, int(round(n_shots * p_keep)))
        stats_ne = compute_raw_and_m3_from_joint_table(j_ne, m, p01_c, p10_c, n_eff)

        p_mat_leak = sum(o["per_traj_stats"][m]["p_mat_leak_mean"] * o["batch_size"] for o in outs) / n_traj
        p_anc_leak = sum(o["per_traj_stats"][m]["p_anc_leak_mean"] * o["batch_size"] for o in outs) / n_traj
        p_any_leak = sum(o["per_traj_stats"][m]["p_any_leak_mean"] * o["batch_size"] for o in outs) / n_traj
        exp_q2 = sum(o["per_traj_stats"][m]["q2_sum"] for o in outs) / n_traj

        # Monte Carlo uncertainty across batches (tightness check!)
        batch_deltas = []
        for o in outs:
            jb = o["joint_obs_all"][m] / o["batch_size"]
            sb = compute_raw_and_m3_from_joint_table(jb, m, p01_c, p10_c, n_shots)
            batch_deltas.append(sb["Delta_LA_raw"])
        mc_se_delta = float(np.std(batch_deltas, ddof=1) / math.sqrt(len(batch_deltas))) if len(batch_deltas) > 1 else 0.0

        results[m] = {
            **stats_all,
            "Delta_LA_erased": stats_ne["Delta_LA_raw"],
            "SE_shot_erased": stats_ne["SE_shot_raw"],
            "Delta_LA_erased_mit": stats_ne["Delta_LA_mit"],
            "SE_shot_erased_mit": stats_ne["SE_shot_mit"],
            "erasure_survival_frac": p_keep,
            "n_shots_eff_erasure": n_eff,
            "p_mat_leak": p_mat_leak,
            "p_anc_leak": p_anc_leak,
            "p_any_leak": p_any_leak,
            "exp_Q2": exp_q2,
            "mc_se_Delta_LA": mc_se_delta,
        }
    return results


def compute_snr_qutrit_mc(
    prof: NoiseProfileP3,
    n_traj: int = 16384,
    n_shots: int = 4096,
    max_M: int = 4,
    drift_frac: float = 0.20,
    max_workers: int = 8,
) -> dict[int, dict[str, Any]]:
    """Compute Qutrit MC SNR_LA (Raw, M3-mitigated, and Heralded Erasure) with CRN drift."""
    p_hi = _scale_profile_p3(prof, 1.0 + drift_frac)
    p_lo = _scale_profile_p3(prof, max(0.0, 1.0 - drift_frac))
    # Common Random Numbers (CRN) seed across nom / hi / lo cancels MC variance in sys drift
    s_nom = evaluate_7q_qutrit_mc("setspace", max_M, prof, n_traj=n_traj, base_seed=20261211, n_shots=n_shots, p01_cal=prof.p01_ro, p10_cal=prof.p10_ro, max_workers=max_workers)
    s_hi = evaluate_7q_qutrit_mc("setspace", max_M, p_hi, n_traj=n_traj, base_seed=20261211, n_shots=n_shots, p01_cal=prof.p01_ro, p10_cal=prof.p10_ro, max_workers=max_workers)
    s_lo = evaluate_7q_qutrit_mc("setspace", max_M, p_lo, n_traj=n_traj, base_seed=20261211, n_shots=n_shots, p01_cal=prof.p01_ro, p10_cal=prof.p10_ro, max_workers=max_workers)

    out: dict[int, dict[str, Any]] = {}
    for m in range(1, max_M + 1):
        def pack(key_d: str, key_se: str, tag: str) -> dict[str, Any]:
            d = s_nom[m][key_d]
            se = s_nom[m][key_se]
            sys_e = 0.5 * abs(s_hi[m][key_d] - s_lo[m][key_d])
            tot = math.sqrt(se ** 2 + sys_e ** 2)
            snr = (d / tot) if (d > 0.0 and tot > 0.0) else 0.0
            return {
                f"Delta_LA_{tag}": d,
                f"SE_shot_{tag}": se,
                f"sig_sys_{tag}": sys_e,
                f"sig_tot_{tag}": tot,
                f"SNR_LA_{tag}": snr,
                f"Gate0D_{tag}": "PASS" if (d > 0.0 and snr >= 2.0) else "FAIL",
            }

        row: dict[str, Any] = {
            "M": m,
            "P_all_zero_raw": s_nom[m]["P_all_zero_raw"],
            "L_zero_raw": s_nom[m]["L_zero_raw"],
            "L_nonzero_raw": s_nom[m]["L_nonzero_raw"],
            "p_mat_leak": s_nom[m]["p_mat_leak"],
            "p_anc_leak": s_nom[m]["p_anc_leak"],
            "p_any_leak": s_nom[m]["p_any_leak"],
            "erasure_survival_frac": s_nom[m]["erasure_survival_frac"],
            "mc_se_Delta_LA": s_nom[m]["mc_se_Delta_LA"],
            "Q2_set": s_nom[m]["exp_Q2"],
        }
        row.update(pack("Delta_LA_raw", "SE_shot_raw", "raw"))
        row.update(pack("Delta_LA_mit", "SE_shot_mit", "mit"))
        if prof.heralded_erasure_eff > 0.0:
            row.update(pack("Delta_LA_erased", "SE_shot_erased", "erased"))
            row.update(pack("Delta_LA_erased_mit", "SE_shot_erased_mit", "erased_mit"))
        out[m] = row
    return out


# ---------------------------------------------------------------------------
# Hardware Baseline Profiles
# ---------------------------------------------------------------------------

def h2_1_depol_c0() -> NoiseProfileP3:
    return NoiseProfileP3(
        name="H2-1 Depol Only (C0)",
        native_ms=True, topology="all_to_all",
        p1q=1.0e-4, p2q=1.5e-3, p_mcmr=3.0e-3,
        p01_ro=1.5e-3, p10_ro=1.5e-3, p_rst=1.5e-3,
        cz_native_overrot=False,
    )


def heron_depol_c0() -> NoiseProfileP3:
    return NoiseProfileP3(
        name="Heron Unrouted Depol Only (C0)",
        native_ms=False, topology="logical_unrouted",
        p1q=3.0e-4, p2q=5.0e-3, p_mcmr=1.5e-2,
        p01_ro=7.5e-3, p10_ro=7.5e-3, p_rst=7.5e-3,
        cz_native_overrot=False,
    )


def h2_1_full_p3(
    eps_rot: float = 0.02,
    l1_2q: float = 1.0e-4,
    erasure_eff: float = 0.0,
) -> NoiseProfileP3:
    return NoiseProfileP3(
        name=f"H2-1 Full Stack (rot={eps_rot*100:+.0f}%, L1={l1_2q:.0e})",
        native_ms=True, topology="all_to_all",
        p1q=1.0e-4, p2q=1.5e-3, p_mcmr=3.0e-3,
        p01_ro=0.004, p10_ro=0.002, p_rst=1.5e-3,
        theta_zz_2q=1.0e-3, theta_zz_mcmr=1.0e-3,
        eps_1q=eps_rot, eps_2q=eps_rot,
        t1=10.0, t2=1.0, t_2q=250e-6, t_mcmr=5.0e-3,
        leak_model="ion_ms", l1_2q=l1_2q, l2_seep=1.0e-4,
        gamma21_factor=0.0, heralded_erasure_eff=erasure_eff,
    )


def heron_full_p3(
    topology: str = "heron_optimal_hub",
    eps_rot: float = 0.02,
    nu_zz_hz: float = 20e3,
    l1_2q: float = 1.0e-3,
    l2_seep: float = 0.05,
    lru_anc: float = 0.0,
    lru_mat: float = 0.0,
    erasure_eff: float = 0.0,
    dd_mode: str = "none",
) -> NoiseProfileP3:
    th2, thm = heron_zz_angles(nu_zz_hz)
    return NoiseProfileP3(
        name=f"Heron [{topology}] (rot={eps_rot*100:+.0f}%, L1={l1_2q:.0e})",
        native_ms=False, topology=topology,
        p1q=3.0e-4, p2q=5.0e-3, p_mcmr=1.5e-2,
        p01_ro=0.025, p10_ro=0.008, p_rst=7.5e-3,
        theta_zz_2q=th2, theta_zz_mcmr=thm,
        eps_1q=eps_rot, eps_2q=eps_rot,
        t1=200e-6, t2=150e-6, t_2q=68e-9, t_mcmr=1.2e-6,
        dd_mode=dd_mode,
        leak_model="transmon_cz", l1_2q=l1_2q, l2_seep=l2_seep,
        gamma21_factor=2.0,
        lru_ancilla_eff=lru_anc, lru_matter_eff=lru_mat,
        heralded_erasure_eff=erasure_eff,
        cz_native_overrot=True,
        parallel_2q_timing=True,
    )


# ---------------------------------------------------------------------------
# Runner & JSON Artifact Export
# ---------------------------------------------------------------------------

def main() -> None:
    parser = argparse.ArgumentParser(description="Phase 3 Track 3a QPU Stress Test")
    parser.add_argument("--shots", type=int, default=4096)
    parser.add_argument("--traj", type=int, default=16384, help="Qutrit MC trajectories per run")
    parser.add_argument("--workers", type=int, default=8)
    parser.add_argument(
        "--out-json",
        type=pathlib.Path,
        default=pathlib.Path(__file__).resolve().parent / "p3_3a_results.json",
    )
    args = parser.parse_args()
    t0 = time.perf_counter()

    print("=" * 98)
    print("PHASE 3 TRACK 3A: ASYMMETRIC T1 READOUT, M3 MITIGATION, |2> LEAKAGE & HERON HEAVY-HEX ROUTING")
    print("Provenance (Hard Rule #0): inspired_by='@WhatMatMeans' | submit_to_cloud=False | ZERO cloud spend")
    print("=" * 98)

    report: dict[str, Any] = {
        "metadata": {
            "track": "P3-3A",
            "inspired_by": "@WhatMatMeans",
            "submit_to_cloud": False,
            "n_shots": args.shots,
            "n_qutrit_trajectories": args.traj,
            "heron_heavy_hex_nodes": HERON_N_PHYS,
            "heron_heavy_hex_edges": len(HERON_EDGES),
        }
    }

    # -----------------------------------------------------------------------
    # 1. Explicit SWAP Routing Counts & Depth Comparison (H2-1 vs IBM Heron)
    # -----------------------------------------------------------------------
    print("\n[1] EXPLICIT HEAVY-HEX SWAP ROUTING & 2Q GATE/DEPTH COUNTS (M = 1..4)")
    routing_summary: dict[str, Any] = {}
    for topo_key, variant, nat_ms in [
        ("all_to_all_h2_1", "setspace", True),
        ("heron_unrouted_logical", "setspace", False),
        ("heron_optimal_hub_setspace", "setspace", False),
        ("heron_optimal_hub_null_c1", "null_c1", False),
        ("heron_linear_chain_setspace", "setspace", False),
    ]:
        topo_arg = {
            "all_to_all_h2_1": "all_to_all",
            "heron_unrouted_logical": "logical_unrouted",
            "heron_optimal_hub_setspace": "heron_optimal_hub",
            "heron_optimal_hub_null_c1": "heron_optimal_hub",
            "heron_linear_chain_setspace": "heron_linear",
        }[topo_key]
        cycs = compile_and_route_cycles(4, variant=variant, topology=topo_arg, native_ms=nat_ms)
        per_cyc = [
            {
                "cycle": c.cycle_idx,
                "logical_2q": c.logical_2q_count,
                "swaps_inserted": c.swaps_inserted,
                "routed_2q": c.routed_2q_count,
                "routed_2q_depth": c.routed_2q_depth,
            }
            for c in cycs
        ]
        routing_summary[topo_key] = {
            "per_cycle": per_cyc,
            "cum_routed_2q_M1_4": [sum(x["routed_2q"] for x in per_cyc[:m]) for m in range(1, 5)],
            "cum_2q_depth_M1_4": [sum(x["routed_2q_depth"] for x in per_cyc[:m]) for m in range(1, 5)],
            "cum_swaps_M1_4": [sum(x["swaps_inserted"] for x in per_cyc[:m]) for m in range(1, 5)],
        }
        c1 = per_cyc[0]
        print(
            f"  {topo_key:<30} | cyc1: log2Q={c1['logical_2q']:2d}, SWAPs={c1['swaps_inserted']:2d}, "
            f"routed2Q={c1['routed_2q']:2d}, depth2Q={c1['routed_2q_depth']:2d} | "
            f"M=4 tot2Q={routing_summary[topo_key]['cum_routed_2q_M1_4'][3]:3d}, depth={routing_summary[topo_key]['cum_2q_depth_M1_4'][3]:3d}"
        )
    report["routing_summary"] = routing_summary

    # -----------------------------------------------------------------------
    # 2. Controls: C0 Depol Parity, Noiseless Ideal, U=I Null Control, Cross-Engine Check
    # -----------------------------------------------------------------------
    print("\n[2] CONTROLS: C0 DEPOL PARITY, NOISELESS IDEAL, U=I NULL CONTROL, CROSS-ENGINE CHECK")
    c0_h2 = compute_snr_exact_p3(h2_1_depol_c0(), n_shots=args.shots, max_M=4, include_c1=True)
    c0_ib = compute_snr_exact_p3(heron_depol_c0(), n_shots=args.shots, max_M=4, include_c1=True)
    exp_h2_c0 = {1: 87.39, 2: 51.06, 3: 37.75, 4: 27.34}
    exp_ib_c0 = {1: 23.90, 2: 14.69, 3: 10.65, 4: 8.05}
    for m in range(1, 5):
        assert abs(c0_h2[m]["SNR_LA_raw"] - exp_h2_c0[m]) < 0.03, f"C0 H2 mismatch M={m}: {c0_h2[m]['SNR_LA_raw']}"
        assert abs(c0_ib[m]["SNR_LA_raw"] - exp_ib_c0[m]) < 0.03, f"C0 IB mismatch M={m}: {c0_ib[m]['SNR_LA_raw']}"
    print("  [C0 PASS] Exact parity with P2-2A / W2A depolarizing baseline across M=1..4 (<0.03).")

    noiseless_h2 = compute_snr_exact_p3(
        NoiseProfileP3("Ideal H2-1", True, "all_to_all", 0.0, 0.0, 0.0), n_shots=args.shots, max_M=4, include_c1=False
    )
    noiseless_ib = compute_snr_exact_p3(
        NoiseProfileP3("Ideal Heron Routed", False, "heron_optimal_hub", 0.0, 0.0, 0.0), n_shots=args.shots, max_M=4, include_c1=False
    )
    null_u_id_h2 = compute_snr_exact_p3(replace(h2_1_full_p3(l1_2q=0.0), skip_trotter=True), n_shots=args.shots, max_M=4, include_c1=False)
    null_u_id_ib = compute_snr_exact_p3(replace(heron_full_p3(l1_2q=0.0), skip_trotter=True), n_shots=args.shots, max_M=4, include_c1=False)
    for m in range(1, 5):
        assert noiseless_h2[m]["SNR_LA_raw"] > 100.0 and abs(noiseless_h2[m]["Delta_LA_raw"] - noiseless_ib[m]["Delta_LA_raw"]) < 1e-10
        assert null_u_id_h2[m]["Gate0D_raw"] == "FAIL" and null_u_id_ib[m]["Gate0D_raw"] == "FAIL"
    print(f"  [Ideal PASS] Noiseless Delta_LA (M=1..4): {[round(noiseless_ib[m]['Delta_LA_raw'], 4) for m in range(1,5)]}")
    print(f"  [U=I Null PASS] H2-1 SNR_LA={round(null_u_id_h2[1]['SNR_LA_raw'], 2)}, Heron SNR_LA={round(null_u_id_ib[1]['SNR_LA_raw'], 2)} (FAIL as expected)")

    # Cross-engine parity check (Engine 2 qutrit MC at L1=0 vs Engine 1 exact 7q)
    ib_l0_exact = evaluate_7q_routed_exact("setspace", 4, heron_full_p3(l1_2q=0.0), n_shots=args.shots)
    ib_l0_mc = evaluate_7q_qutrit_mc("setspace", 4, heron_full_p3(l1_2q=0.0), n_traj=args.traj, n_shots=args.shots, max_workers=args.workers)
    max_mc_diff = max(abs(ib_l0_exact[m]["Delta_LA_raw"] - ib_l0_mc[m]["Delta_LA_raw"]) for m in range(1, 5))
    print(f"  [Cross-Engine Check L1=0] Max |Exact - QutritMC| Delta_LA (M=1..4) = {max_mc_diff:.4f} (MC SE <= {max(ib_l0_mc[m]['mc_se_Delta_LA'] for m in range(1,5)):.4f})")
    assert max_mc_diff < 0.025, f"Cross-engine mismatch: {max_mc_diff}"

    report["controls"] = {
        "c0_h2": c0_h2,
        "c0_heron": c0_ib,
        "noiseless_ideal": noiseless_ib,
        "null_u_identity_h2": null_u_id_h2,
        "null_u_identity_heron": null_u_id_ib,
        "cross_engine_max_delta_diff": max_mc_diff,
    }

    # -----------------------------------------------------------------------
    # 3. Layer 1: Asymmetric T1 Readout Errors & M3 Mitigation (Exact Engine 1, L1=0)
    # -----------------------------------------------------------------------
    print("\n[3] LAYER 1: ASYMMETRIC T1 READOUT & M3 MITIGATION (Exact 7q, L1=0, N_shots=4096)")
    ro_cases = [
        ("H2-1 Symmetric (0.0015 / 0.0015)", replace(h2_1_full_p3(l1_2q=0.0), p01_ro=0.0015, p10_ro=0.0015)),
        ("H2-1 Asym T1 (p01=0.004, p10=0.002)", h2_1_full_p3(l1_2q=0.0)),
        ("Heron Routed Sym (0.0075 / 0.0075)", replace(heron_full_p3(l1_2q=0.0), p01_ro=0.0075, p10_ro=0.0075)),
        ("Heron Routed Asym T1 (p01=0.025, p10=0.008)", heron_full_p3(l1_2q=0.0)),
        ("Heron Severe Asym T1 (p01=0.050, p10=0.010)", replace(heron_full_p3(l1_2q=0.0), p01_ro=0.050, p10_ro=0.010)),
    ]
    layer1_res: dict[str, Any] = {}
    print(f"  {'Profile':<44} | {'M1 Raw/M3':>12} {'M2 Raw/M3':>12} {'M3 Raw/M3':>12} {'M4 Raw/M3':>12} | {'M3 dLA Raw->M3':>15}")
    for cname, prof in ro_cases:
        r = compute_snr_exact_p3(prof, n_shots=args.shots, max_M=4, include_c1=True)
        layer1_res[cname] = r
        cols = [f"{r[m]['SNR_LA_raw']:5.1f}/{r[m]['SNR_LA_mit']:5.1f}" for m in range(1, 5)]
        print(f"  {cname:<44} | {cols[0]:>12} {cols[1]:>12} {cols[2]:>12} {cols[3]:>12} | {r[3]['Delta_LA_raw']:.3f} -> {r[3]['Delta_LA_mit']:.3f}")
    report["layer1_asymmetric_readout"] = layer1_res

    # -----------------------------------------------------------------------
    # 4. Layer 2 & 3: Qutrit |2> Leakage + Heron Heavy-Hex SWAP Routing Full Stack
    # -----------------------------------------------------------------------
    print(f"\n[4] LAYER 2 & 3: QUTRIT |2> LEAKAGE & HERON HEAVY-HEX SWAP-ROUTED FULL STACK (traj={args.traj})")
    qutrit_cases = [
        ("H2-1 Full Stack (+2% rot, L1=1e-4)", h2_1_full_p3(eps_rot=+0.02, l1_2q=1.0e-4)),
        ("H2-1 Full Stack (-2% rot, L1=1e-4)", h2_1_full_p3(eps_rot=-0.02, l1_2q=1.0e-4)),
        ("H2-1 Full Stack + Erasure (L1=1e-4)", h2_1_full_p3(eps_rot=+0.02, l1_2q=1.0e-4, erasure_eff=0.99)),
        ("Heron Hub Full Stack (L1=0 abl)", heron_full_p3("heron_optimal_hub", +0.02, l1_2q=0.0)),
        ("Heron Hub Full Stack (L1=2e-4)", heron_full_p3("heron_optimal_hub", +0.02, l1_2q=2.0e-4)),
        ("Heron Hub Full Stack (L1=1e-3)", heron_full_p3("heron_optimal_hub", +0.02, l1_2q=1.0e-3)),
        ("Heron Hub Full Stack (-2% rot, L1=1e-3)", heron_full_p3("heron_optimal_hub", -0.02, l1_2q=1.0e-3)),
        ("Heron Hub Full Stack (L1=1e-3, AncLRU)", heron_full_p3("heron_optimal_hub", +0.02, l1_2q=1.0e-3, lru_anc=0.98)),
        ("Heron Hub Full Stack (L1=1e-3, FullLRU)", heron_full_p3("heron_optimal_hub", +0.02, l1_2q=1.0e-3, lru_anc=0.98, lru_mat=0.98)),
        ("Heron Hub Full Stack (L1=1e-3, Erasure)", heron_full_p3("heron_optimal_hub", +0.02, l1_2q=1.0e-3, erasure_eff=0.99)),
        ("Heron Hub Full Stack (L1=3e-3)", heron_full_p3("heron_optimal_hub", +0.02, l1_2q=3.0e-3)),
        ("Heron Hub Full Stack (L1=3e-3, FullLRU)", heron_full_p3("heron_optimal_hub", +0.02, l1_2q=3.0e-3, lru_anc=0.98, lru_mat=0.98)),
        ("Heron Hub Full Stack (L1=3e-3, Erasure)", heron_full_p3("heron_optimal_hub", +0.02, l1_2q=3.0e-3, erasure_eff=0.99)),
        ("Heron Linear Layout (L1=1e-3)", heron_full_p3("heron_linear", +0.02, l1_2q=1.0e-3)),
        ("Heron Hub + Staggered DD (L1=1e-3)", heron_full_p3("heron_optimal_hub", +0.02, l1_2q=1.0e-3, dd_mode="xy4_staggered")),
    ]

    qutrit_res: dict[str, Any] = {}
    print(
        f"  {'Profile':<40} | {'M1 SNR':>7} {'M2 SNR':>7} {'M3 SNR':>7} {'M4 SNR':>7} | "
        f"{'M3 M3SNR':>8} {'M4 Leak%':>8} {'Gate0D':>7}"
    )
    for cname, prof in qutrit_cases:
        if prof.l1_2q == 0.0:
            r = compute_snr_exact_p3(prof, n_shots=args.shots, max_M=4, include_c1=False)
            for m in range(1, 5):
                r[m]["p_any_leak"] = 0.0
                r[m]["p_mat_leak"] = 0.0
                r[m]["p_anc_leak"] = 0.0
        else:
            r = compute_snr_qutrit_mc(prof, n_traj=args.traj, n_shots=args.shots, max_M=4, max_workers=args.workers)
        qutrit_res[cname] = r

        use_er = prof.heralded_erasure_eff > 0.0
        k_snr = "SNR_LA_erased" if use_er else "SNR_LA_raw"
        k_m3 = "SNR_LA_erased_mit" if use_er else "SNR_LA_mit"
        ok = all(r[m][k_snr] >= 2.0 for m in (1, 2, 3))
        print(
            f"  {cname:<40} | {r[1][k_snr]:7.2f} {r[2][k_snr]:7.2f} {r[3][k_snr]:7.2f} {r[4][k_snr]:7.2f} | "
            f"{r[3][k_m3]:8.2f} {r[4]['p_any_leak']*100:7.2f}% {'PASS' if ok else 'FAIL':>7}"
        )

    report["qutrit_and_routed_full_stack"] = qutrit_res
    report["runtime_seconds"] = round(time.perf_counter() - t0, 2)

    args.out_json.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"\nSaved JSON report -> {args.out_json} (elapsed {report['runtime_seconds']}s)")


if __name__ == "__main__":
    main()
