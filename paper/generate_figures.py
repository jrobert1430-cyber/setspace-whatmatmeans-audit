#!/usr/bin/env python3
"""
Phase 4 Track 4.3: Publication-Grade Vector Figure Generator (SVG + PDF + PNG)
from verified Phase 3 & Phase 4 JSON outputs.

Provenance & Attribution (Hard Rule #0):
  Inspired by and crediting `@WhatMatMeans` ("Setspace extension of the Standard Model":
  n = 2*N_CS, x_mu = (n_mu, d_mu), Q_Set = mu - n - d + 1 = 0, 2^d ancillary register).

Zero external Python plotting dependencies (pure Python SVG -> Chromium headless vector PDF
with exact @page sizing -> pdftoppm high-DPI PNG).
"""

from __future__ import annotations

import json
import math
import pathlib
import subprocess
import sys
import tempfile
from typing import Any

BUNDLE = pathlib.Path(__file__).resolve().parent.parent
OUT_DIR = BUNDLE / "paper" / "figures"
OUT_DIR.mkdir(parents=True, exist_ok=True)

# Clean academic color palette (Okabe-Ito colorblind-safe)
C_BLUE = "#0072B2"
C_ORANGE = "#D55E00"
C_TEAL = "#009E73"
C_PURPLE = "#CC79A7"
C_RED = "#C0392B"
C_GOLD = "#E69F00"
C_SLATE = "#334155"
C_MUTED = "#64748B"
C_GRID = "#E2E8F0"
C_BG = "#FFFFFF"


def _esc(s: str) -> str:
    return (
        s.replace("&", "&amp;")
        .replace("<", "&lt;")
        .replace(">", "&gt;")
        .replace('"', "&quot;")
    )


def _svg_header(w: int, h: int, title: str) -> list[str]:
    return [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="{h}" viewBox="0 0 {w} {h}">',
        f"  <title>{_esc(title)}</title>",
        "  <style>",
        "    .title { font-family: 'DejaVu Sans', Arial, sans-serif; font-size: 15px; font-weight: 700; fill: #0F172A; }",
        "    .subtitle { font-family: 'DejaVu Sans', Arial, sans-serif; font-size: 11px; fill: #475569; }",
        "    .panel { font-family: 'DejaVu Sans', Arial, sans-serif; font-size: 13px; font-weight: 700; fill: #0F172A; }",
        "    .axis { font-family: 'DejaVu Sans', Arial, sans-serif; font-size: 11px; font-weight: 600; fill: #1E293B; }",
        "    .tick { font-family: 'DejaVu Sans', Arial, sans-serif; font-size: 10px; fill: #475569; }",
        "    .annot { font-family: 'DejaVu Sans', Arial, sans-serif; font-size: 10px; font-weight: 600; fill: #0F172A; }",
        "    .legend { font-family: 'DejaVu Sans', Arial, sans-serif; font-size: 10px; fill: #1E293B; }",
        "    .box-title { font-family: 'DejaVu Sans', Arial, sans-serif; font-size: 11.5px; font-weight: 700; fill: #0F172A; }",
        "    .box-body { font-family: 'DejaVu Sans', Arial, sans-serif; font-size: 9.8px; fill: #334155; }",
        "  </style>",
        f'  <rect x="0" y="0" width="{w}" height="{h}" fill="{C_BG}" />',
    ]


def _render_svg_to_pdf_png(svg_path: pathlib.Path, w: int, h: int) -> None:
    """Convert SVG to exact-sized vector PDF via headless Chromium and 220-DPI PNG via pdftoppm."""
    import shutil

    pdf_path = svg_path.with_suffix(".pdf")
    png_prefix = svg_path.with_suffix("")
    svg_text = svg_path.read_text(encoding="utf-8")

    html = f"""<!doctype html>
<html><head><meta charset="utf-8"><style>
@page {{ size: {w}px {h}px; margin: 0; }}
html, body {{ margin: 0; padding: 0; width: {w}px; height: {h}px; overflow: hidden; background: #fff; }}
svg {{ display: block; width: {w}px; height: {h}px; }}
</style></head><body>{svg_text}</body></html>"""

    # Stage inside non-hidden home subdir so snap Chromium confinement can read/write cleanly
    stage_dir = pathlib.Path("/home/jrob1/projects/micro-frontier-lab/scratch/_fig_stage")
    stage_dir.mkdir(parents=True, exist_ok=True)
    html_path = stage_dir / f"{svg_path.stem}.html"
    tmp_pdf = stage_dir / f"{svg_path.stem}.pdf"
    html_path.write_text(html, encoding="utf-8")

    try:
        subprocess.run(
            [
                "/snap/bin/chromium",
                "--headless",
                "--disable-gpu",
                "--no-sandbox",
                "--no-pdf-header-footer",
                f"--print-to-pdf={tmp_pdf}",
                f"file://{html_path}",
            ],
            check=True,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            timeout=30,
        )
        shutil.copy2(tmp_pdf, pdf_path)
        subprocess.run(
            ["pdftoppm", "-png", "-r", "220", "-singlefile", str(pdf_path), str(png_prefix)],
            check=True,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            timeout=20,
        )
    finally:
        html_path.unlink(missing_ok=True)
        tmp_pdf.unlink(missing_ok=True)


# =============================================================================
# FIGURE 1: REAL 156-QUBIT IBM HERON r2 (ibm_fez) HARDWARE EXECUTION
# =============================================================================

def generate_fig1_ibm_fez() -> pathlib.Path:
    w, h = 920, 410
    lines = _svg_header(w, h, "Figure 1: Real 156-Qubit IBM Heron r2 (ibm_fez) Page-Wootters MCMR Verification")
    lines.append(
        '<text x="20" y="26" class="title">Figure 1. Real 156-Qubit IBM Heron r2 (ibm_fez) Page-Wootters MCMR Clock Verification</text>'
    )
    lines.append(
        '<text x="20" y="43" class="subtitle">Job dcea25l97ukc738s8ig0 | 28,672 shots ($0 Open Plan) | Crediting @WhatMatMeans (Hard Rule #0)</text>'
    )

    # --- Panel A: SNR_LA vs Cycle Depth M (Hub vs Linear vs Null) ---
    ax_x, ax_y, ax_w, ax_h = 68, 78, 375, 265
    lines.append(f'<text x="{ax_x}" y="66" class="panel">(a) Gate 0D Signal-to-Noise Ratio (M3-Corrected)</text>')
    lines.append(f'<rect x="{ax_x}" y="{ax_y}" width="{ax_w}" height="{ax_h}" fill="#F8FAFC" stroke="#CBD5E1" stroke-width="1"/>')

    y_max = 80.0
    def sy_a(v: float) -> float:
        return ax_y + ax_h - (v / y_max) * ax_h

    # Grid + y-ticks
    for yv in [0, 10, 20, 30, 40, 50, 60, 70, 80]:
        yy = sy_a(yv)
        lines.append(f'<line x1="{ax_x}" y1="{yy:.1f}" x2="{ax_x + ax_w}" y2="{yy:.1f}" stroke="{C_GRID}" stroke-width="1"/>')
        lines.append(f'<text x="{ax_x - 8}" y="{yy + 3.5:.1f}" text-anchor="end" class="tick">{yv}&#963;</text>')

    # Gate 0D 5-sigma threshold
    y5 = sy_a(5.0)
    lines.append(f'<line x1="{ax_x}" y1="{y5:.1f}" x2="{ax_x + ax_w}" y2="{y5:.1f}" stroke="{C_RED}" stroke-width="1.5" stroke-dasharray="5,4"/>')
    lines.append(f'<text x="{ax_x + 8}" y="{y5 - 5:.1f}" text-anchor="start" class="tick" style="fill:{C_RED};font-weight:700;">Gate 0D (5&#963;)</text>')

    # X positions for M=1, M=2, M=3
    xs = {1: ax_x + 58, 2: ax_x + 170, 3: ax_x + 280}
    for m, xx in xs.items():
        lines.append(f'<text x="{xx}" y="{ax_y + ax_h + 18}" text-anchor="middle" class="axis">M = {m}</text>')
        cz_n = {1: "34 CZ", 2: "67 CZ", 3: "100 CZ"}[m]
        lines.append(f'<text x="{xx}" y="{ax_y + ax_h + 32}" text-anchor="middle" class="tick">({cz_n})</text>')

    # Series: hub_setspace a_any (M3): 73.2, 30.2, 18.8
    hub_any = [(1, 73.2), (2, 30.2), (3, 18.8)]
    hub_last = [(1, 73.2), (2, 14.3), (3, 15.7)]
    pts_any = " ".join(f"{xs[m]:.1f},{sy_a(v):.1f}" for m, v in hub_any)
    pts_last = " ".join(f"{xs[m]:.1f},{sy_a(v):.1f}" for m, v in hub_last)
    lines.append(f'<polyline points="{pts_any}" fill="none" stroke="{C_BLUE}" stroke-width="2.6"/>')
    lines.append(f'<polyline points="{pts_last}" fill="none" stroke="{C_TEAL}" stroke-width="2.2" stroke-dasharray="6,3"/>')

    for m, v in hub_any:
        lines.append(f'<circle cx="{xs[m]:.1f}" cy="{sy_a(v):.1f}" r="5" fill="{C_BLUE}" stroke="#fff" stroke-width="1.2"/>')
        dx, dy = (10, -8) if m < 3 else (0, -10)
        lines.append(f'<text x="{xs[m] + dx:.1f}" y="{sy_a(v) + dy:.1f}" text-anchor="middle" class="annot" style="fill:{C_BLUE};">{v:.1f}&#963;</text>')

    for m, v in hub_last[1:]:
        lines.append(f'<rect x="{xs[m] - 4:.1f}" y="{sy_a(v) - 4:.1f}" width="8" height="8" fill="{C_TEAL}" stroke="#fff" stroke-width="1"/>')
        dy = 16 if m == 2 else 15
        lines.append(f'<text x="{xs[m] - 28:.1f}" y="{sy_a(v) + dy:.1f}" text-anchor="middle" class="tick" style="fill:{C_TEAL};font-weight:700;">{v:.1f}&#963;</text>')

    # Linear M3 (5.85 sigma) & Null C1 M3 (0.46 sigma) markers at M=3
    x3 = xs[3]
    lines.append(f'<polygon points="{x3 + 12},{sy_a(5.85) - 5.5:.1f} {x3 + 6},{sy_a(5.85) + 4.5:.1f} {x3 + 18},{sy_a(5.85) + 4.5:.1f}" fill="{C_ORANGE}"/>')
    lines.append(f'<text x="{x3 + 22}" y="{sy_a(5.85) + 3:.1f}" class="tick" style="fill:{C_ORANGE};font-weight:700;">Linear 5.85&#963;</text>')
    lines.append(f'<circle cx="{x3 + 12}" cy="{sy_a(0.46):.1f}" r="4.5" fill="{C_SLATE}"/>')
    lines.append(f'<text x="{x3 + 22}" y="{sy_a(0.46) - 2:.1f}" class="tick" style="fill:{C_SLATE};font-weight:700;">Null +0.46&#963;</text>')

    # Legend Panel A
    lx, ly = ax_x + 145, ax_y + 16
    lines.append(f'<rect x="{lx}" y="{ly}" width="218" height="66" rx="4" fill="#FFFFFF" stroke="#CBD5E1"/>')
    lines.append(f'<line x1="{lx + 10}" y1="{ly + 15}" x2="{lx + 32}" y2="{ly + 15}" stroke="{C_BLUE}" stroke-width="2.5"/>')
    lines.append(f'<text x="{lx + 38}" y="{ly + 18}" class="legend">Hub Setspace (a_any, M3)</text>')
    lines.append(f'<line x1="{lx + 10}" y1="{ly + 32}" x2="{lx + 32}" y2="{ly + 32}" stroke="{C_TEAL}" stroke-width="2.2" stroke-dasharray="5,3"/>')
    lines.append(f'<text x="{lx + 38}" y="{ly + 35}" class="legend">Hub Setspace (a_last, M3)</text>')
    lines.append(f'<polygon points="{lx + 21},{ly + 45} {lx + 16},{ly + 53} {lx + 26},{ly + 53}" fill="{C_ORANGE}"/>')
    lines.append(f'<text x="{lx + 38}" y="{ly + 52}" class="legend">Linear M3 (136 CZ) | Null C1</text>')

    lines.append(f'<text x="18" y="{ax_y + ax_h / 2:.1f}" transform="rotate(-90 18 {ax_y + ax_h / 2:.1f})" text-anchor="middle" class="axis">SNR_LA (&#963;)</text>')

    # --- Panel B: M=3 Architecture Contrast Bar Chart + Asymmetric T1 Inset ---
    bx_x, bx_y, bx_w, bx_h = 518, 78, 375, 265
    lines.append(f'<text x="{bx_x}" y="66" class="panel">(b) M = 3 Contrast &#916;_LA: Hub vs. Linear vs. Null</text>')
    lines.append(f'<rect x="{bx_x}" y="{bx_y}" width="{bx_w}" height="{bx_h}" fill="#F8FAFC" stroke="#CBD5E1" stroke-width="1"/>')

    # y range [-0.15, 0.60]
    y_min_b, y_max_b = -0.15, 0.60
    def sy_b(v: float) -> float:
        return bx_y + bx_h - ((v - y_min_b) / (y_max_b - y_min_b)) * bx_h

    for yv in [-0.1, 0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6]:
        yy = sy_b(yv)
        sw = "1.4" if abs(yv) < 1e-9 else "1"
        sc = "#64748B" if abs(yv) < 1e-9 else C_GRID
        lines.append(f'<line x1="{bx_x}" y1="{yy:.1f}" x2="{bx_x + bx_w}" y2="{yy:.1f}" stroke="{sc}" stroke-width="{sw}"/>')
        lines.append(f'<text x="{bx_x - 8}" y="{yy + 3.5:.1f}" text-anchor="end" class="tick">{yv:+.1f}</text>')

    bars = [
        ("Hub M3\n(100 CZ)", 0.4305, 0.5120, C_BLUE),
        ("Linear M3\n(136 CZ)", 0.1300, 0.1679, C_ORANGE),
        ("Null C1\n(a_last)", 0.0133, 0.0289, C_SLATE),
        ("Null C1\n(a_any)", -0.1158, -0.1081, C_RED),
    ]
    y0 = sy_b(0.0)
    bw = 28
    for i, (lbl, raw_v, m3_v, col) in enumerate(bars):
        cx = bx_x + 52 + i * 88
        # Raw bar (lighter)
        y_raw = sy_b(raw_v)
        ry = min(y0, y_raw)
        rh = abs(y_raw - y0)
        lines.append(f'<rect x="{cx - bw - 2}" y="{ry:.1f}" width="{bw}" height="{rh:.1f}" fill="{col}" fill-opacity="0.45" stroke="{col}" stroke-width="1"/>')
        # M3 bar (solid)
        y_m3 = sy_b(m3_v)
        my = min(y0, y_m3)
        mh = abs(y_m3 - y0)
        lines.append(f'<rect x="{cx + 2}" y="{my:.1f}" width="{bw}" height="{mh:.1f}" fill="{col}" stroke="{col}" stroke-width="1"/>')
        # Value label on M3
        va_y = (y_m3 - 6) if m3_v >= 0 else (y_m3 + 12)
        lines.append(f'<text x="{cx + 16}" y="{va_y:.1f}" text-anchor="middle" class="annot" style="fill:{col};">{m3_v:+.3f}</text>')
        for li, part in enumerate(lbl.split("\n")):
            lines.append(f'<text x="{cx}" y="{bx_y + bx_h + 15 + li * 13}" text-anchor="middle" class="tick">{part}</text>')

    # Callout badge: 3.31x contrast / 3.21x SNR + Readout Asymmetry
    lines.append(f'<rect x="{bx_x + 134}" y="{bx_y + 10}" width="234" height="72" rx="5" fill="#FFFFFF" stroke="#CBD5E1"/>')
    lines.append(f'<text x="{bx_x + 143}" y="{bx_y + 27}" class="annot" style="fill:{C_BLUE};">Hub vs. Linear: 3.31x raw / 3.05x M3</text>')
    lines.append(f'<text x="{bx_x + 143}" y="{bx_y + 42}" class="tick">SNR gain: 18.8&#963; vs. 5.85&#963; (3.21x)</text>')
    lines.append(f'<text x="{bx_x + 143}" y="{bx_y + 58}" class="tick">Measured T1 Readout Asymmetry:</text>')
    lines.append(f'<text x="{bx_x + 143}" y="{bx_y + 72}" class="annot">P(0|1)=1.83% vs P(1|0)=1.09% (1.68x)</text>')

    lines.append(f'<text x="472" y="{bx_y + bx_h / 2:.1f}" transform="rotate(-90 472 {bx_y + bx_h / 2:.1f})" text-anchor="middle" class="axis">Page-Wootters Contrast &#916;_LA</text>')
    lines.append("</svg>")

    svg_path = OUT_DIR / "fig1_ibm_fez_hardware.svg"
    svg_path.write_text("\n".join(lines), encoding="utf-8")
    _render_svg_to_pdf_png(svg_path, w, h)
    return svg_path


# =============================================================================
# FIGURE 2: Nf=2 SCHWINGER a -> 0 CONTINUUM SCREENING & 1/L CHIRAL GAP SCALING
# =============================================================================

def generate_fig2_schwinger_continuum() -> pathlib.Path:
    p3 = json.loads((BUNDLE / "schwinger" / "p3_1_results.json").read_text(encoding="utf-8"))
    p4 = json.loads((BUNDLE / "schwinger" / "p4_2_results.json").read_text(encoding="utf-8"))

    w, h = 920, 420
    lines = _svg_header(w, h, "Figure 2: Nf=2 Schwinger a->0 Continuum Screening & PBC Chiral Gap")
    lines.append(
        '<text x="20" y="26" class="title">Figure 2. Nf=2 Schwinger Continuum Screening (a &#8594; 0) &amp; Finite-Volume Chiral Gap (m/g = 0)</text>'
    )
    lines.append(
        '<text x="20" y="43" class="subtitle">QN-Conserving MPS (2DMRG/2TDVP, &#967; &#8804; 256, N &#8804; 24) &amp; Exact Sparse PBC ED | Crediting @WhatMatMeans</text>'
    )

    # --- Panel A: Electric Energy per Pair (el/pair) vs a^2 (all strictly dNp > 0 regimes) ---
    ax_x, ax_y, ax_w, ax_h = 68, 78, 375, 270
    lines.append(f'<text x="{ax_x}" y="66" class="panel">(a) Continuum Scaling of Electric Energy per Pair (dN_p &gt; 0)</text>')
    lines.append(f'<rect x="{ax_x}" y="{ax_y}" width="{ax_w}" height="{ax_h}" fill="#F8FAFC" stroke="#CBD5E1"/>')

    a2_vals = [1.0, 0.25, 0.0625]
    p3_nf1 = p3["part_1b_continuum"]["extrapolations"]["nf1_is_el_per_pair"]
    p3_iv = p3["part_1b_continuum"]["extrapolations"]["nf2_iv_el_per_pair"]
    l6_m1 = p4["part_42a_adiabatic_continuum"]["extrapolations_L6"]["M1"]["nf2_iv_el_per_pair"]
    l6_m2 = p4["part_42a_adiabatic_continuum"]["extrapolations_L6"]["M2"]["nf2_iv_el_per_pair"]

    curves: list[tuple[str, list[float], float, str, str]] = [
        ("Nf=1 IS Diabatic L=4", p3_nf1["y_vals"], p3_nf1["richardson_finest_Oa2_c0"], C_ORANGE, ""),
        ("Nf=2 IV Diabatic L=4", p3_iv["y_vals"], p3_iv["richardson_finest_Oa2_c0"], C_BLUE, ""),
        ("Nf=2 IV Adiab. L=6 (M1)", l6_m1["y_vals"], l6_m1["richardson_finest_Oa2_c0"], C_TEAL, "6,3"),
        ("Nf=2 IV Adiab. L=6 (M2)", l6_m2["y_vals"], l6_m2["richardson_finest_Oa2_c0"], C_PURPLE, "4,3"),
    ]

    y_min_a, y_max_a = 0.15, 0.85

    def sx_a(a2: float) -> float:
        return ax_x + 25 + (a2 / 1.08) * (ax_w - 45)

    def sy_a(v: float) -> float:
        return ax_y + ax_h - ((v - y_min_a) / (y_max_a - y_min_a)) * ax_h

    for yv in [0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8]:
        yy = sy_a(yv)
        lines.append(f'<line x1="{ax_x}" y1="{yy:.1f}" x2="{ax_x + ax_w}" y2="{yy:.1f}" stroke="{C_GRID}"/>')
        lines.append(f'<text x="{ax_x - 8}" y="{yy + 3.5:.1f}" text-anchor="end" class="tick">{yv:.1f}</text>')

    for a2_t, lbl, anc, dx in [(0.0, "a&#8594;0", "end", -2), (0.0625, "0.25&#178;", "start", 3), (0.25, "0.5&#178;", "middle", 0), (1.0, "1.0&#178;", "middle", 0)]:
        xx = sx_a(a2_t)
        lines.append(f'<line x1="{xx:.1f}" y1="{ax_y}" x2="{xx:.1f}" y2="{ax_y + ax_h}" stroke="{C_GRID}"/>')
        lines.append(f'<text x="{xx + dx:.1f}" y="{ax_y + ax_h + 16}" text-anchor="{anc}" class="tick">{lbl}</text>')

    for lbl, ys, c0, col, dash in curves:
        dash_attr = f' stroke-dasharray="{dash}"' if dash else ""
        pts = " ".join(f"{sx_a(a2):.1f},{sy_a(v):.1f}" for a2, v in zip(a2_vals, ys))
        lines.append(f'<polyline points="{pts}" fill="none" stroke="{col}" stroke-width="2.3"{dash_attr}/>')
        lines.append(
            f'<line x1="{sx_a(0.0625):.1f}" y1="{sy_a(ys[2]):.1f}" x2="{sx_a(0.0):.1f}" y2="{sy_a(c0):.1f}" '
            f'stroke="{col}" stroke-width="1.6" stroke-dasharray="2,2"/>'
        )
        for a2, v in zip(a2_vals, ys):
            lines.append(f'<circle cx="{sx_a(a2):.1f}" cy="{sy_a(v):.1f}" r="4.2" fill="{col}" stroke="#fff" stroke-width="1"/>')
        x0, y0c = sx_a(0.0), sy_a(c0)
        lines.append(f'<polygon points="{x0:.1f},{y0c - 5:.1f} {x0 + 5:.1f},{y0c:.1f} {x0:.1f},{y0c + 5:.1f} {x0 - 5:.1f},{y0c:.1f}" fill="#fff" stroke="{col}" stroke-width="2"/>')

    # Legend Panel A
    lx, ly = ax_x + 12, ax_y + 8
    lines.append(f'<rect x="{lx}" y="{ly}" width="218" height="76" rx="4" fill="#FFFFFF" stroke="#CBD5E1"/>')
    for idx, (lbl, _, c0, col, dash) in enumerate(curves):
        yy = ly + 15 + idx * 16
        dash_attr = f' stroke-dasharray="{dash}"' if dash else ""
        lines.append(f'<line x1="{lx + 8}" y1="{yy}" x2="{lx + 28}" y2="{yy}" stroke="{col}" stroke-width="2.2"{dash_attr}/>')
        lines.append(f'<text x="{lx + 34}" y="{yy + 3.5}" class="legend">{_esc(lbl)} ({c0:.3f})</text>')

    lines.append(f'<text x="{ax_x + ax_w / 2:.1f}" y="{ax_y + ax_h + 36}" text-anchor="middle" class="axis">Squared Lattice Spacing a&#178; (Fixed L_phys)</text>')
    lines.append(f'<text x="18" y="{ax_y + ax_h / 2:.1f}" transform="rotate(-90 18 {ax_y + ax_h / 2:.1f})" text-anchor="middle" class="axis">Electric Energy / Pair (&#916;E_el / &#916;N_p)</text>')

    # --- Panel B: Exact Sparse PBC Chiral Gap at m/g = 0 (showing N mod 4 parity classes) ---
    bx_x, bx_y, bx_w, bx_h = 518, 78, 375, 270
    lines.append(f'<text x="{bx_x}" y="66" class="panel">(b) Sparse PBC Gap &#916;_FS(N) at m/g = 0 (N mod 4)</text>')
    lines.append(f'<rect x="{bx_x}" y="{bx_y}" width="{bx_w}" height="{bx_h}" fill="#F8FAFC" stroke="#CBD5E1"/>')

    nf2_rows = p4["part_42b_chiral_gap_scaling"]["nf2_chiral_m0"]
    nf1_rows = p4["part_42b_chiral_gap_scaling"]["nf1_chiral_m0"]
    mu1 = p4["part_42b_chiral_gap_scaling"]["theoretical_nf1_schwinger_mass_mu1"]

    y_max_b = 1.42

    def sx_b(n_val: float) -> float:
        return bx_x + 35 + ((n_val - 4.0) / 6.5) * (bx_w - 65)

    def sy_b(v: float) -> float:
        return bx_y + bx_h - (v / y_max_b) * bx_h

    for yv in [0.0, 0.2, 0.4, 0.6, 0.8, 1.0]:
        yy = sy_b(yv)
        lines.append(f'<line x1="{bx_x}" y1="{yy:.1f}" x2="{bx_x + bx_w}" y2="{yy:.1f}" stroke="{C_GRID}"/>')
        lines.append(f'<text x="{bx_x - 8}" y="{yy + 3.5:.1f}" text-anchor="end" class="tick">{yv:.1f}</text>')

    for n_t in [4, 6, 8, 10]:
        xx = sx_b(n_t)
        lines.append(f'<line x1="{xx:.1f}" y1="{bx_y}" x2="{xx:.1f}" y2="{bx_y + bx_h}" stroke="{C_GRID}"/>')
        tag = "0 mod 4" if n_t % 4 == 0 else "2 mod 4"
        lines.append(f'<text x="{xx:.1f}" y="{bx_y + bx_h + 15}" text-anchor="middle" class="tick">N={n_t}</text>')
        lines.append(f'<text x="{xx:.1f}" y="{bx_y + bx_h + 27}" text-anchor="middle" class="tick" style="font-size:8.5px;">({tag})</text>')

    # Exact Schwinger mass mu_1 line
    ymu = sy_b(mu1)
    lines.append(f'<line x1="{bx_x}" y1="{ymu:.1f}" x2="{bx_x + bx_w}" y2="{ymu:.1f}" stroke="{C_ORANGE}" stroke-width="1.3" stroke-dasharray="5,4"/>')
    lines.append(f'<text x="{bx_x + bx_w - 6}" y="{ymu - 5:.1f}" text-anchor="end" class="tick" style="fill:{C_ORANGE};font-weight:700;">Exact &#956;_1 = g/&#8730;&#960; = {mu1:.3f}</text>')

    # Connect same N mod 4 parity classes cleanly
    nf1_0 = [r for r in nf1_rows if r["N"] % 4 == 0]
    nf1_2 = [r for r in nf1_rows if r["N"] % 4 == 2]
    nf2_0 = [r for r in nf2_rows if r["N"] % 4 == 0]
    nf2_2 = [r for r in nf2_rows if r["N"] % 4 == 2]

    for grp, col, dash in [(nf1_0, C_ORANGE, ""), (nf1_2, C_ORANGE, "5,3"), (nf2_0, C_BLUE, "")]:
        if len(grp) >= 2:
            pts = " ".join(f"{sx_b(r['N']):.1f},{sy_b(r['gap_FS']):.1f}" for r in grp)
            da = f' stroke-dasharray="{dash}"' if dash else ""
            lines.append(f'<polyline points="{pts}" fill="none" stroke="{col}" stroke-width="2.2"{da}/>')

    for r in nf1_rows:
        lines.append(f'<circle cx="{sx_b(r["N"]):.1f}" cy="{sy_b(r["gap_FS"]):.1f}" r="4.8" fill="{C_ORANGE}" stroke="#fff" stroke-width="1.2"/>')
    for r in nf2_rows:
        lines.append(f'<rect x="{sx_b(r["N"]) - 4.3:.1f}" y="{sy_b(r["gap_FS"]) - 4.3:.1f}" width="8.6" height="8.6" fill="{C_BLUE}" stroke="#fff" stroke-width="1.2"/>')

    # Legend Panel B
    lx2, ly2 = bx_x + 128, bx_y + 8
    lines.append(f'<rect x="{lx2}" y="{ly2}" width="236" height="60" rx="4" fill="#FFFFFF" stroke="#CBD5E1"/>')
    lines.append(f'<circle cx="{lx2 + 14}" cy="{ly2 + 16}" r="4" fill="{C_ORANGE}"/>')
    lines.append(f'<text x="{lx2 + 26}" y="{ly2 + 19}" class="legend">Nf=1 (N=4..10, approaches &#956;_1)</text>')
    lines.append(f'<rect x="{lx2 + 10}" y="{ly2 + 29}" width="8" height="8" fill="{C_BLUE}"/>')
    lines.append(f'<text x="{lx2 + 26}" y="{ly2 + 36}" class="legend">Nf=2 (N=4..8, D&#8804;4900, gap&#8805;0.346)</text>')
    lines.append(f'<text x="{lx2 + 10}" y="{ly2 + 52}" class="tick" style="fill:{C_RED};font-weight:700;">All finite N gapped &#8658; W1A ratchet killed</text>')

    lines.append(f'<text x="{bx_x + bx_w / 2:.1f}" y="{bx_y + bx_h + 41}" text-anchor="middle" class="axis">Staggered PBC Ring Size N (a = 1)</text>')
    lines.append(f'<text x="472" y="{bx_y + bx_h / 2:.1f}" transform="rotate(-90 472 {bx_y + bx_h / 2:.1f})" text-anchor="middle" class="axis">Spectral Gap &#916;_FS = E_1 &#8722; E_0</text>')
    lines.append("</svg>")

    svg_path = OUT_DIR / "fig2_schwinger_continuum.svg"
    svg_path.write_text("\n".join(lines), encoding="utf-8")
    _render_svg_to_pdf_png(svg_path, w, h)
    return svg_path


# =============================================================================
# FIGURE 3: LEAN 4.36 W1B (57 / 57 THEOREMS) & EPISTEMIC FIREWALL MAP
# =============================================================================

def generate_fig3_lean_map() -> pathlib.Path:
    w, h = 920, 390
    lines = _svg_header(w, h, "Figure 3: Lean 4.36 W1B Theorem Architecture & Epistemic Firewall Map")
    lines.append(
        '<text x="20" y="26" class="title">Figure 3. Machine-Checked Lean 4.36 W1B Architecture (57/57 Theorems) &amp; Falsification Firewall</text>'
    )
    lines.append(
        '<text x="20" y="43" class="subtitle">W1B_ZGradedDilation_v2.lean | 0 sorry, 42.9s build, std axioms [propext, Classical.choice, Quot.sound] | Crediting @WhatMatMeans</text>'
    )

    def box(x: int, y: int, bw: int, bh: int, fill: str, stroke: str, title: str, bullets: list[str]) -> None:
        lines.append(f'<rect x="{x}" y="{y}" width="{bw}" height="{bh}" rx="7" fill="{fill}" stroke="{stroke}" stroke-width="1.8"/>')
        lines.append(f'<text x="{x + 12}" y="{y + 20}" class="box-title" style="fill:{stroke};">{_esc(title)}</text>')
        for i, b in enumerate(bullets):
            lines.append(f'<text x="{x + 12}" y="{y + 37 + i * 15}" class="box-body">&#8226; {_esc(b)}</text>')

    # Top Parent Box
    box(
        220, 62, 480, 74, "#EFF6FF", C_BLUE,
        "Parent Definition W1B: Z-Graded Isometric Dilation (@WhatMatMeans)",
        [
            "Core Conservation: Q_Set = mu - n - d + 1 = 0, ancillary register dim 2^d",
            "Axioms (G0, G1, G2): exact isometric embedding V^dag V = I & grading conservation",
            "Verified in Lean 4.36: 15 core Phase-2 theorems + 42 Phase-3 theorems (57 / 57)",
        ],
    )

    # Arrows from parent to 3 corollary pillars
    for tx in [155, 460, 765]:
        lines.append(f'<line x1="460" y1="136" x2="{tx}" y2="168" stroke="{C_SLATE}" stroke-width="1.6"/>')
        lines.append(f'<polygon points="{tx},{170} {tx - 5},{161} {tx + 5},{161}" fill="{C_SLATE}"/>')

    # Three Corollary Pillars
    box(
        20, 170, 275, 102, "#ECFDF5", C_TEAL,
        "Cor 1: Page-Wootters Clock Invariant",
        [
            "Exact c <-> a lock & multi-cycle MCMR",
            "Null collapse when c <-> a lock broken",
            "Real ibm_fez (28,672 shots): 18.8 sigma M3",
            "Hub beats Linear 3.31x contrast / 3.21x SNR",
        ],
    )
    box(
        322, 170, 276, 102, "#FFF7ED", C_ORANGE,
        "Cor 2: Boundary Crooks & Petz",
        [
            "Exact quantum-channel Crooks identity",
            "Mixed-state Petz recovery fidelity bound",
            "Unitality & Sagawa-Ueda I_QC <= d ln 2",
            "Zero extra bound beyond canonical thermo",
        ],
    )
    box(
        625, 170, 275, 102, "#FDF2F8", C_PURPLE,
        "Cor 3: Regime B 2D DFS & Bosonization",
        [
            "Exact iff: (2 | L) & phi in pi/2 + (2pi/L)Z",
            "Zero 2D DFS proved for b > 4.6116",
            "Nf=2 Schwinger: dH_E / dtheta_- = 0",
            "a -> 0 continuum screening strengthens",
        ],
    )

    # Bottom Falsification Firewall Strip
    box(
        20, 294, 880, 80, "#FEF2F2", C_RED,
        "Epistemic Firewall (Alpoege B.6): Explicitly Falsified Claims (Do Not Resuscitate)",
        [
            "Cosmological Constant 2^-d (W0-1, P2-1C): overshoots Lambda_obs by 10^120x in exponent; Weinberg circularity.",
            "Finite-Volume 1/sqrt(p) Schwinger Ratchet (W1A, P2-1A, P3-1C): killed by unitality + 1/L finite-size gap even at m/g=0.",
            "4D Electroweak SU(2)_L Lift (W2B), MFL CoW Metaphor (W2C), & N=8 Scar Revivals (P2-2B): killed by parity/Poincare checks.",
        ],
    )
    lines.append("</svg>")

    svg_path = OUT_DIR / "fig3_lean_architecture_map.svg"
    svg_path.write_text("\n".join(lines), encoding="utf-8")
    _render_svg_to_pdf_png(svg_path, w, h)
    return svg_path


def main() -> None:
    print("Generating publication-grade figures (SVG + vector PDF + 220-DPI PNG)...")
    f1 = generate_fig1_ibm_fez()
    print(f"  [OK] {f1.name} (+ .pdf, .png)")
    f2 = generate_fig2_schwinger_continuum()
    print(f"  [OK] {f2.name} (+ .pdf, .png)")
    f3 = generate_fig3_lean_map()
    print(f"  [OK] {f3.name} (+ .pdf, .png)")
    print("All 3 figures generated cleanly.")


if __name__ == "__main__":
    main()
