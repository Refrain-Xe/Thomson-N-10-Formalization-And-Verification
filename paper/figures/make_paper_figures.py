#!/usr/bin/env python3
"""Generate publication-grade vector PDF (and PNG preview) figures for the
Thomson N=10 arXiv paper directly from the verified Lean 4 certificate data.

Outputs (written to the directory containing this script):
  - fig_gsd.pdf / fig_gsd.png           : D4d gyroelongated square bipyramid on S^2
  - fig_overview.pdf / fig_overview.png : Two-certificate untyped S3 proof architecture
  - fig_minorant.pdf / fig_minorant.png : Global [-1, 1] minorant H(t) and 7-trough log-gap
"""

from __future__ import annotations

import re
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch
from mpl_toolkits.mplot3d import Axes3D  # noqa: F401
import numpy as np
import mpmath as mp

ROOT = Path(__file__).resolve().parents[2]
OUT = Path(__file__).resolve().parent

plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "cm",
    "axes.linewidth": 0.9,
    "xtick.direction": "in",
    "ytick.direction": "in",
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})


def compute_gsd_points(z: float) -> np.ndarray:
    rho = np.sqrt(1.0 - z * z)
    s = rho / np.sqrt(2.0)
    return np.array([
        [ s,  s,  z],
        [-s,  s,  z],
        [-s, -s,  z],
        [ s, -s,  z],
        [ rho,  0.0, -z],
        [ 0.0,  rho, -z],
        [-rho,  0.0, -z],
        [ 0.0, -rho, -z],
        [ 0.0,  0.0,  1.0],
        [ 0.0,  0.0, -1.0],
    ], dtype=float)


def load_cap_minorant_from_lean():
    harm_txt = (ROOT / "formal/lean/ThomsonN10/StageB/CapCertHarmData.lean").read_text()
    S2 = int(re.search(r"def S2\s*:\s*(?:Int|ℤ)\s*:=\s*(\d+)", harm_txt).group(1))
    mH = re.search(r"def H_int\s*:\s*List (?:Int|ℤ)\s*:=\s*\[([^\]]+)\]", harm_txt)
    H_int = [int(x.strip()) for x in mH.group(1).split(",") if x.strip()]
    mRy = re.search(r"def res_y_int\s*:\s*List (?:Int|ℤ)\s*:=\s*\[([^\]]+)\]", harm_txt)
    res_y_int = [int(x.strip()) for x in mRy.group(1).split(",") if x.strip()]
    R2 = sum(abs(x) for x in res_y_int) / float(S2)
    return S2, H_int, R2


def make_fig_gsd():
    z_star = 0.42268742404398607
    pts = compute_gsd_points(z_star)

    fig = plt.figure(figsize=(8.6, 4.15))
    ax = fig.add_subplot(1, 2, 1, projection="3d")

    # Translucent unit sphere wireframe
    u = np.linspace(0, 2 * np.pi, 48)
    v = np.linspace(0, np.pi, 24)
    xs = np.outer(np.cos(u), np.sin(v))
    ys = np.outer(np.sin(u), np.sin(v))
    zs = np.outer(np.ones_like(u), np.cos(v))
    ax.plot_surface(xs, ys, zs, color="#e8eef5", alpha=0.22, linewidth=0, shade=True)
    ax.plot_wireframe(xs, ys, zs, rstride=4, cstride=6, color="#9fb3c8", alpha=0.24, linewidth=0.5)

    # Equatorial circle
    th = np.linspace(0, 2 * np.pi, 120)
    ax.plot(np.cos(th), np.sin(th), np.zeros_like(th), "--", color="#7a8fa6", lw=0.75, alpha=0.6)

    # Three shortest edge classes:
    # - pole-ring adjacent (nu6 = +z* = 0.4227, mult 8): crimson
    # - cross-ring adjacent (nu5 = 0.4021, mult 8): teal
    # - square sides (nu4 = z*^2 = 0.1787, mult 8): navy
    for i in range(10):
        for j in range(i + 1, 10):
            d = float(np.dot(pts[i], pts[j]))
            if abs(d - z_star) < 0.005:
                ax.plot(*zip(pts[i], pts[j]), color="#dc2626", lw=1.55, alpha=0.88)
            elif abs(d - 0.402107) < 0.005:
                ax.plot(*zip(pts[i], pts[j]), color="#0f766e", lw=1.65, alpha=0.92)
            elif abs(d - z_star ** 2) < 0.005:
                ax.plot(*zip(pts[i], pts[j]), color="#1d4ed8", lw=1.75, alpha=0.92)

    # Vertices by orbit
    ax.scatter(pts[:4, 0], pts[:4, 1], pts[:4, 2], s=66, color="#1d4ed8",
               edgecolor="white", linewidth=1.0, zorder=10, label="Upper square ($+z^*$)")
    ax.scatter(pts[4:8, 0], pts[4:8, 1], pts[4:8, 2], s=64, color="#0f766e",
               edgecolor="white", linewidth=1.0, marker="s", zorder=10, label="Lower square ($-z^*$)")
    ax.scatter(pts[8:, 0], pts[8:, 1], pts[8:, 2], s=84, color="#dc2626",
               edgecolor="white", linewidth=1.0, marker="^", zorder=11, label=r"Poles $(0,0,\pm 1)$")

    # Clean vertex labels
    offsets = [
        (0.06, -0.22, 0.07), (-0.15, 0.13, 0.09), (-0.15, -0.16, 0.10), (0.16, -0.14, 0.09),
        (0.16, -0.02, -0.14), (0.04, 0.16, -0.12), (-0.16, 0.11, -0.14), (-0.04, -0.19, -0.12),
        (0.08, 0.06, 0.09), (0.08, 0.06, -0.15),
    ]
    for idx in range(10):
        p = pts[idx]
        dx, dy, dz = offsets[idx]
        ax.text(p[0] + dx, p[1] + dy, p[2] + dz, f"${idx}$", fontsize=8.4, color="#111827")

    ax.set_box_aspect([1, 1, 1])
    ax.set_xlim([-1.15, 1.15])
    ax.set_ylim([-1.15, 1.15])
    ax.set_zlim([-1.15, 1.15])
    ax.view_init(elev=18, azim=24)
    ax.set_axis_off()
    ax.set_title(r"$D_{4d}$ Gyroelongated Square Bipyramid $X_{\mathrm{GSD}}(z^*)$", fontsize=10.2, pad=2)
    ax.legend(loc="lower center", bbox_to_anchor=(0.5, -0.07), ncol=2, frameon=False, fontsize=7.9)

    # Right panel: inner-product spectrum across all 45 pairs
    ax2 = fig.add_subplot(1, 2, 2)
    levels = [
        (r"$\nu_0$", -1.00000000, 1, "#b91c1c", "pole–pole"),
        (r"$\nu_1$", -0.75943645, 8, "#64748b", "cross-ring far"),
        (r"$\nu_2$", -0.64267068, 4, "#64748b", "square diag."),
        (r"$\nu_3$", -0.42268742, 8, "#64748b", "pole–ring far"),
        (r"$\nu_4$",  0.17866466, 8, "#1d4ed8", "square side"),
        (r"$\nu_5$",  0.40210713, 8, "#0f766e", "cross-ring near"),
        (r"$\nu_6$",  0.42268742, 8, "#dc2626", "pole–ring near"),
    ]
    xs_pos = [lv[1] for lv in levels]
    mults = [lv[2] for lv in levels]
    cols = [lv[3] for lv in levels]

    ax2.axvline(-0.8, color="#b91c1c", ls=":", lw=1.2)
    ax2.axvspan(-1.08, -0.8, color="#fee2e2", alpha=0.58, label=r"Antipodal zone $[-1, -4/5)$")
    ax2.axvspan(-0.8, 1.0, color="#d1fae5", alpha=0.45, label=r"Excluded domain $[-4/5, 1]$")

    ax2.bar(xs_pos, mults, width=0.017, color=cols, edgecolor="#111827", linewidth=0.7, zorder=5)
    for idx, (sym, xval, mult, col, desc) in enumerate(levels):
        if idx == 5:
            ax2.annotate(f"{sym}\n({mult})", xy=(xval, mult), xytext=(xval - 0.105, mult + 1.45),
                         fontsize=8.0, ha="center", arrowprops=dict(arrowstyle="-", lw=0.6, color="#475569"))
        elif idx == 6:
            ax2.annotate(f"{sym}\n({mult})", xy=(xval, mult), xytext=(xval + 0.115, mult + 1.45),
                         fontsize=8.0, ha="center", arrowprops=dict(arrowstyle="-", lw=0.6, color="#475569"))
        elif idx == 0:
            ax2.text(xval + 0.025, mult + 0.35, f"{sym}\n({mult})", fontsize=8.0, ha="center", va="bottom")
        elif idx == 1:
            ax2.text(xval + 0.018, mult + 0.35, f"{sym}\n({mult})", fontsize=8.0, ha="center", va="bottom")
        else:
            ax2.text(xval, mult + 0.35, f"{sym}\n({mult})", fontsize=8.0, ha="center", va="bottom")

    ax2.set_xlim(-1.08, 0.68)
    ax2.set_ylim(0, 12.2)
    ax2.set_xlabel(r"Pairwise inner product $t_{ij} = \langle x_i, x_j \rangle$", fontsize=9.5)
    ax2.set_ylabel("Multiplicity (total 45 pairs)", fontsize=9.5)
    ax2.set_title(r"Inner-product spectrum at $z^* \approx 0.4226874$", fontsize=10.2)
    ax2.legend(loc="upper center", bbox_to_anchor=(0.45, 0.99), frameon=True,
               facecolor="white", framealpha=0.93, fontsize=7.8)
    ax2.grid(axis="y", ls="--", alpha=0.35)

    plt.tight_layout()
    fig.savefig(OUT / "fig_gsd.pdf", bbox_inches="tight")
    fig.savefig(OUT / "fig_gsd.png", dpi=220, bbox_inches="tight")
    plt.close(fig)


def make_fig_overview():
    fig, ax = plt.subplots(figsize=(9.4, 4.45))
    ax.set_xlim(0, 100)
    ax.set_ylim(0, 50)
    ax.axis("off")

    def box(x, y, w, h, title, body, fc, ec, title_col="#0f172a"):
        p = FancyBboxPatch((x, y), w, h, boxstyle="round,pad=0.6,rounding_size=1.4",
                           facecolor=fc, edgecolor=ec, linewidth=1.3)
        ax.add_patch(p)
        ax.text(x + w / 2, y + h - 2.1, title, ha="center", va="top",
                fontsize=8.6, fontweight="bold", color=title_col)
        ax.text(x + w / 2, y + h / 2 - 1.5, body, ha="center", va="center",
                fontsize=7.5, color="#1e293b", linespacing=1.30)

    def arrow(x1, y1, x2, y2, label=None, lx=None, ly=None, col="#334155"):
        arr = FancyArrowPatch((x1, y1), (x2, y2), arrowstyle="-|>",
                              mutation_scale=11, linewidth=1.2, color=col)
        ax.add_patch(arr)
        if label:
            ax.text(lx if lx is not None else (x1 + x2) / 2,
                    ly if ly is not None else (y1 + y2) / 2,
                    label, fontsize=7.3, ha="center", va="center",
                    color=col, bbox=dict(facecolor="white", edgecolor="none", pad=1.0))

    # Top input box
    box(21, 40.5, 58, 8.0,
        r"Input: $x \in \mathrm{SphereConfig}\;10$ with $E(x) \leq E_{\mathrm{gsd,hi}}$",
        r"Two untyped $S_3$-invariant 3-point SDP certificates act in tandem (no typed slabs)",
        "#f8fafc", "#475569")

    # Left: Antipodal forcing cert
    box(2, 22.8, 29, 12.6,
        r"Cert 2: Antipodal Forcing",
        r"Untyped $S_3$ 3-pt SDP on $[-4/5, 1]$" + "\n"
        r"$M=6, K=6$, scale $S_2 = 2^{72}$" + "\n"
        r"Excludes $m := \min t_{ij} \geq -4/5$ ($> 9.026\times 10^{-3}$)" + "\n"
        r"$\Rightarrow \exists (i_0,j_0):\; t_{i_0 j_0} < -4/5$",
        "#fef2f2", "#dc2626", "#991b1b")

    # Center: Global cap cert
    box(35.5, 22.8, 29, 12.6,
        r"Cert 1: Global Cap $[-1, 1]$",
        r"Single untyped $S_3$ 3-pt SDP on $[-1, 1]$" + "\n"
        r"$M=10, K=10$, scale $S_2 = 2^{160}$" + "\n"
        r"$19$ parallel $2\text{D}$-Kronecker slices" + "\n"
        r"$2\Delta_{\mathrm{cap}}-R_2 \leq 9.46\times 10^{-17} < 5\times 10^{-16}$",
        "#eff6ff", "#2563eb", "#1e40af")

    # Right: L3 Bernstein tubes
    box(69, 22.8, 29, 12.6,
        r"L3: $7$-Piece Bernstein Tubes",
        r"Degree-$37$ $P_\varepsilon(y)\geq 0$ on $7$ pieces" + "\n"
        r"Zero spurious contacts on $[-1, 1)$" + "\n"
        r"Forces every $t_{ij} \in [-1, -1+10^{-7}]$" + "\n"
        r"or $\nu_k(z^*)\pm 5\times 10^{-5}$ ($k=1..6$)",
        "#f0fdf4", "#16a34a", "#166534")

    # Bottom right/center: L4-L5 Rigidity + Gram-Schmidt
    box(52, 4.6, 46, 12.9,
        r"L4–L5: Zero-DFS Rigidity & Gram–Schmidt Alignment",
        r"Color-$0$ pair $(p_0,p_1)$ $\to$ $5$ scale-$10^8$ Gram $\det_3/\det_4$ lemmas" + "\n"
        r"Uniquely identify $S_{10}$ orbit $(U, L, p_0, p_1)$ with zero DFS / backtracking" + "\n"
        r"Gram–Schmidt frame on $(w_8, w_4, w_5)$ ($w := x\circ\sigma$, zero SVD) $\Rightarrow$" + "\n"
        r"$\|y - P\|_F^2 \leq 67\times 10^{-8} \leq (1/500)^2$ ($y := g_1(w)$, $P := X_{\mathrm{GSD}}(z^*)$)",
        "#fefce8", "#ca8a04", "#854d0e")

    # Bottom left: L6 Local strict minimality
    box(2, 4.6, 44, 12.9,
        r"L6: Strict Local Minimality on $(1/500)$-Ball",
        r"IVT $z^* \in [z^*_{\mathrm{lo}}, z^*_{\mathrm{hi}}]$ (width $10^{-18}$, $\mathrm{critGap}(z^*)=0$)" + "\n"
        r"Compact gauge $g \in O(3)$ + algebraic Bregman–Young" + "\n"
        r"$30\times 30$ integer Cholesky (scale $10^8$): $\mu \geq 991/100000$" + "\n"
        r"Internal coercivity: $E(y) - E(P) \geq \frac{1}{200}\|g(y)-P\|_F^2$",
        "#f5f3ff", "#7c3aed", "#5b21b6")

    # Arrows
    arrow(36, 39.85, 18, 36.05, "AntiForcingCert", 21.5, 39.1, "#dc2626")
    arrow(50, 39.85, 50, 36.05, "CapCert", 55.8, 38.0, "#2563eb")
    arrow(65.15, 29.1, 68.35, 29.1, None, col="#16a34a")
    arrow(83.5, 22.15, 83.5, 18.15, "7 disjoint tubes", 90.8, 20.1, "#ca8a04")
    # Route near-antipodal pair from Cert 2 to L4-L5 cleanly without touching any box
    ax.plot([16.5, 16.5, 49.0, 49.0], [22.15, 19.7, 19.7, 13.5], color="#dc2626", lw=1.15)
    arrow(49.0, 13.5, 51.35, 13.5, None, col="#dc2626")
    ax.text(32.5, 19.7, r"$\exists$ pair $t_{i_0 j_0} < -4/5$", fontsize=7.2, ha="center", va="center",
            color="#dc2626", bbox=dict(facecolor="white", edgecolor="none", pad=1.2))
    arrow(51.35, 9.6, 46.65, 9.6, None, col="#7c3aed")

    ax.text(50.0, 1.3,
            r"$\Rightarrow$ Global optimality & $O(3)\times S_{10}$ uniqueness (thomson_ten, thomson_ten_unique, thomson_ten_main)",
            ha="center", va="center", fontsize=8.1, fontweight="bold", color="#3b0764")

    plt.tight_layout()
    fig.savefig(OUT / "fig_overview.pdf", bbox_inches="tight")
    fig.savefig(OUT / "fig_overview.png", dpi=220, bbox_inches="tight")
    plt.close(fig)


def make_fig_minorant():
    S2, H_int, R2 = load_cap_minorant_from_lean()

    z_star = 0.42268742404398607
    r2 = 1.0 - z_star ** 2
    sq2 = np.sqrt(2.0)
    nus = [
        -1.0,
        -(r2 * sq2 / 2.0 + z_star ** 2),
        2.0 * z_star ** 2 - 1.0,
        -z_star,
        z_star ** 2,
        r2 * sq2 / 2.0 - z_star ** 2,
        z_star,
    ]

    ts_base = np.linspace(-1.0, 0.92, 950)
    ts_fine = []
    for nu in nus:
        for delta in np.geomspace(1e-7, 0.03, 50):
            if -1.0 <= nu - delta <= 0.92:
                ts_fine.append(nu - delta)
            if -1.0 <= nu + delta <= 0.92:
                ts_fine.append(nu + delta)
        ts_fine.append(nu)
    ts = np.unique(np.concatenate([ts_base, np.array(ts_fine)]))

    mp.mp.dps = 50
    S2_mp = mp.mpf(S2)
    coeffs_mp = [mp.mpf(c) for c in H_int]
    R2_mp = mp.mpf(str(R2))

    phi_vals = np.empty_like(ts)
    H_vals = np.empty_like(ts)
    gap_vals = np.empty_like(ts)

    for idx, tv in enumerate(ts):
        tm = mp.mpf(str(float(tv)))
        acc = mp.mpf(0)
        for c in reversed(coeffs_mp):
            acc = acc * tm + c
        h = acc / S2_mp
        ph = mp.mpf(1) / mp.sqrt(2 - 2 * tm)
        g = (1 + R2_mp) * ph - h
        phi_vals[idx] = float(ph)
        H_vals[idx] = float(h)
        gap_vals[idx] = max(float(g), 1e-22)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 3.85))

    # Left panel: phi(t) vs H(t) on the ENTIRE interval [-1, 1)
    ax1.plot(ts, phi_vals, color="#0f172a", lw=2.0, label=r"$\varphi(t) = (2-2t)^{-1/2}$")
    ax1.plot(ts, H_vals, color="#dc2626", lw=1.4, ls="--", label=r"$H(t)$ (deg-18 global $S_3$ minorant)")
    ax1.plot(nus, [1.0 / np.sqrt(2.0 - 2.0 * nu) for nu in nus], "o", color="#2563eb", ms=4.4, zorder=6,
             label=r"$\nu_0,\dots,\nu_6$ of $X_{\mathrm{GSD}}(z^*)$")
    ax1.set_xlim(-1.03, 0.95)
    ax1.set_ylim(0.45, 2.75)
    ax1.set_xlabel(r"Inner product $t = \langle x_i, x_j \rangle$", fontsize=9.5)
    ax1.set_ylabel("Pair potential value", fontsize=9.5)
    ax1.set_title(r"Global minorant $H(t) \leq (1+R_2)\varphi(t)$ on $[-1, 1)$", fontsize=10.0)
    ax1.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.93, fontsize=8.0)
    ax1.grid(True, ls="--", alpha=0.35)

    # Right panel: log10 gap showing ALL 7 exact zero-gap troughs and ZERO spurious contacts
    eps_y = 5e-16
    bern_locus = (eps_y + R2) * phi_vals
    ax2.semilogy(ts, gap_vals, color="#1d4ed8", lw=1.25, label=r"$(1+R_2)\varphi(t) - H(t)$")
    ax2.semilogy(ts, bern_locus, color="#dc2626", ls="--", lw=1.15,
                 label=r"$P_\varepsilon(y)=0$ locus $(\varepsilon_y+R_2)\varphi(t)$")
    ax2.axhline(4.72764825e-17, color="#0f766e", ls=":", lw=1.2,
                label=r"Per-pair budget $\Delta_{\mathrm{cap}} \leq 4.73\times 10^{-17}$")

    for k, nu in enumerate(nus):
        ax2.axvline(nu, color="#94a3b8", ls=":", lw=0.72, zorder=1)
        if k == 0:
            ax2.text(nu + 0.045, 2.2e-1, r"$\nu_0$", fontsize=8.0, ha="center", color="#334155")
        elif k == 5:
            ax2.text(nu - 0.055, 2.2e-1, r"$\nu_5$", fontsize=8.0, ha="center", color="#334155")
        elif k == 6:
            ax2.text(nu + 0.060, 2.2e-1, r"$\nu_6$", fontsize=8.0, ha="center", color="#334155")
        else:
            ax2.text(nu, 2.2e-1, rf"$\nu_{k}$", fontsize=8.0, ha="center", color="#334155")

    ax2.set_xlim(-1.03, 0.92)
    ax2.set_ylim(1e-23, 1.8)
    ax2.set_xlabel(r"Inner product $t = \langle x_i, x_j \rangle$", fontsize=9.5)
    ax2.set_ylabel(r"Minorant gap $(1+R_2)\varphi(t) - H(t)$", fontsize=9.5)
    ax2.set_title(r"Seven exact troughs at $\nu_0,\dots,\nu_6$ (zero spurious contacts)", fontsize=10.0)
    ax2.legend(loc="lower right", frameon=True, facecolor="white", framealpha=0.94, fontsize=7.4)
    ax2.grid(True, which="major", ls="--", alpha=0.35)

    plt.tight_layout()
    fig.savefig(OUT / "fig_minorant.pdf", bbox_inches="tight")
    fig.savefig(OUT / "fig_minorant.png", dpi=220, bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig_gsd()
    make_fig_overview()
    make_fig_minorant()
    print("Generated fig_gsd, fig_overview, fig_minorant (.pdf and .png) in", OUT)
