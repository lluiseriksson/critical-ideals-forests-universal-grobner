#!/usr/bin/env python3
"""
Generate publication-grade vector figures for the paper using exact integer
and high-precision mpmath arithmetic.
Author: Lluis Eriksson
"""

import json
import os
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches
import mpmath as mp
import networkx as nx

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO_ROOT, "verify"))
from verify_zero_float import (
    tree_dp_rooted,
    simplicial_complex_Delta,
    affine_hilbert_formula,
    construct_weighted_x,
)

mp.mp.dps = 50
FIG_DIR = os.path.join(REPO_ROOT, "paper", "figures")
os.makedirs(FIG_DIR, exist_ok=True)


def make_fig1():
    """
    Figure 1: Parter-Vertex Decomposition and Weighted M-Matrix Realization on
    Corrales-Valencia's 9-vertex caterpillar C (Example 3.1 of arXiv:1504.06239v2)
    with S = {v1, v5, v7} (0-indexed {0, 4, 6}).
    """
    # Exact 9-vertex caterpillar C: 0-1, 1-2, 1-3, 1-4, 4-5, 5-6, 5-7, 5-8
    # (1-indexed v1..v9: v2=1, v5=4, v6=5)
    edges = [(0, 1), (1, 2), (1, 3), (1, 4), (4, 5), (5, 6), (5, 7), (5, 8)]
    T = nx.Graph(edges)
    S = {0, 4, 6}  # v1, v5, v7 in 1-indexed notation
    weights = {i: 1 for i in range(9)}
    x_map = construct_weighted_x(T, S, weights, 20)
    nu2, _, _ = tree_dp_rooted(T, S, 1)

    pos = {
        0: (-2.2, 0.0),
        1: (-1.1, 0.0),
        2: (-1.1, 1.05),
        3: (-1.1, -1.05),
        4: (0.0, 0.0),
        5: (1.1, 0.0),
        6: (2.2, 0.0),
        7: (1.1, 1.05),
        8: (1.1, -1.05),
    }

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3), gridspec_kw={"width_ratios": [1.25, 1.0]})

    # Left panel: Caterpillar C with S highlighted and Parter vertices v2, v6 boxed
    for u, v in edges:
        style = "--" if (u in (1, 5) or v in (1, 5)) else "-"
        color = "#888888" if style == "--" else "#333333"
        ax1.plot([pos[u][0], pos[v][0]], [pos[u][1], pos[v][1]], linestyle=style, color=color, lw=1.8, zorder=1)

    for v in range(9):
        x, y = pos[v]
        if v in (1, 5):
            fc = "#d95f02"  # Parter vertices
            ec = "#7f2704"
            sz = 620
        elif v in S:
            fc = "#1b9e77"  # Vertices in S
            ec = "#00441b"
            sz = 540
        else:
            fc = "#7570b3"  # Regular non-S leaves
            ec = "#3f007d"
            sz = 520
        ax1.scatter([x], [y], s=sz, c=fc, edgecolors=ec, linewidths=1.8, zorder=3)
        ax1.text(x, y, f"$v_{v+1}$", ha="center", va="center", color="white", fontsize=10.5, fontweight="bold", zorder=4)
        # Annotate exact x_v(t)
        if v in S:
            lbl = "t"
        else:
            lbl = f"{x_map[v].numerator}/{x_map[v].denominator}" if x_map[v].denominator != 1 else f"{x_map[v].numerator}"
        dy = 0.34 if y >= 0 else -0.38
        if v in (0, 6):
            dy = -0.36
        ax1.text(x, y + dy, f"$x_{v+1}={lbl}$", ha="center", va="center", fontsize=8.8, color="#222222")

    # Legend patches
    p_s = patches.Patch(facecolor="#1b9e77", edgecolor="#00441b", label=r"$u \in S$: $x_u(t)=t$")
    p_p = patches.Patch(facecolor="#d95f02", edgecolor="#7f2704", label=r"Parter vertex ($m(v)\geq 2$): $x_v=0$")
    p_l = patches.Patch(facecolor="#7570b3", edgecolor="#3f007d", label=r"Base-case leaf ($c=1$): $x_w=0$")
    ax1.legend(handles=[p_s, p_p, p_l], loc="lower center", bbox_to_anchor=(0.5, -0.18), ncol=1, frameon=True, fontsize=8.5)
    ax1.set_title(r"(a) Caterpillar $\mathcal{C}$, $S=\{v_1,v_5,v_7\}$ ($\nu_2(\mathcal{C}^{\ell(S)})=" + str(nu2) + r"$, corank $2$)", fontsize=10.5)
    ax1.set_xlim(-2.85, 2.85)
    ax1.set_ylim(-1.65, 1.65)
    ax1.axis("off")

    # Right panel: 50-digit mpmath eigenvalue spectrum of L(C, x(t)) vs t
    t_grid = [10, 20, 40, 80, 160, 320]
    min_zero_eigs = []
    min_nz_eigs = []
    for tv in t_grid:
        xm = construct_weighted_x(T, S, weights, tv)
        L = mp.matrix(9, 9)
        for i in range(9):
            L[i, i] = mp.mpf(xm[i].numerator) / mp.mpf(xm[i].denominator)
            for nb in T.neighbors(i):
                L[i, nb] = mp.mpf(-1)
        evs = sorted([abs(ev) for ev in mp.eigsy(L, eigvals_only=True)])
        # exact corank = 2 -> evs[0], evs[1] vanish; evs[2] is smallest nonzero singular value
        min_zero_eigs.append(float(mp.log10(max(evs[1], mp.mpf("1e-50")))))
        min_nz_eigs.append(float(mp.log10(evs[2])))

    ax2.plot(t_grid, min_nz_eigs, "o-", color="#1b9e77", lw=2.0, markersize=6, label=r"$\log_{10} |\lambda_3(L(\mathcal{C}, x(t)))|$ (nonzero)")
    ax2.plot(t_grid, min_zero_eigs, "s--", color="#d95f02", lw=2.0, markersize=6, label=r"$\log_{10} |\lambda_2(L(\mathcal{C}, x(t)))|$ (kernel floor)")
    ax2.axhline(-45, color="#999999", linestyle=":", lw=1.1)
    ax2.set_xscale("log")
    ax2.set_xlabel(r"Scaling parameter $t$", fontsize=9.8)
    ax2.set_ylabel(r"$\log_{10} |\lambda_k|$ (50-digit $\mathtt{mpmath}$)", fontsize=9.8)
    ax2.set_title(r"(b) Exact rank-$7$ spectral gap of $L(\mathcal{C}, x(t))$", fontsize=10.5)
    ax2.grid(True, alpha=0.3)
    ax2.legend(loc="center right", fontsize=8.5, frameon=True)

    plt.tight_layout()
    out1 = os.path.join(FIG_DIR, "fig1_parter_mmatrix.pdf")
    plt.savefig(out1, bbox_inches="tight")
    plt.close()
    print(f"Saved {out1}")


def make_fig2():
    """
    Figure 2: Exact Affine Hilbert Functions H^{aff}(d) = sum_{S in Delta_j} binom(d, |S|)
    across Corrales-Valencia's 9-vertex caterpillar C (j=5,6,7,8,9) and forest K_{1,3} + K_{1,3} (j=5,6,7).
    """
    C9 = nx.Graph([(0,1),(1,2),(1,3),(1,4),(4,5),(5,6),(5,7),(5,8)])
    F8 = nx.Graph([(0,1),(0,2),(0,3),(4,5),(4,6),(4,7)])
    ds = list(range(0, 7))

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.0, 4.1))
    colors = ["#1b9e77", "#d95f02", "#7570b3", "#e7298a", "#66a61e"]

    for idx, j in enumerate([5, 6, 7, 8, 9]):
        faces = simplicial_complex_Delta(C9, j)
        delta = max(len(S) for S in faces)
        vals = [affine_hilbert_formula(faces, d) for d in ds]
        ax1.plot(ds, vals, "o-", color=colors[idx], lw=2.0, markersize=5.5,
                 label=rf"$j={j}$ ($\dim={delta}$)")
    ax1.set_yscale("log")
    ax1.set_xlabel(r"Degree filtration bound $d$", fontsize=9.8)
    ax1.set_ylabel(r"Affine Hilbert function $H^{\mathrm{aff}}(d)$", fontsize=9.8)
    ax1.set_title(r"(a) Caterpillar $\mathcal{C}$ ($n=9$, $\nu_2=4$): exact $H^{\mathrm{aff}}(d)$", fontsize=10.5)
    ax1.grid(True, which="both", alpha=0.25)
    ax1.legend(loc="upper left", fontsize=8.5, frameon=True)

    for idx, j in enumerate([5, 6, 7, 8]):
        faces = simplicial_complex_Delta(F8, j)
        delta = max(len(S) for S in faces)
        vals = [affine_hilbert_formula(faces, d) for d in ds]
        ax2.plot(ds, vals, "s-", color=colors[idx], lw=2.0, markersize=5.5,
                 label=rf"$j={j}$ ($\dim={delta}$)")
    ax2.set_yscale("log")
    ax2.set_xlabel(r"Degree filtration bound $d$", fontsize=9.8)
    ax2.set_ylabel(r"Affine Hilbert function $H^{\mathrm{aff}}(d)$", fontsize=9.8)
    ax2.set_title(r"(b) Forest $K_{1,3} \sqcup K_{1,3}$ ($n=8$, $\nu_2=4$): exact $H^{\mathrm{aff}}(d)$", fontsize=10.5)
    ax2.grid(True, which="both", alpha=0.25)
    ax2.legend(loc="upper left", fontsize=8.5, frameon=True)

    plt.tight_layout()
    out2 = os.path.join(FIG_DIR, "fig2_hilbert_curves.pdf")
    plt.savefig(out2, bbox_inches="tight")
    plt.close()
    print(f"Saved {out2}")


if __name__ == "__main__":
    make_fig1()
    make_fig2()
