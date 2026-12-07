#!/usr/bin/env python3
"""
Generate publication-grade 3-panel Computer Modern figure for Cycle 48
(AIRR.SCIENCE ARR-2026-60ET47YATR841AN6).
"""
import os
import math
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "cm",
    "axes.edgecolor": "#333333",
    "axes.linewidth": 0.8,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.labelsize": 9.5,
    "axes.titlesize": 10.2,
    "legend.fontsize": 7.8,
})

os.makedirs("figures", exist_ok=True)

fig, axes = plt.subplots(1, 3, figsize=(13.6, 4.35), dpi=300)
fig.subplots_adjust(left=0.055, right=0.985, bottom=0.165, top=0.86, wspace=0.28)

# =========================================================================
# Panel (a): Progression of Affine-Line Closure Threshold eta_0
# =========================================================================
ax = axes[0]
labels_a = [
    r"$1/12$" + "\n(C42–43)",
    r"$1/9$" + "\n(C45)",
    r"$1/7$" + "\n(C46)",
    r"$1/6$" + "\n(C47)",
    r"$3\sqrt{3}-5$" + "\n(C48 Add.)",
    r"$(\sqrt{2}-1)/2$" + "\n(C48 Gen.)",
]
vals_a = [1/12, 1/9, 1/7, 1/6, 3*math.sqrt(3) - 5, (math.sqrt(2) - 1)/2]
colors_a = ["#94a3b8", "#64748b", "#475569", "#2563eb", "#dc2626", "#f59e0b"]
x_a = np.arange(len(vals_a))

bars_a = ax.bar(x_a, vals_a, width=0.60, color=colors_a, edgecolor="#1e293b", linewidth=0.7, zorder=3)
ax.axhline(0.196, color="#991b1b", linestyle="--", linewidth=0.95, zorder=4,
           label=r"Operational $\eta_0 = 0.196$ ($q \geq 5$)")
ax.axhline(1/6, color="#1d4ed8", linestyle=":", linewidth=0.9, zorder=2,
           label=r"Prior Factor-1 limit $1/6$")

for bar, v in zip(bars_a, vals_a):
    ax.text(bar.get_x() + bar.get_width()/2, v + 0.0045, f"{v:.4f}",
            ha="center", va="bottom", fontsize=7.6, fontweight="bold", color="#111827")

ax.set_xticks(x_a)
ax.set_xticklabels(labels_a, fontsize=7.0)
ax.set_ylim(0, 0.248)
ax.set_ylabel(r"Closure threshold $\eta_0$")
ax.set_title(r"(a) Anchor Hamming Closure Rigidity", pad=8, fontweight="bold")
ax.grid(axis="y", linestyle="--", alpha=0.35, zorder=0)
ax.legend(loc="upper left", frameon=True, framealpha=0.92, edgecolor="#cbd5e1")
ax.spines["top"].set_visible(False)
ax.spines["right"].set_visible(False)

# =========================================================================
# Panel (b): Planar-Nonplanar JBS + Max-2-Plane d_min(q) Boost Factors
# =========================================================================
ax = axes[1]
qs_b = [3, 4, 5, 7, 8, 9, 11, 13, 16, 19, 23, 25, 49]
old_d = [2/117, 1/20, 39/775, 15/287, 7/200, 1/45, 279/6308, 45/1678, 3/272, 324/15111, 18/1812, 2/325, 6/2450]
new_d = [11/117, 1/10, 1/10, 1/14, 5/72, 7/90, 7/132, 9/182, 11/272, 3/95, 5/184, 3/130, 85/6321]
boosts = [n / o for o, n in zip(old_d, new_d)]
baer = {9, 16, 25, 49}
settled_new = {13, 16, 19, 23, 25, 49}

colors_b = []
for q in qs_b:
    if q in baer:
        colors_b.append("#dc2626")
    elif q in settled_new:
        colors_b.append("#0f766e")
    else:
        colors_b.append("#2563eb")

x_b = np.arange(len(qs_b))
bars_b = ax.bar(x_b, boosts, width=0.68, color=colors_b, edgecolor="#1e293b", linewidth=0.65, zorder=3)
ax.axhline(1.0, color="#64748b", linestyle="--", linewidth=0.9, zorder=2)

for idx, (bar, bval) in enumerate(zip(bars_b, boosts)):
    ax.text(bar.get_x() + bar.get_width()/2, bval + 0.12, f"{bval:.2f}x",
            ha="center", va="bottom", fontsize=6.7, fontweight="bold", color="#111827", rotation=55)

from matplotlib.patches import Patch
legend_b = [
    Patch(facecolor="#dc2626", edgecolor="#1e293b", label=r"Baer squares ($q \in \{9,16,25,49\}$)"),
    Patch(facecolor="#0f766e", edgecolor="#1e293b", label=r"Newly exact non-squares ($13,19,23$)"),
    Patch(facecolor="#2563eb", edgecolor="#1e293b", label=r"Open non-squares ($3,4,5,7,8,11$)"),
]
ax.set_xticks(x_b)
ax.set_xticklabels([str(q) for q in qs_b], fontsize=7.8)
ax.set_xlabel(r"Prime power $q$")
ax.set_ylabel(r"Boost factor $d_{\min}^{\mathrm{new}}(q) / d_{\min}^{\mathrm{C47}}(q)$")
ax.set_ylim(0, 6.75)
ax.set_title(r"(b) Non-Line Cliff Boost ($1.20\times$–$5.50\times$)", pad=8, fontweight="bold")
ax.grid(axis="y", linestyle="--", alpha=0.35, zorder=0)
ax.legend(handles=legend_b, loc="upper center", frameon=True, framealpha=0.92, edgecolor="#cbd5e1", fontsize=7.2)
ax.spines["top"].set_visible(False)
ax.spines["right"].set_visible(False)

# =========================================================================
# Panel (c): Exact Frontier (q >= 13) & Universal O(1) Breaking Fraction 1/C
# =========================================================================
ax = axes[2]
qs_c = [3, 4, 5, 7, 8, 9, 11, 13, 16, 19, 23, 25, 49]
# Fraction of exact asymptotic gap q^{-2} captured:
# 1.0 = exact determination lambda*_q(d,1) = c_q(d,0) for ALL d >= 2
frac_d2 = [0.0, 0.0, 1/9, 1/5, 1/3, 1/2, 1/2, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0]
frac_d3 = [1/12, 1/19, 1/7, 1/4, 1/3, 1/2, 1/2, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0]
x_c = np.arange(len(qs_c))

# Shaded exact zone q >= 13
ax.axvspan(6.5, 12.6, color="#dcfce7", alpha=0.55, zorder=0)
ax.axvline(6.5, color="#15803d", linestyle="--", linewidth=1.1, zorder=2)

w = 0.36
# For open 7: plot paired bars (d >= 2 vs d >= 3)
open_idx = np.arange(7)
b_d2 = ax.bar(open_idx - w/2, frac_d2[:7], width=w, color="#2563eb", edgecolor="#1e293b", linewidth=0.6,
              zorder=3, label=r"Open $7$: $1/C(q)$ ($d \geq 2$)")
b_d3 = ax.bar(open_idx + w/2, frac_d3[:7], width=w, color="#f59e0b", edgecolor="#1e293b", linewidth=0.6,
              zorder=3, label=r"Open $7$: $1/C(q)$ ($d \geq 3$)")

# For newly settled 6: solid green/emerald bars at 1.0
set_idx = np.arange(7, 13)
bar_cols_set = ["#059669" if qs_c[i] != 13 else "#047857" for i in set_idx]
b_set = ax.bar(set_idx, [1.0]*6, width=0.62, color=bar_cols_set, edgecolor="#1e293b", linewidth=0.65,
               zorder=3, label=r"Exact $\lambda^*_q = c_q(d,0)$ ($\forall d \geq 2$)")

# Annotate open-7 fractions cleanly with zero overlap
ann_open = [
    (0 + w/2,        1/12 + 0.022, r"$1/12$"),
    (1 + w/2,        1/19 + 0.022, r"$1/19$"),
    (2 - w/2 - 0.10, 1/9  + 0.022, r"$1/9$"),
    (2 + w/2 + 0.04, 1/7  + 0.055, r"$1/7$"),
    (3 - w/2 - 0.10, 1/5  + 0.022, r"$1/5$"),
    (3 + w/2 + 0.04, 1/4  + 0.055, r"$1/4$"),
    (4,              1/3  + 0.025, r"$1/3$"),
    (5,              1/2  + 0.025, r"$1/2$"),
    (6,              1/2  + 0.025, r"$1/2$"),
]
for xp, yp, txt in ann_open:
    ax.text(xp, yp, txt, ha="center", va="bottom", fontsize=6.4, fontweight="bold", color="#111827")

ax.text(9.5, 1.04, r"ALL $q \geq 13$ EXACT!", ha="center", va="bottom",
        fontsize=8.3, fontweight="bold", color="#14532d")
ax.text(7, 0.50, "Concave Dual", ha="center", va="center", rotation=90,
        fontsize=7.2, fontweight="bold", color="#ffffff")

ax.set_xticks(x_c)
ax.set_xticklabels([str(q) for q in qs_c], fontsize=7.8)
ax.set_xlabel(r"Prime power $q$")
ax.set_ylabel(r"Captured fraction of $q^{-2}$ gap")
ax.set_ylim(0, 1.18)
ax.set_title(r"(c) Exact $q \geq 13$ & Universal $\Theta(q^{-2})$", pad=8, fontweight="bold")
ax.grid(axis="y", linestyle="--", alpha=0.35, zorder=0)
ax.legend(loc="upper left", frameon=True, framealpha=0.92, edgecolor="#cbd5e1", fontsize=7.0)
ax.spines["top"].set_visible(False)
ax.spines["right"].set_visible(False)

plt.savefig("figures/fig_exact_q13.pdf")
plt.savefig("figures/fig_exact_q13.png", dpi=300)
print("Saved figures/fig_exact_q13.pdf and figures/fig_exact_q13.png")
