#!/usr/bin/env python3
"""Generate 3 publication-grade 300-DPI STIX figures for Discovery Cycle #23."""
from __future__ import annotations

import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "stix",
    "axes.titlesize": 10.4,
    "axes.labelsize": 9.6,
    "xtick.labelsize": 8.6,
    "ytick.labelsize": 8.6,
    "legend.fontsize": 7.6,
    "figure.dpi": 300,
    "savefig.dpi": 300,
    "axes.spines.top": False,
    "axes.spines.right": False,
})

OUT = Path(__file__).resolve().parent.parent / "figures"
OUT.mkdir(parents=True, exist_ok=True)


def make_fig1_four_residue_l1_defects():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.35), constrained_layout=True)

    # Panel (a): Normalized L1 defect below Cauchy-Schwarz: N^{3/2} - ||O||_1 across all 4 residue classes mod 4
    ns_odd = np.arange(3, 27, 2, dtype=float)
    ns_1m4 = np.arange(5, 27, 4, dtype=float)
    ns_3m4 = np.arange(3, 27, 4, dtype=float)
    ns_2m4 = np.arange(2, 27, 4, dtype=float)

    def_barba = ns_odd**1.5 - (np.sqrt(2 * ns_odd - 1) + (ns_odd - 1) * np.sqrt(ns_odd - 1))
    def_ew = ns_2m4**1.5 - ((ns_2m4 - 2) * np.sqrt(ns_2m4 - 2) + 2 * np.sqrt(2 * ns_2m4 - 2))
    def_had = ns_3m4**1.5 - (1.0 + (ns_3m4 - 1) * np.sqrt(ns_3m4 + 1))

    ax1.plot(ns_odd, def_barba, "o-", color="#1d4ed8", lw=2.0, ms=4.5, label=r"Odd Barba-Hermite floor (Thm. 3.1)")
    ax1.plot(ns_2m4, def_ew, "s-", color="#dc2626", lw=2.0, ms=4.8, label=r"$N \equiv 2(\mathrm{mod}\;4)$ Ehlich-Wojtas floor (Thm. 4.1)")
    ax1.plot(ns_3m4, def_had, "^--", color="#0f766e", lw=1.8, ms=5.0, label=r"$N \equiv 3(\mathrm{mod}\;4)$ Hadamard-core $O_N^*$ (Thm. 5.1)")
    ax1.axhline(0.0, color="#64748b", lw=1.1, ls=":", label=r"$N \equiv 0(\mathrm{mod}\;4)$ Hadamard ($0$ defect)")

    # Highlight exact saturators & Belevitch obstruction at N=22
    ax1.scatter([5, 13, 25], [5**1.5 - 11, 13**1.5 - (5 + 24 * math.sqrt(3)), 25**1.5 - (7 + 24 * math.sqrt(24))],
                s=75, color="#1d4ed8", marker="*", zorder=7, label=r"Exact Barba saturators ($N=5, 13, 25$)")
    ax1.scatter([6, 10, 14], [6**1.5 - (8 + 2 * math.sqrt(10)), 10**1.5 - 22 * math.sqrt(2), 14**1.5 - (24 * math.sqrt(3) + 2 * math.sqrt(26))],
                s=65, color="#dc2626", marker="D", zorder=7, label=r"Exact EW saturators ($N=6, 10, 14$)")
    d22 = 22**1.5 - (20 * math.sqrt(20) + 2 * math.sqrt(42))
    ax1.scatter([22], [d22], s=80, facecolors="none", edgecolors="#991b1b", lw=2.0, zorder=8, label=r"Belevitch obstruction ($N=22$, strict $>$)")
    ax1.annotate(r"$N=22$: $42 \neq x^2+y^2$", xy=(22, d22), xytext=(15.5, 0.48),
                 fontsize=7.9, color="#991b1b", fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color="#991b1b", lw=1.0))

    ax1.set_xlim(1.5, 26.8)
    ax1.set_ylim(-0.08, 1.52)
    ax1.set_xlabel(r"Orthogonal dimension $N$")
    ax1.set_ylabel(r"Cauchy-Schwarz defect $N^{3/2} - \|O\|_1$")
    ax1.set_title(r"(a) Four-residue $\ell^1$ defect hierarchy below $N^{3/2}$")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=6.9)

    # Panel (b): Exact Hermite-Zauner Correspondence: (1/N)||O_N^*||_1 vs Odd-d Wigner Mana Ceiling
    ds = np.array([3, 7, 11, 15, 19, 23, 27, 31, 35], dtype=float)
    hz = (1.0 + (ds - 1.0) * np.sqrt(ds + 1.0)) / ds
    cs = np.sqrt(ds)
    barba_avg = (np.sqrt(2 * ds - 1) + (ds - 1) * np.sqrt(ds - 1)) / ds

    ax2.plot(ds, cs, "o:", color="#64748b", lw=1.4, ms=4.0, label=r"Cauchy-Schwarz $\sqrt{N}$")
    ax2.plot(ds, barba_avg, "d--", color="#1d4ed8", lw=1.6, ms=4.4, label=r"Odd Barba ceiling (unreachable for $N \equiv 3(\mathrm{mod}\;4)$)")
    ax2.plot(ds, hz, "s-", color="#0f766e", lw=2.1, ms=5.0, label=r"Hadamard-core $\frac{1}{N}\|O_N^*\|_1 = \frac{1+(N-1)\sqrt{N+1}}{N}$")

    # Mark exact rational L4 dimensions s = m^2 -> N = 3, 15, 35
    ax2.scatter([3, 15, 35], [5 / 3, 57 / 15, (1 + 34 * 6) / 35], s=85, color="#dc2626", marker="*", zorder=7,
                label=r"Rational $O_N^*$ ($N+1=k^2$: $N=3, 15, 35$)")
    ax2.annotate(r"$N=3$: $5/3$", xy=(3, 5 / 3), xytext=(6.0, 1.55),
                 fontsize=8.0, color="#b91c1c", fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color="#b91c1c", lw=1.0))
    ax2.annotate(r"$N=15$: $57/15=3.8$ (2-qubit $O_{15}^*$)", xy=(15, 3.8), xytext=(16.5, 2.85),
                 fontsize=7.9, color="#b91c1c", fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color="#b91c1c", lw=1.0))

    ax2.set_xticks([3, 7, 11, 15, 19, 23, 27, 31, 35])
    ax2.set_ylim(1.40, 6.20)
    ax2.set_xlabel(r"Dimension $N = 4s - 1$")
    ax2.set_ylabel(r"Normalized $\ell^1$-norm $\|O\|_1 / N$")
    ax2.set_title(r"(b) Hadamard-core polar saturation of Hermite-Zauner")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.0)

    fig.savefig(OUT / "fig1_four_residue_l1_hierarchy.png", bbox_inches="tight")
    plt.close(fig)


def make_fig2_o6_bifurcation_and_l4_landscape():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.35), constrained_layout=True)

    # Panel (a): O(6) (||O||_4^4, ||O||_1) Phase Diagram showing STRICT L1 vs L4 BIFURCATION!
    rng = np.random.default_rng(2026)
    l4_r, l1_r = [], []
    for _ in range(1500):
        O, _ = np.linalg.qr(rng.normal(size=(6, 6)))
        l4_r.append(float(np.sum(O**4)))
        l1_r.append(float(np.sum(np.abs(O))))
    ax1.scatter(l4_r, l1_r, s=7, alpha=0.30, color="#475569", edgecolors="none", zorder=2, label=r"Haar $\mathrm{O}(6)$ matrices (1,500)")

    # Exact Holder lower curve ||O||_1 <= (6^3 / ||O||_4^4)^{1/2} -> ||O||_4^4 >= 216 / ||O||_1^2
    xs = np.linspace(1.0, 2.5, 300)
    ax1.plot(xs, np.sqrt(216.0 / xs), color="#64748b", lw=1.4, ls="--", label=r"Hölder envelope $\sqrt{216/\|O\|_4^4}$")
    ew6_l1 = 8.0 + 2.0 * math.sqrt(10.0)
    ew6_l4 = (401.0 - 40.0 * math.sqrt(10.0)) / 225.0
    c6_l1 = 6.0 * math.sqrt(5.0)
    c6_l4 = 6.0 / 5.0
    ax1.axhline(ew6_l1, color="#dc2626", lw=1.6, ls="-", label=r"Ehlich-Wojtas ceiling $8+2\sqrt{10} \approx 14.325$")
    ax1.axvline(c6_l4, color="#1d4ed8", lw=1.4, ls=":", label=r"Conference $\ell^4$ value $6/5 = 1.2$")

    ax1.scatter([ew6_l4], [ew6_l1], s=95, color="#dc2626", marker="*", zorder=8, label=r"EW polar $Q_6$: $(1.2200, 14.3246)$ ($\max \ell^1$)")
    ax1.scatter([c6_l4], [c6_l1], s=75, color="#1d4ed8", marker="D", zorder=8, label=r"Conference $C_6/\sqrt{5}$: $(1.2000, 13.4164)$ ($\min \ell^4$)")
    ax1.scatter([11.0 / 9.0], [5.0 * math.sqrt(2.0) * 2.0], s=60, color="#059669", marker="^", zorder=7,
                label=r"$(H_2/\sqrt{2}) \otimes G_3$: $(11/9, 10\sqrt{2})$")

    ax1.annotate(r"Strict bifurcation!", xy=(ew6_l4, ew6_l1), xytext=(1.55, 14.48),
                 fontsize=8.0, color="#b91c1c", fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color="#b91c1c", lw=1.0))

    ax1.set_xlim(1.10, 2.35)
    ax1.set_ylim(10.2, 14.95)
    ax1.set_xlabel(r"Fourth-power norm $\|O\|_4^4$")
    ax1.set_ylabel(r"Entrywise $\ell^1$-norm $\|O\|_1$")
    ax1.set_title(r"(a) Exact $\ell^1$-vs.-$\ell^4$ bifurcation on $\mathrm{O}(6)$")
    ax1.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=6.7)

    # Panel (b): Exact ||O||_4^4 landscape across all dimensions N = 2..16
    ns_had = [2, 4, 8, 12, 16]
    ax2.scatter(ns_had, [1.0] * len(ns_had), s=55, color="#059669", marker="s", zorder=6, label=r"$N \equiv 0(\mathrm{mod}\;4)$ Hadamard ($1$)")

    ns_conf = [6, 10, 14]
    ax2.plot(ns_conf, [n / (n - 1) for n in ns_conf], "D-", color="#1d4ed8", lw=1.8, ms=6.0, zorder=6,
             label=r"$N \equiv 2(\mathrm{mod}\;4)$ Conference $C_N/\sqrt{N-1}$ ($N/(N-1)$)")
    ew_l4s = [ew6_l4, 29.0 / 25.0, 1.09919959]
    ax2.plot(ns_conf, ew_l4s, "*--", color="#dc2626", lw=1.6, ms=8.0, zorder=6,
             label=r"$N \equiv 2(\mathrm{mod}\;4)$ EW $\ell^1$-max $Q_N$ (strictly higher $\ell^4$)")

    ns_3 = [3, 7, 11, 15]
    hc_l4s = [11 / 9, (76 - 12 * math.sqrt(2)) / 49, (493 - 40 * math.sqrt(3)) / 363, 57 / 50]
    ax2.plot(ns_3, hc_l4s, "^-", color="#0f766e", lw=1.9, ms=6.2, zorder=6,
             label=r"$N \equiv 3(\mathrm{mod}\;4)$ Hadamard-core $O_N^*$ (Thm. 5.1)")

    ax2.scatter([5, 13], [29 / 25, 1.05583394], s=80, color="#7c3aed", marker="P", zorder=7,
                label=r"$N \equiv 1(\mathrm{mod}\;4)$ Barba $G_5$ ($29/25$) & $Q_{13}$ ($1.0558$)")

    ax2.set_xticks(range(2, 17))
    ax2.set_xlim(1.5, 16.5)
    ax2.set_ylim(0.97, 1.26)
    ax2.set_xlabel(r"Orthogonal dimension $N$")
    ax2.set_ylabel(r"Fourth-power norm $\|O\|_4^4$")
    ax2.set_title(r"(b) Exact $\ell^4$ extremizer families across $N = 2,\dots,16$")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=6.7)

    fig.savefig(OUT / "fig2_o6_bifurcation_and_l4_landscape.png", bbox_inches="tight")
    plt.close(fig)


def make_fig3_hessian_rigidity_and_pinching_concavity():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.35), constrained_layout=True)

    # Panel (a): Pinching-Hermite block concavity over bipartition a in {1..N-1} for N=6, 10, 14
    for N, col, lbl in [
        (6, "#dc2626", r"$N=6$: peak $8+2\sqrt{10}$ at $a=3$"),
        (10, "#1d4ed8", r"$N=10$: peak $22\sqrt{2}$ at $a=5$"),
        (14, "#0f766e", r"$N=14$: peak $24\sqrt{3}+2\sqrt{26}$ at $a=7$"),
    ]:
        xs = np.linspace(1.0, N - 1.0, 200)
        frac = xs / N
        ub = (N - 2.0) * math.sqrt(N - 2.0) + np.sqrt(N + 2.0 * xs - 2.0) + np.sqrt(N + 2.0 * (N - xs) - 2.0)
        peak = (N - 2.0) * math.sqrt(N - 2.0) + 2.0 * math.sqrt(2.0 * N - 2.0)
        ax1.plot(frac, ub - peak, color=col, lw=2.1, label=lbl)
        a_ints = np.arange(1, N, dtype=float)
        ub_i = (N - 2.0) * math.sqrt(N - 2.0) + np.sqrt(N + 2.0 * a_ints - 2.0) + np.sqrt(N + 2.0 * (N - a_ints) - 2.0)
        ax1.scatter(a_ints / N, ub_i - peak, color=col, s=28, zorder=5)

    ax1.axhline(0.0, color="#64748b", lw=1.1, ls=":")
    ax1.axvline(0.5, color="#334155", lw=1.1, ls="--")
    ax1.annotate(r"Unique peak $a=b=N/2$" + "\n" + r"(squared gap $(a-b)^2$)", xy=(0.5, 0.0), xytext=(0.64, 0.015),
                 fontsize=7.9, color="#1e293b", fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color="#1e293b", lw=1.0))
    ax1.set_xlim(0.04, 0.96)
    ax1.set_ylim(-0.32, 0.068)
    ax1.set_xlabel(r"Bipartition fraction $a / N$ ($a + b = N$)")
    ax1.set_ylabel(r"Pinching-Hermite deficit $\mathrm{UB}(a) - \mathrm{UB}(N/2)$")
    ax1.set_title(r"(a) Strict bipartition concavity in Theorem 4.1")
    ax1.legend(loc="lower center", frameon=True, framealpha=0.92, fontsize=7.2)

    # Panel (b): Exact Positive-Definite Riemannian Hessian Spectra on so(N) for G_5, C_6/sqrt(5), O_7^*
    e5 = [0.8] * 6 + [2.24] * 4
    e6 = [0.16] * 5 + [1.6] * 10
    e7 = [0.49414701] * 6 + [0.60819386] * 8 + [1.78361202] * 7

    ax2.plot(range(1, 11), e5, "o-", color="#7c3aed", lw=2.0, ms=5.2, label=r"$G_5 \in \mathrm{O}(5)$: $\{4/5^{[6]},\, 56/25^{[4]}\} > 0$")
    ax2.plot(range(1, 16), e6, "s-", color="#1d4ed8", lw=2.0, ms=5.0, label=r"$C_6/\sqrt{5} \in \mathrm{O}(6)$: $\{4/25^{[5]},\, 8/5^{[10]}\} > 0$")
    ax2.plot(range(1, 22), e7, "^-", color="#0f766e", lw=2.0, ms=5.0, label=r"$O_7^* \in \mathrm{O}(7)$: $\{0.494^{[6]},\, 0.608^{[8]},\, 1.784^{[7]}\} > 0$")
    ax2.axhline(0.0, color="#dc2626", lw=1.3, ls="--", label=r"Stability threshold $\lambda = 0$")

    ax2.set_xlim(0.5, 21.8)
    ax2.set_ylim(-0.12, 2.52)
    ax2.set_xlabel(r"Ordered tangent mode index $j \in \{1,\dots,\binom{N}{2}\}$")
    ax2.set_ylabel(r"Riemannian Hessian eigenvalue $\lambda_j(\mathrm{Hess}\,f)$")
    ax2.set_title(r"(b) Strict local $\ell^4$ rigidity on $\mathfrak{so}(N)$ ($N=5,6,7$)")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=7.0)

    fig.savefig(OUT / "fig3_pinching_concavity_and_hessian_rigidity.png", bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1_four_residue_l1_defects()
    make_fig2_o6_bifurcation_and_l4_landscape()
    make_fig3_hessian_rigidity_and_pinching_concavity()
    print("FIGURES_OK")
