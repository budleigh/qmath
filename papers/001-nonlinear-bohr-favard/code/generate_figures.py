#!/usr/bin/env python3
"""
Generate publication-grade vector PDF figures for the arXiv manuscript:
  - paper/figures/fig1_dual_kernel.pdf : Dual kernel r(t), a(t), b(t) and extremal wave phi_c^*(t)
  - paper/figures/fig2_bdm_sharpness.pdf : Sharp Nonlinear BDM sin(pi*c/2) vs BDM 1983 (pi/2)*c
      and finite-dimensional Toeplitz sharpness convergence
  - paper/figures/fig3_sp01_sp02_bounds.pdf : Two-panel comparison of SP-01 (historical timeline
      & sharp curve sin(pi*c/2) < 1/sqrt(2)) and SP-02 (off-diagonal angle bounds & thresholds)
"""

import json
import math
import os
import numpy as np
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

# Publication styling (LaTeX-compatible typography)
plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["Computer Modern Roman", "DejaVu Serif", "Times New Roman"],
    "mathtext.fontset": "cm",
    "font.size": 10,
    "axes.labelsize": 10.5,
    "axes.titlesize": 11,
    "legend.fontsize": 8.8,
    "xtick.labelsize": 9.2,
    "ytick.labelsize": 9.2,
    "axes.linewidth": 0.8,
    "lines.linewidth": 1.6,
    "figure.dpi": 300,
    "savefig.bbox": "tight",
    "savefig.pad_inches": 0.04,
})

BASE_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FIG_DIR = os.path.join(BASE_DIR, "paper", "figures")
CODE_DIR = os.path.join(BASE_DIR, "code")
os.makedirs(FIG_DIR, exist_ok=True)


def make_figure1():
    """
    Figure 1 (2 panels):
      (a) Extremal sine-triangle wave phi_c^*(t) and dual witness components a(t), b(t), r(t) for c = 0.6.
      (b) Pointwise positivity of h_y(u) on [0, pi] for several y > 0, demonstrating single-critical-point unimodality.
    """
    mp.mp.dps = 20
    c = 0.6
    alpha = c * math.tan(math.pi * c / 2)
    cos_pc2 = math.cos(math.pi * c / 2)

    def F_complex(z):
        # z = 1 + i*y, y > 0
        y = z.imag
        q = 1.0 / math.tanh(math.pi * y / 2.0)
        D = complex(-(y * q + alpha), q)
        N = complex(1.0 - c * c - y * y, 2.0 * y)
        return (math.pi / 2.0) * N / D

    def eval_hy(y, u):
        Fy = F_complex(complex(1.0, y))
        w = complex(-y, 1.0)
        A = math.pi * c / 2.0
        denom = w * w + c * c

        def antideriv(tau):
            ang = A - c * tau
            return np.exp(w * tau) * (w * math.cos(ang) - c * math.sin(ang)) / denom

        J = antideriv(math.pi) - antideriv(u)
        return (Fy * J).imag

    # Precompute Gauss-Legendre quadrature nodes on y in (0, inf) via y = tan(theta), theta in (0, pi/2)
    n_quad = 160
    xi, wi = np.polynomial.legendre.leggauss(n_quad)
    thetas = 0.25 * math.pi * (xi + 1.0)
    ys = np.tan(thetas)
    dydth = 1.0 / (np.cos(thetas) ** 2)
    w_y = 0.25 * math.pi * wi * dydth

    # Compute r(t), a(t), b(t) on t in [0, 3*pi]
    ts = []
    rs = []
    a_vals = []
    b_vals = []
    phi_star = []

    for k in range(3):
        us = np.linspace(1e-3 if k == 0 else 0.0, math.pi, 120)
        if k == 0:
            # Include exact u = 0 limit
            us = np.concatenate([[0.0], us])
        for u in us:
            t = k * math.pi + u
            ang = math.pi * c / 2.0 - c * u
            if k == 0 and u == 0.0:
                Ik = 0.5 * cos_pc2
            elif u == math.pi or (k >= 1 and u == 0.0):
                Ik = 0.0
            else:
                # Integrate (1/pi) * int_0^inf e^{-k*pi*y} h_y(u) dy
                # Vectorized evaluation over ys
                hy_vec = np.array([eval_hy(float(yv), float(u)) for yv in ys])
                exp_vec = np.exp(-k * math.pi * ys)
                Ik = float(np.sum(w_y * exp_vec * hy_vec) / math.pi)
            r_val = c * Ik / (math.cos(ang) ** 2)
            sgn = (-1) ** k
            a_val = sgn * r_val * math.sin(ang)
            b_val = -sgn * r_val * math.cos(ang)
            ps_val = sgn * math.sin(ang)
            ts.append(t)
            rs.append(r_val)
            a_vals.append(a_val)
            b_vals.append(b_val)
            phi_star.append(ps_val)

    ts = np.array(ts)
    rs = np.array(rs)
    a_vals = np.array(a_vals)
    b_vals = np.array(b_vals)
    phi_star = np.array(phi_star)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.7))

    # Panel (a): Dual kernel & extremal function
    ax1.axhline(0, color="0.6", lw=0.7, ls="-")
    for k in [1, 2, 3]:
        ax1.axvline(k * math.pi, color="0.82", lw=0.7, ls=":")
    ax1.plot(ts / math.pi, phi_star, color="#1f77b4", lw=1.7, label=r"Extremal $\phi_c^\star(t)$")
    ax1.plot(ts / math.pi, rs, color="#d62728", lw=1.8, label=r"Envelope $r(t) \geq 0$")
    ax1.plot(ts / math.pi, a_vals, color="#2ca02c", lw=1.3, ls="--", label=r"Dual $a(t)$")
    ax1.plot(ts / math.pi, b_vals, color="#9467bd", lw=1.3, ls="-.", label=r"Dual $b(t)$")
    ax1.fill_between(ts / math.pi, 0, rs, color="#d62728", alpha=0.08)
    ax1.set_xlim(0, 3.0)
    ax1.set_ylim(-1.05, 1.32)
    ax1.set_xticks([0, 0.5, 1, 1.5, 2, 2.5, 3])
    ax1.set_xticklabels([r"$0$", r"$\frac{\pi}{2}$", r"$\pi$", r"$\frac{3\pi}{2}$", r"$2\pi$", r"$\frac{5\pi}{2}$", r"$3\pi$"])
    ax1.set_xlabel(r"$t$")
    ax1.set_ylabel(r"Amplitude")
    ax1.set_title(r"(a) Dual witness $(a, b, r)$ and extremal $\phi_c^\star$ ($c = 0.6$)")
    ax1.legend(loc="upper center", frameon=True, framealpha=0.95, ncol=2, columnspacing=1.0, fontsize=8.4)

    # Panel (b): Pointwise positivity and unimodality of h_y(u)
    u_grid = np.linspace(0, math.pi, 200)
    y_samples = [0.25, 0.6, 1.2, 2.5, 5.0]
    colors = ["#1b9e77", "#d95f02", "#7570b3", "#e7298a", "#66a61e"]
    for yv, col in zip(y_samples, colors):
        vals = [eval_hy(yv, float(u)) for u in u_grid]
        # Normalize each curve by its peak? No, plot true h_y(u) so exact scale is honest!
        ax2.plot(u_grid / math.pi, vals, color=col, lw=1.6, label=rf"$y = {yv:g}$")
    ax2.axhline(0, color="0.5", lw=0.7)
    ax2.set_xlim(0, 1.0)
    ax2.set_ylim(-0.02, None)
    ax2.set_xticks([0, 0.25, 0.5, 0.75, 1.0])
    ax2.set_xticklabels([r"$0$", r"$\frac{\pi}{4}$", r"$\frac{\pi}{2}$", r"$\frac{3\pi}{4}$", r"$\pi$"])
    ax2.set_xlabel(r"$u$")
    ax2.set_ylabel(r"$h_y(u)$")
    ax2.set_title(r"(b) Unimodal positivity of $h_y(u) > 0$ on $(0, \pi)$ ($c = 0.6$)")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92)

    fig.tight_layout()
    out = os.path.join(FIG_DIR, "fig1_dual_kernel.pdf")
    fig.savefig(out)
    plt.close(fig)
    print(f"Wrote {out}")


def make_figure2():
    """
    Figure 2 (2 panels):
      (a) Theorem 2 sharp bound sin(pi*c/2) vs Bhatia-Davis-McIntosh (1983) linear bound (pi/2)*c
          and finite-dimensional Toeplitz realizations (N = 15, 250).
      (b) Convergence gap sin(pi*c/2) - ||E_A(2Z) E_H(2Z+1)|| vs matrix dimension 2N+1 on log-log axes.
    """
    with open(os.path.join(CODE_DIR, "results_sharpness.json")) as f:
        data = json.load(f)
    toep = data["toeplitz"]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.7))

    cs = np.linspace(0, 1.0, 400)
    bdm_lin = np.minimum(1.0, (math.pi / 2.0) * cs)
    thm2 = np.sin(0.5 * math.pi * cs)

    ax1.plot(cs, (math.pi / 2.0) * cs, color="#7f7f7f", ls="--", lw=1.4, label=r"BDM (1983): $\frac{\pi}{2} c$ (vacuous at $c = \frac{2}{\pi}$)")
    ax1.plot(cs, thm2, color="#d62728", lw=2.0, label=r"Theorem 1.2 (sharp): $\sin(\frac{\pi}{2} c)$")
    ax1.axhline(1.0, color="0.35", ls=":", lw=0.9)
    ax1.axvline(2.0 / math.pi, color="#7f7f7f", ls=":", lw=0.9)

    # Overlay finite-dimensional Toeplitz points
    for N_val, marker, col, lbl in [
        (15, "s", "#1f77b4", r"Finite Toeplitz ($N=15$, $n=31$)"),
        (250, "o", "#2ca02c", r"Finite Toeplitz ($N=250$, $n=501$)"),
    ]:
        pts = [r for r in toep if r["N"] == N_val]
        ax1.scatter(
            [r["c"] for r in pts],
            [r["bdm_norm"] for r in pts],
            marker=marker,
            s=36,
            color=col,
            zorder=5,
            label=lbl,
        )

    ax1.set_xlim(0, 1.0)
    ax1.set_ylim(0, 1.12)
    ax1.set_xlabel(r"Normalized perturbation $c = \|V\| / \delta$")
    ax1.set_ylabel(r"$\|E_A(E_1)\, E_H(E_2)\|$")
    ax1.set_title(r"(a) Sharp Nonlinear BDM Theorem vs. BDM (1983)")
    ax1.annotate(r"$c = \frac{2}{\pi} \approx 0.637$", xy=(2.0 / math.pi, 1.0), xytext=(0.45, 1.04),
                 fontsize=8.5, color="0.35")
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=8.2)

    # Panel (b): log-log convergence error to exact sin(pi*c/2)
    for c_val, col, mk in [(0.2, "#1f77b4", "o"), (0.49, "#ff7f0e", "s"), (0.7, "#2ca02c", "^"), (0.9, "#d62728", "D")]:
        pts = sorted([r for r in toep if abs(r["c"] - c_val) < 1e-9], key=lambda r: r["dim"])
        dims = [r["dim"] for r in pts]
        gaps = [max(1e-12, r["target_sin"] - r["bdm_norm"]) for r in pts]
        ax2.loglog(dims, gaps, marker=mk, color=col, lw=1.5, ms=5, label=rf"$c = {c_val:g}$")

    # Reference O(1/n) slope line
    n_ref = np.array([30.0, 500.0])
    ax2.loglog(n_ref, 0.9 / n_ref, color="0.45", ls="--", lw=1.1, label=r"$O(n^{-1})$ reference")
    ax2.set_xticks([30, 50, 100, 200, 500])
    ax2.get_xaxis().set_major_formatter(plt.ScalarFormatter())
    ax2.xaxis.set_minor_formatter(plt.NullFormatter())
    ax2.set_xlabel(r"Matrix dimension $n = 2N + 1$")
    ax2.set_ylabel(r"$\sin(\frac{\pi}{2}c) - \|E_A(E_1)E_H(E_2)\|$")
    ax2.set_title(r"(b) Finite-dimensional approach to sharpness")
    ax2.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=8.4)
    ax2.grid(True, which="both", ls=":", alpha=0.45)

    fig.tight_layout()
    out = os.path.join(FIG_DIR, "fig2_bdm_sharpness.pdf")
    fig.savefig(out)
    plt.close(fig)
    print(f"Wrote {out}")


def make_figure3():
    """
    Figure 3 (2 panels):
      (a) SP-01 (Generic perturbations): historical upper bounds on ||P - Q|| vs exact sharp Theorem 4 bound
          sin(pi*c/2) < 1/sqrt(2), plus Davis-Kahan 2x2 non-interlacing bound sin(0.5*arcsin(2c)) and Toeplitz N=250.
      (b) SP-02 (Off-diagonal perturbations): maximal angle arcsin||P - Q|| / (pi/2) comparing
          Seelmann (2016) threshold 0.6941, our Corollary 5 threshold (3-sqrt(2))/2 = 0.7929, and conjectured sqrt(3)/2 = 0.8660.
    """
    with open(os.path.join(CODE_DIR, "results_sharpness.json")) as f:
        data = json.load(f)
    toep = data["toeplitz"]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.8))

    # --- Panel (a): SP-01 ---
    cs = np.linspace(0, 0.4995, 500)
    # 1. KMM (2003) 1-step BDM: min(1, pi/2 * c / (1 - c)), hits 1 at 2/(2+pi) = 0.3890
    bdm_sp01 = np.minimum(1.0, (math.pi / 2.0) * cs / (1.0 - cs))
    # 2. Makarov-Seelmann (2015): sin(min(pi/2, pi/4 * ln(1/(1-2c)))), hits 1 at (1-e^-2)/2 = 0.4323
    ms_arg = np.minimum(math.pi / 2.0, (math.pi / 4.0) * np.log(1.0 / (1.0 - 2.0 * cs)))
    ms_sp01 = np.sin(ms_arg)
    # 3. Theorem 1.2 one-step: sin(pi/2 * c / (1 - c)), hits 1 at 0.5
    thm2_sp01 = np.sin(np.minimum(math.pi / 2.0, (math.pi / 2.0) * cs / (1.0 - cs)))
    # 4. Theorem 1.4 (EXACT SHARP): sin(pi/2 * c) < 1/sqrt(2)
    thm4_sp01 = np.sin(0.5 * math.pi * cs)
    # 5. Davis-Kahan (1970) non-interlacing bound: sin(0.5 * arcsin(2c))
    dk_nonint = np.sin(0.5 * np.arcsin(np.minimum(1.0, 2.0 * cs)))

    ax1.plot(cs, bdm_sp01, color="#7f7f7f", ls=":", lw=1.3, label=r"KMM (2003): $c < 0.3890$")
    ax1.plot(cs, ms_sp01, color="#ff7f0e", ls="--", lw=1.5, label="Makarov\u2013Seelmann (2015): $c < 0.4323$")
    ax1.plot(cs, thm2_sp01, color="#9467bd", ls="-.", lw=1.4, label=r"Theorem 1.2 (1-step): $\sin(\frac{\pi}{2}\frac{c}{1-c})$")
    ax1.plot(cs, thm4_sp01, color="#d62728", lw=2.1, label=r"Theorem 1.4 (sharp): $\sin(\frac{\pi}{2}c) < \frac{1}{\sqrt{2}}$")
    ax1.plot(cs, dk_nonint, color="#1f77b4", ls="--", lw=1.2, alpha=0.85, label="Davis\u2013Kahan (non-interlacing): $\\sin(\\frac{1}{2}\\arcsin 2c)$")

    # Mark Seelmann (2018) threshold 0.45484
    ax1.axvline(0.4548399, color="#8c564b", ls=":", lw=1.1)
    ax1.text(0.450, 0.08, "Seelmann (2018)\n$0.4548$", rotation=90, va="bottom", ha="right",
             fontsize=7.8, color="#8c564b")
    ax1.axhline(1.0 / math.sqrt(2.0), color="#d62728", ls=":", lw=0.9, alpha=0.7)
    ax1.text(0.355, 1.0 / math.sqrt(2.0) + 0.02, r"$1/\sqrt{2} \approx 0.7071$", fontsize=8.0, color="#d62728")

    # Toeplitz N=250 points for c < 0.5
    pts = [r for r in toep if r["N"] == 250 and r["sp01_norm"] is not None]
    ax1.scatter([r["c"] for r in pts], [r["sp01_norm"] for r in pts], color="#d62728", s=34, zorder=6,
                label=r"Toeplitz ($N=250$) realizations")

    ax1.set_xlim(0, 0.51)
    ax1.set_ylim(0, 1.04)
    ax1.set_xlabel(r"Normalized perturbation $\|V\| / d$")
    ax1.set_ylabel(r"$\|P - Q\|$")
    ax1.set_title("(a) Generic perturbation bounds (SP-01)")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.94, fontsize=7.4)

    # --- Panel (b): SP-02 (Off-diagonal perturbations) ---
    c_off_max = (3.0 - math.sqrt(2.0)) / 2.0
    c_conj = math.sqrt(3.0) / 2.0

    # Our Corollary 5 angle bound (normalized by pi/2)
    c_part1 = np.linspace(0, 0.5, 200)
    ang_part1 = c_part1  # (pi/2)*c / (pi/2) = c
    c_part2 = np.linspace(0.5, c_off_max, 200)
    ang_part2 = 0.5 + (c_part2 - 0.5) / (2.0 - math.sqrt(2.0))

    # Lower bound from A = i d/dtheta, V = c sign(sin theta) (which IS off-diagonal!)
    c_full = np.linspace(0, c_conj, 300)
    ang_toep = c_full  # arcsin(sin(pi*c/2)) / (pi/2) = c

    # Theorem 2 continuous chaining for off-diagonal (hits 1 at 0.6760)
    c_ch = np.linspace(0, 0.676, 300)
    integrand = 1.0 / (2.0 - np.sqrt(1.0 + 4.0 * c_ch * c_ch))
    dx = c_ch[1] - c_ch[0]
    ang_ch = np.cumsum(integrand) * dx
    ang_ch = np.concatenate([[0.0], ang_ch[:-1]])

    ax2.plot(c_ch, ang_ch, color="#9467bd", ls="-.", lw=1.4, label=r"Continuous BDM chaining ($c < 0.6760$)")
    ax2.plot(np.concatenate([c_part1, c_part2]), np.concatenate([ang_part1, ang_part2]),
             color="#d62728", lw=2.1, label=r"Corollary 1.5 (2-step Thm. 1.4): $c < \frac{3-\sqrt{2}}{2} \approx 0.7929$")
    ax2.plot(c_full, ang_toep, color="#1f77b4", ls="--", lw=1.4, label=r"Off-diagonal square-wave attainment: $\frac{2}{\pi}\Theta = c$")

    # Threshold markers
    ax2.axhline(1.0, color="0.3", ls=":", lw=0.9)
    ax2.axvline(0.6940725, color="#8c564b", ls=":", lw=1.2)
    ax2.text(0.685, 0.06, "Seelmann (2016)\n$0.6941$", rotation=90, va="bottom", ha="right",
             fontsize=7.6, color="#8c564b")
    ax2.axvline(c_off_max, color="#d62728", ls=":", lw=1.2)
    ax2.text(c_off_max - 0.009, 0.06, "Corollary 1.5\n$0.7929$", rotation=90, va="bottom", ha="right",
             fontsize=7.6, color="#d62728")
    ax2.axvline(c_conj, color="#2ca02c", ls="--", lw=1.1)
    ax2.text(c_conj + 0.009, 0.06, "Threshold\n$\\sqrt{3}/2 \\approx 0.8660$", rotation=90, va="bottom", ha="left",
             fontsize=7.6, color="#2ca02c")

    ax2.set_xlim(0, 0.96)
    ax2.set_ylim(0, 1.06)
    ax2.set_xlabel(r"Off-diagonal perturbation $\|V\| / d$")
    ax2.set_ylabel(r"Normalized angle $\frac{2}{\pi}\arcsin\|P - Q\|$")
    ax2.set_title("(b) Quantitative off-diagonal angle bound (SP-02)")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.94, fontsize=7.5)

    fig.tight_layout()
    out = os.path.join(FIG_DIR, "fig3_sp01_sp02_bounds.pdf")
    fig.savefig(out)
    plt.close(fig)
    print(f"Wrote {out}")


def main():
    make_figure1()
    make_figure2()
    make_figure3()


if __name__ == "__main__":
    main()
