"""Numerical visualization script generating publication-grade vector PDF figures.

Note: This visualization script uses numpy/matplotlib solely to plot exact formulas
and finite-lattice numerical corroborations; all proof-core verifications live in
the strictly zero-float audited `src/exact_verify.py` and `lean/LatticeGaugeBlockCoercivity.lean`.
"""
from __future__ import annotations

import itertools
import json
import pathlib
from math import pi, sin, cos, exp

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "figures"
DATA_DIR = ROOT / "data"
FIG_DIR.mkdir(parents=True, exist_ok=True)
DATA_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.0,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "figure.dpi": 300,
    "axes.grid": True,
    "grid.alpha": 0.25,
    "grid.linestyle": "--",
})


def gamma_L(p: int, L: int, Np: int) -> complex:
    N = L * Np
    pm = p % N
    if pm == 0:
        return 1.0 + 0.0j
    w = np.exp(2j * pi * pm / N)
    return (1.0 - w ** L) / (L * (1.0 - w))


def fiber_min_eig_rescaled(d: int, L: int, Np: int, alpha: float, q: tuple[int, ...], mu: int = 0) -> float:
    rs = list(itertools.product(range(L), repeat=d))
    n = len(rs)
    diag = np.empty(n, dtype=float)
    v = np.empty(n, dtype=complex)
    N = L * Np
    for i, r in enumerate(rs):
        ps = [q[k] + Np * r[k] for k in range(d)]
        diag[i] = (L ** 2) * sum(4.0 * sin(pi * ps[k] / N) ** 2 for k in range(d))
        val = L * (gamma_L(ps[mu], L, Np) ** 2)
        for k in range(d):
            if k != mu:
                val *= gamma_L(ps[k], L, Np)
        v[i] = val
    H = np.diag(diag) + alpha * (L ** (-2)) * np.outer(v, v.conj())
    return float(np.linalg.eigvalsh(H)[0])


def min_eig_rescaled_1d_slices(d: int, L: int, Np: int, alpha: float) -> float:
    """Compute exact minimum over coarse momenta (checking all unique sorted representatives for small Np)."""
    # For small Np, scan full 2D or representative 4D grid including 0, 1, Np//2, (Np-1)//2
    if d == 2 and Np <= 6:
        qs = list(itertools.product(range(Np), repeat=2))
    else:
        grid = sorted(set([0, 1, Np // 2, (Np - 1) // 2, Np - 1]))
        qs = list(itertools.product(grid, repeat=d))
    return min(fiber_min_eig_rescaled(d, L, Np, alpha, q, mu=0) for q in qs)


def make_fig1() -> dict:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.1))

    # Panel (a): Unrescaled d=4 critical form H_{L,L} = K0 + L^2 Q_L^* Q_L vs L
    Ls = np.array([2, 3, 4, 5, 6, 8, 10, 12, 16, 20, 24, 32], dtype=float)
    lam_sw = np.array([8.0 / L for L in Ls if int(L) % 2 == 0])
    Ls_even = np.array([L for L in Ls if int(L) % 2 == 0])
    lam_v1 = 4.0 * np.sin(pi / Ls) ** 2
    lam_v2 = 4.0 * np.sin(pi / (2.0 * Ls)) ** 2
    lam_lb = np.minimum(24.0 / (pi ** 2), 4.0 * Ls ** 2 / (8.0 + Ls ** 2)) / (Ls ** 2)

    # Exact odd-N'=3 Brillouin fiber minimum for d=2 (same 1D transverse scaling)
    Ls_odd3 = [2, 3, 4, 5, 6, 8, 10, 12]
    lam_odd3 = []
    for L in Ls_odd3:
        # Exact minimum over q in {0,1,2}^2 of L^2 K0 + L^2 * L^0 Q^T Q -> divided by L^2
        # For d=4 critical, alpha = L^2
        ev = min_eig_rescaled_1d_slices(2, L, 3, float(L ** 2)) / (L ** 2)
        lam_odd3.append(ev)

    ax1.loglog(Ls_even, lam_sw, "s--", color="#7f7f7f", lw=1.3, ms=4.5, label=r"Square-wave $8/L$ (even $L$)")
    ax1.loglog(Ls, lam_v1, "o-", color="#1f77b4", lw=1.8, ms=4.8, label=r"v1 Fourier $4\sin^2(\pi/L)$ ($\ker Q_L$ min, $N'=1$)")
    ax1.loglog(Ls_odd3, lam_odd3, "^:", color="#9467bd", lw=1.5, ms=5.0, label=r"Exact $\lambda_{\min}(H_{L,L})$ ($N'=3$ odd)")
    ax1.loglog(Ls, lam_v2, "D-", color="#d62728", lw=1.8, ms=4.5, label=r"v2 Staggered $4\sin^2(\pi/2L)$ ($\ker Q_L$ min, even $N'$)")
    ax1.loglog(Ls, lam_lb, "v-", color="#2ca02c", lw=1.7, ms=4.5, label=r"Cor. 6.3 lower bound $\frac{1}{L^2}\min\!\left(\frac{24}{\pi^2},\frac{4L^2}{8+L^2}\right)$")
    ax1.fill_between(Ls, lam_lb, lam_v1, color="#2ca02c", alpha=0.08)
    ax1.set_xlabel(r"Block side $L$")
    ax1.set_ylabel(r"Rayleigh quotient / spectral gap $\lambda_{\min}(H_{L,L})$")
    ax1.set_title(r"(a) Unrescaled $d=4$ Critical Form: Exact $\Theta(L^{-2})$ Envelope")
    ax1.legend(loc="lower left", frameon=True, framealpha=0.92)

    # Panel (b): Rescaled operator H_tilde_{L,alpha} = L^2 K0 + alpha L^{d-2} Q_L^* Q_L vs alpha
    alphas = np.logspace(-1, 2.2, 40)
    cstar = np.minimum(24.0 / (pi ** 2), 4.0 * alphas / (8.0 + alphas))
    ub_even = np.minimum(alphas, pi ** 2)
    ub_one = np.minimum(alphas, 4.0 * pi ** 2)

    a_pts = [0.2, 0.5, 1.0, 2.0, 4.0, 8.0, 16.0, 32.0, 64.0, 128.0]
    ev_d2_L3_N2 = [min_eig_rescaled_1d_slices(2, 3, 2, a) for a in a_pts]
    ev_d2_L4_N3 = [min_eig_rescaled_1d_slices(2, 4, 3, a) for a in a_pts]
    ev_d4_L2_N2 = [min_eig_rescaled_1d_slices(4, 2, 2, a) for a in a_pts]

    ax2.loglog(alphas, ub_one, "--", color="#1f77b4", lw=1.3, label=r"Ceiling $\min(\alpha, 4\pi^2)$ ($N'=1$)")
    ax2.loglog(alphas, ub_even, "--", color="#d62728", lw=1.3, label=r"Ceiling $\min(\alpha, \pi^2)$ (even $N'$)")
    ax2.loglog(a_pts, ev_d2_L4_N3, "^-", color="#9467bd", lw=1.5, ms=4.8, label=r"Exact $\lambda_{\min}$ ($d=2, L=4, N'=3$)")
    ax2.loglog(a_pts, ev_d2_L3_N2, "o-", color="#ff7f0e", lw=1.5, ms=4.5, label=r"Exact $\lambda_{\min}$ ($d=2, L=3, N'=2$)")
    ax2.loglog(a_pts, ev_d4_L2_N2, "s:", color="#8c564b", lw=1.5, ms=4.5, label=r"Exact $\lambda_{\min}$ ($d=4, L=2, N'=2$)")
    ax2.loglog(alphas, cstar, "-", color="#2ca02c", lw=2.2, label=r"Uniform LB $c_*(\alpha)=\min\!\left(\frac{24}{\pi^2},\frac{4\alpha}{8+\alpha}\right)$")
    ax2.fill_between(alphas, cstar, ub_even, color="#2ca02c", alpha=0.08)
    ax2.set_xlabel(r"Block penalty strength $\alpha$")
    ax2.set_ylabel(r"Rescaled spectral gap $\lambda_{\min}(\widetilde{H}_{L,\alpha})$")
    ax2.set_title(r"(b) Rescaled Form $\widetilde{H}_{L,\alpha}$: $(d, L, N')$-Uniform Coercivity")
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_spectral_dichotomy_and_scaling.pdf", bbox_inches="tight")
    plt.close(fig)
    return {
        "odd3_L_values": Ls_odd3,
        "odd3_min_eigs": [round(x, 6) for x in lam_odd3],
        "rescaled_d4_L2_N2_alpha1": round(ev_d4_L2_N2[2], 6),
    }


def make_fig2() -> dict:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.1))

    # Panel (a): Spatial profiles of v1 block-periodic Fourier mode vs v2 staggered cosine mode for L=8 across 2 blocks
    L_vis = 8
    xs = np.arange(2 * L_vis)
    phi_v1_re = np.cos(2.0 * pi * xs / L_vis)
    phi_v1_im = np.sin(2.0 * pi * xs / L_vis)
    phi_v2 = np.cos(pi * (2.0 * xs + 1.0) / (2.0 * L_vis))

    ax1.axvspan(-0.5, L_vis - 0.5, color="#1f77b4", alpha=0.06, label=r"Block $B_0$ ($y_j=0$)")
    ax1.axvspan(L_vis - 0.5, 2 * L_vis - 0.5, color="#ff7f0e", alpha=0.06, label=r"Block $B_1$ ($y_j=1$)")
    ax1.axhline(0.0, color="black", lw=0.7)
    ax1.plot(xs, phi_v1_re, "o--", color="#1f77b4", lw=1.4, ms=4.2, label=r"v1 $\mathrm{Re}(\zeta_L^{x_j}) = \cos(2\pi x_j/L)$")
    ax1.plot(xs, phi_v1_im, "^:", color="#17becf", lw=1.2, ms=3.8, label=r"v1 $\mathrm{Im}(\zeta_L^{x_j}) = \sin(2\pi x_j/L)$")
    ax1.plot(xs, phi_v2, "D-", color="#d62728", lw=2.0, ms=4.8, label=r"v2 Staggered $\cos\!\left(\frac{\pi(2x_j+1)}{2L}\right)$ ($4\times$ softer)")
    ax1.set_xlabel(r"Transverse fine coordinate $x_j$ ($L=8$, $N'=2$)")
    ax1.set_ylabel(r"Mode amplitude")
    ax1.set_title(r"(a) Exact $\ker Q_L \cap \ker \delta$ Profiles Across Adjacent Blocks")
    ax1.set_xlim(-0.5, 2 * L_vis - 0.5)
    ax1.set_ylim(-1.18, 1.18)
    ax1.legend(loc="lower left", ncol=2, frameon=True, framealpha=0.92, fontsize=7.3)

    # Panel (b): Uniform Combes-Thomas exponential decay of block-to-block operator norm
    # || 1_{B_0} H_tilde_{L,1}^{-1} 1_{B_y} ||_op vs coarse block separation y at N'=12 across L in {2, 3, 4, 6}
    Np = 12
    alpha = 1.0
    colors = {2: "#1f77b4", 3: "#ff7f0e", 4: "#9467bd", 6: "#d62728"}
    markers = {2: "o-", 3: "s-", 4: "^-", 6: "D-"}
    decay_summary = {}
    ys = np.arange(0, Np // 2 + 1)
    for L in (2, 3, 4, 6):
        N = L * Np
        Lap1 = np.zeros((N, N))
        for i in range(N):
            Lap1[i, i] = 2.0
            Lap1[i, (i + 1) % N] = -1.0
            Lap1[i, (i - 1) % N] = -1.0
        Q1 = np.zeros((Np, N))
        for y in range(Np):
            for r in range(L):
                Q1[y, L * y + r] = 1.0 / L
        H1 = (L ** 2) * Lap1 + alpha * L * (Q1.T @ Q1)
        G = np.linalg.inv(H1)
        block_norms = []
        for y in ys:
            sub = G[0:L, y * L : (y + 1) * L]
            block_norms.append(float(np.linalg.svd(sub, compute_uv=False)[0]))
        ax2.semilogy(ys, block_norms, markers[L], color=colors[L], lw=1.6, ms=4.5,
                     label=f"Exact block norm ($L={L}, N'={Np}$)")
        decay_summary[f"L={L}"] = {
            "y0": round(block_norms[0], 5),
            "y2": round(block_norms[2], 6),
            "y4": round(block_norms[4], 6),
            "y6": round(block_norms[6], 6),
        }

    # Plot proved Combes-Thomas exponential envelope (Cor. 5.2: gamma=1/25, prefactor 2/c_*(1)=9/2,
    # accounting for 1-block width: dist(B_0, B_y) >= max(0, y - 1))
    r_grid = np.linspace(0.0, Np / 2.0, 100)
    ct_env = 4.5 * np.exp(-0.04 * np.maximum(0.0, r_grid - 1.0))
    yukawa_ref = 0.55 * np.exp(-r_grid)
    ax2.semilogy(r_grid, ct_env, "--", color="#2ca02c", lw=1.8,
                 label=r"Proved CT bound $\frac{9}{2}e^{-(y-1)_+/25}$ ($\gamma=\frac{1}{25}$)")
    ax2.semilogy(r_grid, yukawa_ref, ":", color="black", lw=1.3,
                 label=r"Continuum Yukawa slope $\propto e^{-y}$")
    ax2.set_xlabel(r"Coarse-block separation $y = d_{\mathbb{Z}/N'\mathbb{Z}}(y_0, 0)$")
    ax2.set_ylabel(r"Block propagator norm $\|\mathbf{1}_{B_0}\widetilde{H}_{L,1}^{-1}\mathbf{1}_{B_y}\|_{\mathrm{op}}$")
    ax2.set_title(r"(b) $(L, N')$-Uniform Block Localization ($\alpha=1$)")
    ax2.set_ylim(5e-4, 1e1)
    ax2.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=7.4)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig2_brillouin_profile_and_combes_thomas.pdf", bbox_inches="tight")
    plt.close(fig)
    return decay_summary


if __name__ == "__main__":
    s1 = make_fig1()
    s2 = make_fig2()
    (DATA_DIR / "figure_corroboration.json").write_text(
        json.dumps({"fig1": s1, "fig2": s2}, indent=2), encoding="utf-8"
    )
    print("FIGURES GENERATED OK:", s1, s2)
