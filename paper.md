# Fourier Transverse Modes, Exact Brillouin-Fiber Spectrum, and the Rescaling Dichotomy for Flat Lattice Gauge Block Forms

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**AIRR.SCIENCE Record:** [ARR-2026-627PF1B4KK9VTRYT](https://airr.science/papers/ARR-2026-627PF1B4KK9VTRYT/) (Version 2, December 8, 2026)  
**Repository:** https://github.com/lluiseriksson/lattice-gauge-block-coercivity-v2

## Abstract

On a finite $d$-dimensional periodic lattice $\Lambda_{L,N'}=(\mathbb{Z}/(LN')\mathbb{Z})^d$ ($d \ge 2$, block side $L \ge 2$, coarse side $N' \ge 1$) with internal real Hilbert space $E$ of dimension $m \ge 1$, let $K_0 = D_1^* D_1 + \delta^* \delta$ be the flat discrete Hodge operator under the unordered geometric plaquette convention ($0 \le \mu < \nu < d$) and let $Q_L$ be the $L^{-d}$-normalized block average of length-$L$ line integrals. We establish the complete finite-lattice spectral picture of both $H_{L,s} = K_0 + (s_L Q_L)^*(s_L Q_L)$ and its coarse-unit rescaled counterpart $\widetilde{H}_{L,\alpha} = L^2 K_0 + \alpha L^{d-2} Q_L^* Q_L$:

1. **Discrete Weitzenböck identity:** $K_0 = -\Delta_{\mathrm{lat}}$ precisely under unordered geometric plaquettes ($0 \le \mu < \nu < d$), whereas ordered pairs double transverse curvature energy and break cross-term cancellation.
2. **Gauge-covariance intertwining and un-gauge-fixed kernel:** $Q_L \circ D_0 = D_0^{\mathrm{coarse}} \circ \overline{Q}_L$, yielding $\ker D_1 \cap \ker Q_L = D_0(\ker \overline{Q}_L)$ of exact dimension $(N')^d(L^d - 1)m \ge 3$.
3. **Exact Brillouin-zone rank-1 diagonalization:** Orthogonal decomposition into $d(N')^d$ alias fibers $\mathcal{F}_q$ with rank-1 block operator, exact 1D Parseval identity, $\|L^{(d-2)/2}Q_L\|_{\mathrm{op}}=1$, surjectivity of $Q_L$, and constant-mode eigenvalue $s_L^2 L^{2-d}$.
4. **Sharp all-scales unrescaled no-go and factor-of-4 staggered sharpening:** Exact $N'=1$ spectral gap $\min(s_L^2 L^{2-d}, 4\sin^2(\pi/L))$ and, for even $N' \ge 2$ and every $m \ge 1$, the real staggered-block Neumann cosine mode $B_{L,N'}(x,\mu) = \delta_{\mu i}\cos(\frac{\pi(2x_j+1)}{2L})u_0 \in \ker Q_L \cap \ker \delta$ achieving $4\sin^2(\frac{\pi}{2L}) \le \pi^2/L^2$.
5. **Positive restoration, two-sided $\Theta(L^{-2})$ law, and Combes–Thomas decay:** $\min(24/\pi^2, 4\alpha/(8+\alpha)) \le \lambda_{\min}(\widetilde{H}_{L,\alpha}) \le \min(\alpha, 4L^2\sin^2(\pi/L))$ uniformly in $(d, L, N', m)$, yielding $\frac{4}{3L^2} \le \lambda_{\min}(K_0 + L^2 Q_L^* Q_L) \le \frac{4\pi^2}{L^2}$ in $d=4$ and an explicit $(d,L,N',m)$-uniform Combes–Thomas exponential block-localization bound.

All algebraic cores are machine-checked in standalone zero-Mathlib Lean 4.36.0 (36 audited theorems) and cross-checked by an AST-audited zero-float SymPy suite (7 suites, 8/8 `pytest -W error`).
