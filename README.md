# The Blekherman–Lindberg–Shu (2023) conjecture on hook-shaped symmetric hyperbolic polynomials is true

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** 2.00 (First version: December 7, 2026; this version: December 14, 2026)  
**MSC 2020:** 14P10, 26C10, 05E05

## Links

- **Hexagon (durable latest):** https://hexagonmath.org/2612.00707
- **Zenodo (all versions):** https://doi.org/10.5281/zenodo.24945581
- **Palomar Lean 4 Registry (4 headline theorems + 12/12 numbered results, 100% unconditional):** https://palomar-registry.org/entry?id=PALOMAR-2026-12-11-000019&version=1
- **Lean 4 Formalization Source (`v2.03`, Apache-2.0):** https://github.com/david44hello/paper_blekherman-lindberg-shu-2023-hook-shaped-hyperbolic/tree/v2.03/lean

## Abstract

We prove the Blekherman–Lindberg–Shu (2023) conjecture on hook-shaped symmetric hyperbolic polynomials and diagonal $0$-sum hyperbolicity preservers, previously established only for degrees $d \le 4$ via diagonal extension. Fix $d \ge 1$ and $n \ge d$, and let $\mathbf{e}_1 := (1,0,\dots,0) \in \mathbb{R}^n$. A hook-shaped symmetric polynomial $p$ in $n$ variables with $p(\vec{1}) \neq 0$ is hyperbolic with respect to $\vec{1}$ if and only if the single univariate coordinate slice $t \mapsto p(\mathbf{e}_1 + (t - \frac{1}{n})\vec{1})$ has $d$ real roots, at least $d - 1$ of the same sign. Equivalently, a full-degree diagonal linear map on the hyperplane of $0$-sum polynomials preserves real-rootedness if and only if its image of $(t-1)^{n-1}(t+n-1)$ has $d$ real roots, at least $d - 1$ of the same sign; we also classify degree-losing maps, where requiring $d - 1$ finite roots fails. The proof is completely computer-free and establishes that, for $n = d$, every interior hook-shaped hyperbolic hypersurface in $\mathbb{RP}^{d-1}$ is smooth away from the zero-sum hyperplane $\{e_1(y) = 0\}$, together with a slice-wise positive semidefinite Bézoutian decomposition of the mixed directional derivative $\Delta_{\vec{1},\vec{1}} p := (D_{\vec{1}} p)^2 - p D_{\vec{1}}^2 p$. Finally, we prove that in every degree $d \ge 5$ there exist diagonal $0$-sum hyperbolicity preservers admitting no linear hyperbolicity-preserving extension at all — diagonal or non-diagonal — and we disprove the backward implication of Blekherman, Lindberg, and Shu's companion sum-of-squares conjecture for all $d \ge 3$ and $n \ge 2$. These results are verified in Lean 4 with `lake comparator` using `nanoda 0.4.32` and registered on Palomar (`PALOMAR-2026-12-11-000019`).

## Files

- `bls_082_v2.00_8488093d.pdf` — Compiled preprint (20 pages, 4 figures; MD5 `8488093da451927253d0cdf1cfa07b1e`).
- `bls_082_v2.00.tex` — Self-contained LaTeX source (`pdflatex` builds identically to the PDF; MD5 `e1875f3dc61b98ce66c9614ffc051c33`).

## Rights

Paper (`bls_082_v2.00_8488093d.pdf`, `bls_082_v2.00.tex`): All rights reserved.  
Lean 4 formalization (`tree/v2.03/lean`): Apache License 2.0.
