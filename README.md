# The Blekherman–Lindberg–Shu (2023) conjecture on hook-shaped symmetric hyperbolic polynomials is true

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v4  
**Permanent record:** https://mathpreprints.org/IJXRD.QZNKR  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25550742  
**Hexagon Math:** https://hexagonmath.org/2612.00707  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.24945581  
**MSC 2020:** 14P10, 26C10, 05E05

## Abstract

We prove the Blekherman–Lindberg–Shu (2023) conjecture on hook-shaped symmetric hyperbolic polynomials and diagonal `0`-sum hyperbolicity preservers, previously established only for degrees `d ≤ 4` via diagonal extension. Fix `d ≥ 1` and `n ≥ d`, and let `e₁ := (1, 0, …, 0) ∈ ℝⁿ`. A hook-shaped symmetric polynomial `p` in `n` variables with `p(1⃗) ≠ 0` is hyperbolic with respect to `1⃗` if and only if the single univariate coordinate slice `t ↦ p(e₁ + (t − 1/n)1⃗)` has `d` real roots, at least `d − 1` of the same sign. Equivalently, a full-degree diagonal linear map on the hyperplane of `0`-sum polynomials preserves real-rootedness if and only if its image of `(t − 1)^(n−1)(t + n − 1)` has `d` real roots, at least `d − 1` of the same sign; we also classify degree-losing maps, where requiring `d − 1` finite roots fails. The proof is completely computer-free and establishes that, for `n = d`, every interior hook-shaped hyperbolic hypersurface in `ℝℙ^(d−1)` is smooth away from the zero-sum hyperplane `{e₁(y) = 0}`, together with a slice-wise positive semidefinite Bézoutian decomposition of the mixed directional derivative `Δ_{1⃗,1⃗} p := (D_{1⃗} p)² − p D_{1⃗}² p`. Finally, we prove that in every degree `d ≥ 5` there exist diagonal `0`-sum hyperbolicity preservers admitting no linear hyperbolicity-preserving extension at all — diagonal or non-diagonal — and we disprove the backward implication of Blekherman, Lindberg, and Shu's companion sum-of-squares conjecture for all `d ≥ 3` and `n ≥ 2`.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_blekherman-lindberg-shu-2023-hook-shaped-hyperbolic/tree/main/lean (5 headline statements compared in `RegistryChallenge.lean` with `lake comparator` using `nanoda` 0.4.32; 13 library declarations checked). All 13 checked declarations in `BLS082/Paper/Statements.lean` — including the 5 compared headline statements (`thm_1_1_main`, `thm_1_3_smoothness_bezout`, `thm_1_4_nonext`, `thm_1_5_conj22_disproof`, `prop_3_2_subspace_dim`) — are proved unconditionally from Lean's three standard axioms, with no custom axioms, no outside results assumed, and no own steps assumed, covering Theorems 1.1–1.5, Lemmas 2.1–2.4 and 3.1, Proposition 3.2 (including exact membership and `(d - r)`-dimensionality of the apolarity polynomial subspace), and Proposition 3.3. Version 4 of the paper (and earlier tag `v2.03`) describes the earlier 12-declaration / 4-compared-statement release where the `(d - r)`-dimensionality in Proposition 3.2 was not formalized; this release adds `prop_3_2_subspace_dim`. Open Conjecture 8.1 is not formalized in Lean.

Theorem numbers as in version 4 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-11-000019&version=2

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_blekherman-lindberg-shu-2023-hook-shaped-hyperbolic/

## Files

- `bls_082_v4.pdf` — Compiled preprint (`v4`, 20 pages, 4 figures).
- `bls_082_v4.tex` — Self-contained LaTeX source (`v4`).
- `lean/` — Lean 4 formalization.
- `SHA256SUMS` — SHA-256 checksums for the `v4` release files.

## Rights

Paper (`bls_082_v4.pdf`, `bls_082_v4.tex`): Copyright © Dave Goel 2026–now. All rights reserved.  
Lean 4 files and repository documentation (`lean/`): Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (34 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 16:43:52 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980959** (`2026-12-20 17:44:32 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:40:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981270** (`2026-12-23 03:56:44 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
