# The Blekherman–Lindberg–Shu (2023) conjecture on hook-shaped symmetric hyperbolic polynomials is true

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (First version: December 7, 2026; This version: December 20, 2026 — Page-1 Lean verification summary update, mathematics and Lean source unchanged)  
**MSC 2020:** 14P10, 26C10, 05E05

## Links

- **Hexagon (durable latest):** https://hexagonmath.org/2612.00707
- **Zenodo (`v3`):** https://doi.org/10.5281/zenodo.25457322 · **Zenodo (all versions):** https://doi.org/10.5281/zenodo.24945581
- **Palomar Lean 4 Registry (`PALOMAR-2026-12-11-000019`, version 1):** https://palomar-registry.org/entry?id=PALOMAR-2026-12-11-000019&version=1
- **Lean 4 Formalization Source (`v2.03`, Apache-2.0):** https://github.com/david44hello/paper_blekherman-lindberg-shu-2023-hook-shaped-hyperbolic/tree/v2.03/lean

## Abstract

We prove the Blekherman–Lindberg–Shu (2023) conjecture on hook-shaped symmetric hyperbolic polynomials and diagonal `0`-sum hyperbolicity preservers, previously established only for degrees `d ≤ 4` via diagonal extension. Fix `d ≥ 1` and `n ≥ d`, and let `e₁ := (1, 0, …, 0) ∈ ℝⁿ`. A hook-shaped symmetric polynomial `p` in `n` variables with `p(1⃗) ≠ 0` is hyperbolic with respect to `1⃗` if and only if the single univariate coordinate slice `t ↦ p(e₁ + (t − 1/n)1⃗)` has `d` real roots, at least `d − 1` of the same sign. Equivalently, a full-degree diagonal linear map on the hyperplane of `0`-sum polynomials preserves real-rootedness if and only if its image of `(t − 1)^(n−1)(t + n − 1)` has `d` real roots, at least `d − 1` of the same sign; we also classify degree-losing maps, where requiring `d − 1` finite roots fails. The proof is completely computer-free and establishes that, for `n = d`, every interior hook-shaped hyperbolic hypersurface in `ℝℙ^(d−1)` is smooth away from the zero-sum hyperplane `{e₁(y) = 0}`, together with a slice-wise positive semidefinite Bézoutian decomposition of the mixed directional derivative `Δ_{1⃗,1⃗} p := (D_{1⃗} p)² − p D_{1⃗}² p`. Finally, we prove that in every degree `d ≥ 5` there exist diagonal `0`-sum hyperbolicity preservers admitting no linear hyperbolicity-preserving extension at all — diagonal or non-diagonal — and we disprove the backward implication of Blekherman, Lindberg, and Shu's companion sum-of-squares conjecture for all `d ≥ 3` and `n ≥ 2`. These results are verified in Lean.

## Lean 4 Verification Scope

These results are verified in Lean 4 using only Lean's three standard axioms, checked with `lake comparator` using `nanoda 0.4.32`, and registered on Palomar at https://palomar-registry.org/entry?id=PALOMAR-2026-12-11-000019&version=1 (zero custom axioms; all `12/12` numbered results are proved unconditionally in [`tree/v2.03/lean`](https://github.com/david44hello/paper_blekherman-lindberg-shu-2023-hook-shaped-hyperbolic/tree/v2.03/lean) on commit `f6748da7`; the Palomar entry registers the `4/4` headline theorems covering 100% of the results stated in the Abstract).

## Files

- `bls_082_v3.pdf` — Compiled preprint (`v3`, 20 pages, 4 figures; MD5 `da6f2b5403717a98ca8ddfcc66087074`).
- `bls_082_v3.tex` — Self-contained LaTeX source (`v3`; MD5 `d74367cb68f873025b1d1551f18a2956`).
- `SHA256SUMS` — SHA-256 checksums for the `v3` release files.

## Rights

Paper (`bls_082_v3.pdf`, `bls_082_v3.tex`): Copyright © Dave Goel 2026–now. All rights reserved.  
Lean 4 formalization (`tree/v2.03/lean`): Apache License 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (34 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 16:43:52 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980959** (`2026-12-20 17:44:32 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
