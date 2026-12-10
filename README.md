# The Blekherman–Lindberg–Shu (2023) Conjecture on Hook-Shaped Symmetric Hyperbolic Polynomials Is True — Lean 4 Formalization

Author: Dave Goel
ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943)

Complete, 100% unconditional Lean `v4.35.0` formalization of *The Blekherman–Lindberg–Shu (2023) conjecture on hook-shaped symmetric hyperbolic polynomials is true* (`v1.00`, Zenodo Concept DOI `10.5281/zenodo.24945581`, `v1.00` DOI `10.5281/zenodo.24945582`, Hexagon `2612.00707`).

## Headline Palomar Targets (`lean/RegistryChallenge.lean`)

Four standalone, pure-Mathlib research theorems proved in `lean/BLS082/` and `lean/RegistrySolution.lean` from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) alone with zero custom axioms and zero external bridges (`lean/RegistryChallenge.lean` holds the 4 statement-side Comparator `sorry` placeholders):

1. `BLS082Registry.thm_1_1_main` (**Theorem 1.1**): Complete resolution of Blekherman–Lindberg–Shu Conjecture 2.1 for all `n ≥ d ≥ 1` (both diagonal `0`-sum hyperbolicity preservers and hook-shaped symmetric hyperbolic polynomials for `γ_0 ≠ 0`, characterized by the single univariate slice having `d` real roots, counted with multiplicity, with at least `d - 1` all nonnegative or all nonpositive — lying in one closed half-line through zero) and exact degree-losing classification (`γ_0 = 0`, where the test output `T((t - 1)^{n-1}(t + n - 1))` is either zero or a nonzero real-rooted polynomial whose roots lie on one closed half-line through zero).
2. `BLS082Registry.thm_1_3_smoothness_bezout` (**Theorem 1.3**): Nonzero root simplicity, real projective smoothness of `{p_g(y) = 0} ⊂ ℝℙ^{d-1}` away from `{e_1(y) = 0}`, exact `0`-multiplicity, strict interlacing of `Q = D(P)` and `P'`, and exact slice-wise positive semidefinite Bézoutian decomposition of `Δ_{1,1} p_g`.
3. `BLS082Registry.thm_1_4_nonext` (**Theorem 1.4**): Non-diagonal non-extendability for every degree `d ≥ 5`: `T_{g_d}` is a `0`-sum hyperbolicity preserver admitting no linear hyperbolicity-preserving extension (diagonal or non-diagonal) on `ℝ[t]_d`.
4. `BLS082Registry.thm_1_5_conj22_disproof` (**Theorem 1.5**): Disproof of the backward implication of Conjecture 2.2 for every `d ≥ 3, n ≥ 2`: `p_{n,d}(x) = 2 (ẽ_1^n)^d - (ẽ_1^n)^{d-2} ẽ_2^n` is not hyperbolic with respect to `1`, yet `Δ_{1,1} p_{n,d}` is an explicit rational sum of squares.

All supporting results of the paper — Theorem 1.2 (2-Block Krawtchouk–Descartes–Euler–Rolle Theorem), Lemmas 2.1–2.4, Lemma 3.1, and Propositions 3.2–3.3 (`12/12` numbered paper results) — are proved unconditionally in `lean/BLS082/`.

## Quick Start

```bash
cd lean
bash scripts/check.sh          # full build, source scan, and CLAIM_MAP axiom audit
lake env lean PrintAxioms.lean # #check and #print axioms for the 4 headline theorems
```

See [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`lean/AUDIT_NOTES.md`](lean/AUDIT_NOTES.md).

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).
