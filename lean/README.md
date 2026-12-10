# Lean 4 Formalization (`BLS082`)

Complete, 100% unconditional Lean `v4.35.0` formalization of *The Blekherman–Lindberg–Shu (2023) conjecture on hook-shaped symmetric hyperbolic polynomials is true* (`v1.00`, Dave Goel) — proving all **12/12** numbered results in `lean/BLS082/` and `lean/RegistrySolution.lean` from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) alone with zero external bridges (`lean/RegistryChallenge.lean` and `comparator/Challenge.lean` hold the 4 and 12 statement-side Comparator `sorry` placeholders).

## Headline Palomar Targets (`lean/RegistryChallenge.lean`)

1. `BLS082Registry.thm_1_1_main` (**Theorem 1.1**): Complete resolution of Blekherman–Lindberg–Shu Conjecture 2.1 for all `n ≥ d ≥ 1` (both diagonal `0`-sum hyperbolicity preservers and hook-shaped symmetric hyperbolic polynomials for `γ_0 ≠ 0`, characterized by the single univariate slice having `d` real roots, counted with multiplicity, with at least `d - 1` all nonnegative or all nonpositive — lying in one closed half-line through zero) and exact degree-losing classification (`γ_0 = 0`, where the test output `T((t - 1)^{n-1}(t + n - 1))` is either zero or a nonzero real-rooted polynomial whose roots lie on one closed half-line through zero).
2. `BLS082Registry.thm_1_3_smoothness_bezout` (**Theorem 1.3**): Nonzero root simplicity, real projective smoothness of `{p_g(y) = 0} ⊂ ℝℙ^{d-1}` away from `{e_1(y) = 0}`, exact `0`-multiplicity, strict interlacing of `Q = D(P)` and `P'`, and exact slice-wise positive semidefinite Bézoutian decomposition of `Δ_{1,1} p_g`.
3. `BLS082Registry.thm_1_4_nonext` (**Theorem 1.4**): Non-diagonal non-extendability for every `d ≥ 5`: `T_{g_d}` preserves `0`-sum hyperbolicity yet admits no linear hyperbolicity-preserving extension on `ℝ[t]_d`.
4. `BLS082Registry.thm_1_5_conj22_disproof` (**Theorem 1.5**): Disproof of the backward implication of Conjecture 2.2 for every `d ≥ 3, n ≥ 2` via an explicit rational sum of squares for `Δ_{1,1} p_{n,d}`.

All supporting results (Theorem 1.2, Lemmas 2.1–2.4, Lemma 3.1, and Propositions 3.2–3.3) are proved unconditionally in `lean/BLS082/`.

## Quick Verification

```bash
cd lean
bash scripts/check.sh          # full build + source scan + CLAIM_MAP axiom audit
lake env lean PrintAxioms.lean # #check and #print axioms for the 4 headline theorems
bash scripts/kernel_replay.sh  # whole-library export replay across 6 checker invocations (leanchecker & leanchecker-paranoid share Lean's default kernel)
```

See [`WHAT_TO_READ.md`](WHAT_TO_READ.md) for a guided tour, [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) for the paper-to-Lean index, and [`AUDIT_NOTES.md`](AUDIT_NOTES.md) for scope and definitional notes.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
