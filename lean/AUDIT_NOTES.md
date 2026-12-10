# Audit Notes (`BLS082`)

This file records the exact formalization scope, definitional choices, and axiom transparency for the Lean 4.35.0 formalization of *The Blekherman–Lindberg–Shu (2023) conjecture on hook-shaped symmetric hyperbolic polynomials is true* (`v1.00`).

## 1. Complete Unconditional Coverage (Zero External Bridges)

All 12 numbered results in the paper (`v1.00`) are formalized and proved 100% unconditionally in `lean/BLS082/` and `lean/RegistrySolution.lean` from Mathlib `v4.35.0` and Lean's three standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`) alone, with zero custom axioms, zero `ExternalInputs`, zero structural envelopes, zero `native_decide`, and zero proof holes (the two Comparator challenge scaffolds `lean/RegistryChallenge.lean` and `comparator/Challenge.lean` carry 4 and 12 deliberate statement-side `sorry` placeholders respectively):

- **Theorem 1.1** (`BLS082.thm_1_1_main`): Complete resolution of Blekherman–Lindberg–Shu Conjecture 2.1 for all `n ≥ d ≥ 1` (both diagonal `0`-sum hyperbolicity preservers and hook-shaped symmetric hyperbolic polynomials for `γ_0 ≠ 0`, where the slice test requires `d` real roots, counted with multiplicity, with at least `d - 1` all nonnegative or all nonpositive — lying in one closed half-line through zero) and exact degree-losing classification (`γ_0 = 0`, where the test output `T((t - 1)^{n-1}(t + n - 1))` is either zero or a nonzero real-rooted polynomial whose roots lie on one closed half-line through zero).
- **Theorem 1.2** (`BLS082.thm_1_2_twoblock`): 2-Block Krawtchouk–Descartes–Euler–Rolle Theorem giving exact positive/negative root counts and strict interval containment for every `2`-block partition `h_{a,b}` and `g ∈ int(H_{+,0,d})`.
- **Theorem 1.3** (`BLS082.thm_1_3_smoothness_bezout`): Nonzero root simplicity, real projective smoothness of `{p_g(y) = 0} ⊂ ℝℙ^{d-1}` away from `{e_1(y) = 0}`, exact `0`-multiplicity, strict interlacing of `Q = D(P)` and `P'`, and exact slice-wise positive semidefinite Bézoutian decomposition of `Δ_{1,1} p_g`.
- **Theorem 1.4** (`BLS082.thm_1_4_nonext`): Non-diagonal non-extendability for every degree `d ≥ 5`: `T_{g_d}` preserves `0`-sum hyperbolicity yet admits no linear hyperbolicity-preserving extension on `ℝ[t]_d`.
- **Theorem 1.5** (`BLS082.thm_1_5_conj22_disproof`): Disproof of the backward implication of Conjecture 2.2 for every `d ≥ 3, n ≥ 2` via an explicit rational sum of squares for `Δ_{1,1} p_{n,d}`.
- **Lemmas 2.1–2.4** (`lem_2_1_rolle`, `lem_2_2_subspace`, `lem_2_3_Dg_interlace`, `lem_2_4_szego_simple`), **Lemma 3.1** (`lem_3_1_hyp_sing`), and **Propositions 3.2–3.3** (`prop_3_2_apolarity`, `prop_3_3_rp1_rolle`): All supporting analytic and algebraic lemmas, including from-scratch proofs of Descartes' Rule of Signs, Szegő's Composition Theorem, Hurwitz root-limit closure, Hermite–Biehler Bézoutian positive semidefiniteness, and Pólya–Schur diagonal necessity.

`Conjecture 8.1` (`\label{conj:orp}`) is an open conjecture and is recorded as `NOT COUNTED` in `CLAIM_MAP.tsv`.

## 2. Definitional Notes

1. **Real-rootedness (`IsRealRooted`):** Defined directly via Mathlib's `Polynomial.Splits` over `ℝ` (`p.Splits`), which holds for the zero polynomial (`Splits.zero`) and for nonzero `p` is equivalent to `p.roots.card = p.natDegree`, matching the paper's `H_{m,0}` convention verbatim.
2. **Hook-shaped polynomial `p_g` (`hookPolyPg`):** Constructed explicitly in the hook-shaped basis `{(ẽ_1^n)^{d-i} ẽ_i^n}_{i=1}^{min(n,d)}` via exact binomial inversion (`hookPolyPgCoeff`), matching `p_g(1) = g.coeff d` and `T_g(h_x)(t) = (-1)^d p_g(x - t 1)` on `{∑ x_j = 0}`.
3. **Bézoutian matrix (`bezoutianMatrix`):** Defined directly via its closed-form symmetric `(d-1) × (d-1)` entry formula `M_{i,j} = ∑_{k=0}^{min(i,j)} (A_{i+j+1-k} B_k - A_k B_{i+j+1-k})`, certified positive semidefinite via Mathlib's `Matrix.PosSemidef`.
4. **Explicit rational sum of squares (`IsRationalSOS`):** Formulated as a finite nonnegative `ℚ`-linear combination of squares of polynomials in `ℚ[x_1, ..., x_n]` mapped via `Rat.castHom ℝ` into `ℝ[x_1, ..., x_n]`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
