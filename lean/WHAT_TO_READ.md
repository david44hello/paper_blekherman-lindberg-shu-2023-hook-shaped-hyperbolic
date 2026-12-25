# What to Read (`BLS082`)

A reader's map of the Lean 4 formalization of *The Blekherman–Lindberg–Shu (2023) conjecture on hook-shaped symmetric hyperbolic polynomials is true* (version 4 theorem numbering). Version 4 of the paper describes the earlier release (tag `v2.03`) without the `(d - r)` subspace dimension assertion in Proposition 3.2; this release adds `BLS082.Proofs.Prop32SubspaceDim` (`prop_3_2_subspace_dim`), proving exact membership and `Module.finrank ℝ (prop32Subspace d u μ) = d - r`.

The docstrings above the five compared statements in `RegistryChallenge.lean` name their substantive mathematical hypotheses. All other comments of the library, also those at the head of a file, are short descriptions and do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## 1. Start Here: Frozen Statements & Comparator Interfaces

| File | Role |
|---|---|
| [`RegistryChallenge.lean`](RegistryChallenge.lean) | Standalone Mathlib-only 5-statement challenge (pure term-mode, zero library imports, 5 open `sorry` placeholders: Theorems 1.1, 1.3, 1.4, 1.5, and Proposition 3.2 subspace dimension) |
| [`RegistrySolution.lean`](RegistrySolution.lean) | Proved solution entry point matching `RegistryChallenge.lean` verbatim (`0` `sorry`) |
| [`PrintAxioms.lean`](PrintAxioms.lean) | Public `#check` and `#print axioms` verification for the 5 headline statements |
| [`BLS082/Paper/Statements.lean`](BLS082/Paper/Statements.lean) | All 13 checked declarations covering the 12 numbered theorems, lemmas, and propositions (`0` `sorry`, zero external bridges) |
| [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) | Paper-claim to Lean-declaration mapping with exact version 4 TeX line numbers |
| [`PROOF_STEPS.tsv`](PROOF_STEPS.tsv) | Module-by-module proof route index |
| [`formalization.yaml`](formalization.yaml) | Formalization metadata, MSC 2020 tags, and background DOIs |

## 2. Core Definitions (`BLS082/Defs/`)

- [`BLS082/Defs/Hyperbolic.lean`](BLS082/Defs/Hyperbolic.lean): Real-rootedness `IsRealRooted`, subspaces `polyLe` and `polyZeroSum`, diagonal maps `diagOp` and `IsZeroSumPreserver`, reference polynomials `g0Plus`/`g0Minus`, canonical bilinear operator `TgOp`, coefficient reversal `coeffRev`, polar derivative `polarDeriv`, Schur–Szegő composition `szegoComp`, normalized elementary symmetric polynomials `eTilde`, hook-shaped subspace `hookPoly`/`IsHookShaped`/`hookPolyPg`, hyperbolicity `slicePoly`/`IsHyperbolic`, derivatives `dirDerivOne`/`mixedDerivOne`, root cones `InHPlus`/`InIntHPlus`, Bézoutian matrix `bezoutianMatrix`, non-extendable symbol `gNonExt`, and Conjecture 2.2 counterexample `pConj22` with `IsRationalSOS`.

## 3. Proof Architecture (`BLS082/Proofs/`)

- [`BLS082/Proofs/ClassicalTools.lean`](BLS082/Proofs/ClassicalTools.lean) -> Real-rootedness algebra, Rolle's theorem, polar derivatives, Hurwitz limit theorems, Pólya–Schur diagonal sign necessity, and a one-sign-change Descartes bound (the general Descartes positive-root upper bound is proved in `ElementaryAndSzego.lean` and `TwoBlockAndCounterexamples.lean`).
- [`BLS082/Proofs/SzegoAndBezoutian.lean`](BLS082/Proofs/SzegoAndBezoutian.lean) -> Szegő's Composition Theorem (`szego_composition`) via Laguerre upper-half-plane induction and Hermite–Biehler Bézoutian positive semidefiniteness from strict interlacing (`bezoutian_posSemidef_of_interlacing`).
- [`BLS082/Proofs/ElementaryAndSzego.lean`](BLS082/Proofs/ElementaryAndSzego.lean) -> Self-contained proofs of Lemmas 2.1, 2.2, 2.3, and 2.4.
- [`BLS082/Proofs/TwoBlockAndCounterexamples.lean`](BLS082/Proofs/TwoBlockAndCounterexamples.lean) -> Theorem 1.2 (`thm_1_2_twoblock`), Theorem 1.5 (`thm_1_5_conj22_disproof`), and the non-extendability analytic obstruction core for Theorem 1.4.
- [`BLS082/Proofs/ApolarityAndRP1Rolle.lean`](BLS082/Proofs/ApolarityAndRP1Rolle.lean) -> Lemma 3.1 (`lem_3_1_hyp_sing`), Proposition 3.2 (`prop_3_2_apolarity`), and Proposition 3.3 (`prop_3_3_rp1_rolle`).
- [`BLS082/Proofs/Prop32SubspaceDim.lean`](BLS082/Proofs/Prop32SubspaceDim.lean) -> Proposition 3.2 eq. (4) subspace dimension (`prop_3_2_subspace_dim`): exact membership characterization and `Module.finrank ℝ (prop32Subspace d u μ) = d - r` via an explicit `LinearEquiv` using the apolarity bilinear pairing.
- [`BLS082/Proofs/MainAndSmoothness.lean`](BLS082/Proofs/MainAndSmoothness.lean) -> Theorem 1.1 (`thm_1_1_main`), Theorem 1.3 (`thm_1_3_smoothness_bezout`), and Theorem 1.4 (`thm_1_4_nonext`).

## 4. Scope & Zero External Bridges

All 13 checked declarations in `BLS082/Paper/Statements.lean` — covering all 12 numbered theorems, lemmas, and propositions in version 4 of the paper — are proved unconditionally from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and Mathlib `v4.35.0`, with zero custom axioms and zero external literature hypotheses. Conjecture 8.1 is an open conjecture and is not formalized. See [`AUDIT_NOTES.md`](AUDIT_NOTES.md) for definitional notes.

## 5. How the Release Is Checked

All checks run with Lean `v4.35.0` and Mathlib `v4.35.0`:

- `bash scripts/check.sh` scans for forbidden constructs, builds the library, and confirms all 13 mapped declarations in `CLAIM_MAP.tsv` match [`AUDIT.md`](AUDIT.md) with only `propext`, `Classical.choice`, and `Quot.sound`.
- `lake comparator --config=comparator.json` verifies that all 5 headline statements in [`RegistryChallenge.lean`](RegistryChallenge.lean) are proved in [`RegistrySolution.lean`](RegistrySolution.lean) with identical statements and definitions using only Lean's three standard axioms.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
