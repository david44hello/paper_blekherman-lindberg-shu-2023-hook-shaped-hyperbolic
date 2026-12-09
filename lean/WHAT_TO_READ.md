# What to Read (`BLS082`)

A concise reader's map of the complete, 100% unconditional Lean 4 formalization of *The Blekherman–Lindberg–Shu (2023) conjecture on hook-shaped symmetric hyperbolic polynomials is true* (`v1.00`).

## 1. Start Here: Frozen Statements & Comparator Interfaces

| File | Role |
|---|---|
| [`RegistryChallenge.lean`](RegistryChallenge.lean) | Standalone Mathlib-only 4-theorem challenge (pure term-mode, zero library imports, `4` deliberate `sorry` placeholders: Theorems 1.1, 1.3, 1.4, 1.5) |
| [`RegistrySolution.lean`](RegistrySolution.lean) | Proved standalone solution matching `RegistryChallenge.lean` verbatim (`0` `sorry`) |
| [`PrintAxioms.lean`](PrintAxioms.lean) | Quick public `#check` and `#print axioms` verification for the 4 headline theorems |
| [`BLS082/Paper/Statements.lean`](BLS082/Paper/Statements.lean) | All 12 numbered paper results (`0` `sorry`, zero external bridges) |
| [`../comparator/Challenge.lean`](../comparator/Challenge.lean) | Full 12-declaration minimal-mode comparator challenge (`12` deliberate `sorry` placeholders) |
| [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) | Paper-claim to Lean-declaration mapping with exact TeX line numbers |
| [`PROOF_STEPS.tsv`](PROOF_STEPS.tsv) | Module-by-module proof route index |
| [`formalization.yaml`](formalization.yaml) | Formalization metadata, MSC 2020 tags, and verified background DOIs |

## 2. Core Definitions (`BLS082/Defs/`)

- [`BLS082/Defs/Hyperbolic.lean`](BLS082/Defs/Hyperbolic.lean): Real-rootedness `IsRealRooted`, subspaces `polyLe` and `polyZeroSum`, diagonal maps `diagOp` and `IsZeroSumPreserver`, reference polynomials `g0Plus`/`g0Minus`, canonical bilinear operator `TgOp`, coefficient reversal `coeffRev`, polar derivative `polarDeriv`, Schur–Szegő composition `szegoComp`, normalized elementary symmetric polynomials `eTilde`, hook-shaped subspace `hookPoly`/`IsHookShaped`/`hookPolyPg`, hyperbolicity `slicePoly`/`IsHyperbolic`, derivatives `dirDerivOne`/`mixedDerivOne`, root cones `InHPlus`/`InIntHPlus`, Bézoutian matrix `bezoutianMatrix`, non-extendable symbol `gNonExt`, and Conjecture 2.2 counterexample `pConj22` with `IsRationalSOS`.

## 3. Proof Architecture (`BLS082/Proofs/`)

- [`BLS082/Proofs/ClassicalTools.lean`](BLS082/Proofs/ClassicalTools.lean) → Real-rootedness algebra, Rolle's theorem, polar derivatives, Hurwitz limit theorems, Pólya–Schur diagonal sign characterization, and Descartes' Rule of Signs.
- [`BLS082/Proofs/SzegoAndBezoutian.lean`](BLS082/Proofs/SzegoAndBezoutian.lean) → Szegő's Composition Theorem (`szego_composition`) via Laguerre upper-half-plane induction and Hermite–Biehler Bézoutian positive semidefiniteness from strict interlacing (`bezoutian_posSemidef_of_interlacing`).
- [`BLS082/Proofs/ElementaryAndSzego.lean`](BLS082/Proofs/ElementaryAndSzego.lean) → Self-contained proofs of Lemmas 2.1, 2.2, 2.3, and 2.4.
- [`BLS082/Proofs/TwoBlockAndCounterexamples.lean`](BLS082/Proofs/TwoBlockAndCounterexamples.lean) → Theorem 1.2 (`thm_1_2_twoblock`, Krawtchouk–Descartes–Euler–Rolle), Theorem 1.5 (`thm_1_5_conj22_disproof`, explicit rational SOS disproof of Conjecture 2.2), and the non-extendability analytic obstruction core for Theorem 1.4.
- [`BLS082/Proofs/ApolarityAndRP1Rolle.lean`](BLS082/Proofs/ApolarityAndRP1Rolle.lean) → Lemma 3.1 (`lem_3_1_hyp_sing`), Proposition 3.2 (`prop_3_2_apolarity`), and Proposition 3.3 (`prop_3_3_rp1_rolle`).
- [`BLS082/Proofs/MainAndSmoothness.lean`](BLS082/Proofs/MainAndSmoothness.lean) → Theorem 1.1 (`thm_1_1_main`, Pólya–Schur necessity, degree-losing sufficiency, root-cone homotopy & minimal-modulus blow-up, hook-shaped equivalence), Theorem 1.3 (`thm_1_3_smoothness_bezout`, projective smoothness & PSD Bézoutian), and Theorem 1.4 (`thm_1_4_nonext`).

## 4. Zero External Bridges

Every result in the paper — all 12 numbered theorems, propositions, and lemmas — is proved 100% unconditionally in `lean/BLS082/` and `lean/RegistrySolution.lean` from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and Mathlib `v4.35.0`, with zero custom axioms and zero external literature hypotheses. See [`AUDIT_NOTES.md`](AUDIT_NOTES.md) for definitional notes.

## 5. How This Release Was Checked

- **Cold build & axiom audit:** `bash scripts/check.sh` on Lean `v4.35.0` (`3,044` jobs, `11m03s`, `3.34 GB` peak RSS, `0` errors, `0` warnings, `AUDIT.md` exact match); `lake env lean PrintAxioms.lean` confirms all 4 headline Palomar theorems depend strictly on `[propext, Classical.choice, Quot.sound]`, and a 16-declaration axiom probe (`12` `BLS082.*` + `4` `BLS082Registry.*`) reports `16/16` standard-only with `0` errors.
- **Independent whole-library kernel replay (`7/7`):** `scripts/kernel_replay.sh` (`51,520` exported records, `158/158` safe names, `0` unsafe/partial skipped, export SHA-256 `95bd9e99...`) accepted by `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import` (`51,517`), toolchain `nanoda` (`53,504`), `con-leche --verified` (`51,520`), `con-ron --verified` (`51,520`), plus standalone `nanoda 0.4.32` (`53,504` declarations, `0` errors).
- **Sandboxed `lake comparator` (`7/7`):** Both the 4-theorem standalone pair (`RegistryChallenge` vs `RegistrySolution`, `lean/comparator.json`) and the full 12-declaration pair (`comparator/Challenge.lean` vs `BLS082`, `comparator/comparator.json`) passed in standard mode, external `nanoda 0.4.32` mode, and `--paranoid` mode (all 6 kernels), alongside a mutated-definition negative control on `gNonExt` rejected with exit `1`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
