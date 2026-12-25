<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-11-000019](https://palomar-registry.org/entry?id=PALOMAR-2026-12-11-000019&version=2).**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again for the theorems in its entry | registered December 25, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_blekherman-lindberg-shu-2023-hook-shaped-hyperbolic/
<!-- LIVE-LINKS-END -->

# The Blekherman–Lindberg–Shu (2023) conjecture on hook-shaped symmetric hyperbolic polynomials is true

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_blekherman-lindberg-shu-2023-hook-shaped-hyperbolic/

Theorem numbers as in version 4 of the paper.

Version 4 of the paper (and the version 1 registry entry above) describes the earlier 12-declaration / 4-compared-statement release (tag `v2.03`), where the `(d - r)`-dimensionality of the apolarity polynomial subspace in Proposition 3.2 was not formalized; this release adds `prop_3_2_subspace_dim`, proving both the exact membership characterization and `finrank = d - r` of that subspace.

Lean 4 source: https://github.com/david44hello/paper_blekherman-lindberg-shu-2023-hook-shaped-hyperbolic/tree/main/lean (5 headline statements compared in `RegistryChallenge.lean` with `lake comparator` using `nanoda` 0.4.32; 13 library declarations checked).

All 13 checked declarations in `BLS082/Paper/Statements.lean` — and the 5 compared headline statements re-exported and proved in `RegistrySolution.lean` (`thm_1_1_main`, `thm_1_3_smoothness_bezout`, `thm_1_4_nonext`, `thm_1_5_conj22_disproof`, `prop_3_2_subspace_dim`, matching the 5 open challenge statements in `RegistryChallenge.lean`) — are proved unconditionally from Lean's three standard axioms, with no custom axioms, no outside results assumed, and no own steps assumed: Theorems 1.1–1.5, Lemmas 2.1–2.4 and 3.1, Proposition 3.2 (apolarity obstruction and exact `(d - r)`-dimensional polynomial subspace `prop_3_2_subspace_dim`), and Proposition 3.3 (`ℝℙ^1` Möbius–Rolle obstruction).

Not formalized here: the open Conjecture 8.1 (one-root-peeling interlacing). See [WHAT_TO_READ.md](WHAT_TO_READ.md) and [CLAIM_MAP.tsv](CLAIM_MAP.tsv) for exact scopes.

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, scans for forbidden constructs, and compares the axioms Lean reports for all 13 mapped declarations with [AUDIT.md](AUDIT.md).
3. To run the standalone statement-and-kernel comparison, run `lake comparator --config=comparator.json` (which compares all 5 headline statements in [RegistryChallenge.lean](RegistryChallenge.lean) against [RegistrySolution.lean](RegistrySolution.lean)).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
