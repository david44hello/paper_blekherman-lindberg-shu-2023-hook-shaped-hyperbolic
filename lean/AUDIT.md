# Kernel axiom audit

Lean reported dependencies for 13 distinct declarations in 13 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 1.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `BLS082.lem_2_1_rolle` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `BLS082.lem_2_2_subspace` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `BLS082.lem_2_3_Dg_interlace` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `BLS082.lem_2_4_szego_simple` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `BLS082.lem_3_1_hyp_sing` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `BLS082.prop_3_2_apolarity` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `BLS082.prop_3_2_subspace_dim` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `BLS082.prop_3_3_rp1_rolle` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `BLS082.thm_1_1_main` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `BLS082.thm_1_2_twoblock` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `BLS082.thm_1_3_smoothness_bezout` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `BLS082.thm_1_4_nonext` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `BLS082.thm_1_5_conj22_disproof` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
