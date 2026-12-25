# Kernel axiom audit

Lean reported dependencies for 29 distinct declarations in 29 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 5.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `P102_1D.Section3.binary_cusp_irreducible` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `P102_1D.Section3.corollary3_3_rank4_irreducible` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `P102_1D.Section3.lemma3_1_ternary_irreducible` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `P102_1D.Section3.prop3_2_rank4_ordinary_multiplier` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `P102_1D.Section4.corollary4_2_no_line` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `P102_1D.Section4.prop4_1_hecke_root_forces_quad_selftwist` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `P102_1D.Section4.theoremC1_full` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `P102_1D.Section5.theoremB_full` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `P102_1D.Section678.prop3_2_rank6_ordinary_multiplier` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `P102_1D.Section678.sec7_1_dual_triples_contra` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `P102_1D.Section678.sec7_1_exclude_parallel_triples` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.corollary3_3_identity` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.lemma3_1_identity` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.prop3_2_eq3_1` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.prop3_2_finite_order` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.prop3_2_identities` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.prop4_1_eq4_1` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.sec8_4_irreducible_quintic` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.sec8_4_no_fixed_small_product` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.sec8_4_no_invariant_list` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.sec8_4_no_multiplier` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.sec8_4_quintic_five_cycle` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.sec8_5_primitive_five_cycle` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.sec8_5_primitive_pair_transitive` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.theoremC4_given_reduction` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.theoremD_adjoint_trace` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.theoremD_from_cubic_tests` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.theoremD_infinite_degree` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.theoremD_tower_degree` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
