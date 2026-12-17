# Kernel axiom audit

Lean reported dependencies for 18 distinct declarations in 18 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 7.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `Rank6BigImage.corollary3_3_identity` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.lemma3_1_identity` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.prop3_2_eq3_1` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.prop3_2_finite_order` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.prop3_2_identities` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.prop4_1_eq4_1` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.sec8_4_irreducible_quintic` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.sec8_4_no_fixed_small_product` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.sec8_4_no_invariant_list` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.sec8_4_no_multiplier` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.sec8_4_quintic_five_cycle` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.sec8_5_primitive_five_cycle` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.sec8_5_primitive_pair_transitive` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.theoremC4_given_reduction` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.theoremD_adjoint_trace` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.theoremD_from_cubic_tests` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.theoremD_infinite_degree` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.theoremD_tower_degree` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
