# Kernel axiom audit

Lean reported dependencies for 44 distinct declarations in 14 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 5.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `P102_1D.Section3.binary_cusp_irreducible` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `P102_1D.Section3.corollary3_3_rank4_irreducible` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `P102_1D.Section3.lemma3_1_ternary_irreducible` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `P102_1D.Section3.prop3_2_rank4_ordinary_multiplier` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `P102_1D.Section4.corollary4_2_no_line` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `P102_1D.Section4.prop4_1_hecke_root_forces_quad_selftwist` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `P102_1D.Section4.theoremC1_full` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `P102_1D.Section5.theoremB_full` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `P102_1D.Section678.prop3_2_rank6_ordinary_multiplier` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `P102_1D.Section678.prop6_1_full` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `P102_1D.Section678.sec4_4_ternary_is_sl3` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `P102_1D.Section678.sec6_1_irred_is_strongly_irred` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `P102_1D.Section678.sec6_3_sym5_sl2_forces_all_irred` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `P102_1D.Section678.sec7_1_dual_triples_contra` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `P102_1D.Section678.sec7_1_exclude_parallel_triples` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `P102_1D.Section678.sec8_1_coset_trace_forces_multiplier` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `P102_1D.Section678.sec8_2_cyclic_descent_multiplier` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `P102_1D.Section678.theoremC2_full` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `P102_1D.Section678.theoremC3_full` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `P102_1D.Section678.theoremC4_full` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `P102_1D.Section678.theoremC_full` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `P102_1D.Stage2Algebra.plane_plus_four_no_zero_triple_indep` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `P102_1D.Stage2Algebra.s3_transitive_index_le_two_cyclic3` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `P102_1D.Stage2Algebra.sl3_prod_sl3_only_pure_zero_triples` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `P102_1D.Stage2Algebra.so3_det_sub_one_eq_zero` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `P102_1D.VListExtra.eq7_1_parallel_triples` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `P102_1D.VListExtra.eq7_2_dual_triples` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `P102_1D.VListExtra.eq8_1_vlist_coset` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.corollary3_3_identity` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.lemma3_1_identity` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.prop3_2_eq3_1` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.prop3_2_finite_order` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.prop3_2_identities` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.prop4_1_eq4_1` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.sec8_4_irreducible_quintic` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.sec8_4_no_fixed_small_product` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.sec8_4_no_invariant_list` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.sec8_4_no_multiplier` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.sec8_4_quintic_five_cycle` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.sec8_5_primitive_five_cycle` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.sec8_5_primitive_pair_transitive` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.theoremD_adjoint_trace` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.theoremD_infinite_degree` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank6BigImage.theoremD_tower_degree` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
