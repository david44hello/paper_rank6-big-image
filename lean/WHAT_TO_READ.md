# What to read

This folder proves in Lean 4, with Lean's mathematical library (Mathlib), selected algebraic and combinatorial steps of the paper *Exterior Cubes Break the Rank-Six Galois Irreducibility Barrier*: the identities of spectra in Sections 3 and 4, the five-cycle and primitive-group tests behind Theorem C(4), and the trace formula and degree count of Theorem D. The definitions are in [Rank6BigImage/Defs/Spectra.lean](Rank6BigImage/Defs/Spectra.lean) and [Rank6BigImage/Defs/Groups.lean](Rank6BigImage/Defs/Groups.lean), and the statements in [Rank6BigImage/Paper/Statements.lean](Rank6BigImage/Paper/Statements.lean). [CLAIM_MAP.tsv](CLAIM_MAP.tsv) maps the results considered here: the Lean theorem for each formalized claim, or what lies outside the formalization and why. Its line numbers refer to the paper's LaTeX source, [paper/rank6_big_image.tex](../paper/rank6_big_image.tex).

Every theorem below is proved from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). No other axiom and no cited result is assumed. Two theorems take a step of the paper that is not formalized here as an explicit hypothesis: the deduction of Theorem C(4) takes the paper's reduction to the roots of one polynomial, and the tower of Theorem D takes the cubic test over each finite extension (hypothesis `supply`). Both are described below.

The paper's main theorems are statements about cuspidal automorphic representations, their Galois representations and their L-functions. These are not formalized here; only the selected algebraic and combinatorial steps listed below are.

## Definitions

At a good place the paper works with lists of Satake parameters: it adds lists by disjoint union, multiplies them by taking all pairwise products, and uses `U^∨` for the reciprocal list (Section 2.3). Here a list is a multiset in a commutative group `M`, and a virtual list is an element of the integral group ring `ℤ[M]` (`VList M`). `ch z` is the one-element list of `z`, `vl s` is the virtual list of a multiset `s`, `dualL s` is the reciprocal list, `wedge k s` is the list of products over the `k`-element sub-multisets, and `sym2L s` is the exterior square together with all squares.

`inducedPerms r Γ` is the set of permutations `σ` of six root positions such that some field automorphism `g ∈ Γ` satisfies `g (r i) = r (σ i)` for every `i`. `conjEnd A` is conjugation `X ↦ A X A⁻¹` on `2 × 2` matrices, and `adTrace A` is its trace minus one, following the paper's convention `Ad U = End U − 1`.

## Proved

- Lemma 3.1, its displayed identity (`lemma3_1_identity`): for `P = 1 + B` with `B` a list of two elements of product `b`, `P − b P^∨ = 1 − b`.
- Corollary 3.3, its displayed identity (`corollary3_3_identity`): for `B` of three elements of product `b`, `P + b P^∨ − ∧²P = 1 + b`.
- Proposition 3.2, the two displayed identities before (3.1) (`prop3_2_identities`) and identity (3.1) (`prop3_2_eq3_1`): for `R = W + B` with `B` a list of two elements of product `b`, `W^∨ m = W`, and `x = b/m`, with `D`, `T`, `S`, `S'`, `X`, `X'` as printed.
- Proposition 3.2, the finiteness step (`prop3_2_finite_order`): in any group, if `x^(nj−2) = 1` with `n ≥ 3` and `j ∈ {−1, 1, 2, −2}`, then `x` has finite order.
- Proposition 4.1, identity (4.1) (`prop4_1_eq4_1`): for `B` of five elements of product `δ`, `∧³P = ∧²P + δ ∧²(P^∨) − P − δ P^∨ + 1 + δ`.
- Section 8.4. Let `r` be six distinct nonzero elements of a field and `g` a field automorphism with `g (r i) = r (σ i)` for a five-cycle `σ`. Then `g` fixes no product of two or of three distinct positions (`sec8_4_no_fixed_small_product`); no value `d` preserves the six roots under `z ↦ d/z` (`sec8_4_no_multiplier`); and there is no nonempty list of at most three such products whose values `g` permutes (`sec8_4_no_invariant_list`).
- Section 8.4, the irreducible factor of degree five: a group of permutations of six letters that preserves five of them and is transitive on those five contains a five-cycle (`sec8_4_quintic_five_cycle`); and if `K` is a normal extension of a field `E` containing six distinct roots of a sextic over `E` with an irreducible factor of degree five, the automorphisms of `K` over `E` induce a five-cycle on the roots (`sec8_4_irreducible_quintic`).
- Section 8.5: a primitive permutation group on six letters is transitive on unordered pairs (`sec8_5_primitive_pair_transitive`) and contains a five-cycle (`sec8_5_primitive_five_cycle`).
- Theorem C(4), the deduction from the root obstruction (`theoremC4_given_reduction`). Here `Reducible` is an arbitrary proposition standing for "some member is reducible", and the paper's reduction in Sections 2.4, 7.3 and 8.3 and Theorem C(3) enters as an explicit hypothesis: a reducible member gives either an ordinary multiplier, whose value at the place preserves the roots under `z ↦ d/z`, or a nonempty list of at most three products of two or three distinct positions, invariant under the group `Γ` of field automorphisms. If the permutations induced by `Γ` contain a five-cycle or a primitive group, `Reducible` is false. This is not Theorem C(4) as a statement about automorphic representations.
- Theorem D, the displayed formula (`theoremD_adjoint_trace`): for an invertible `2 × 2` matrix `A` over any field, `tr Ad A = (tr A)² / det A − 1`.
- Theorem D and Section 10.3, the degree count (`theoremD_tower_degree`, `theoremD_infinite_degree`): if each element of a sequence has degree three over the field generated by the preceding ones, then the first `r` elements generate a field of degree `3^r`, and the whole sequence generates a field of infinite degree. Moreover (`theoremD_from_cubic_tests`): if (hypothesis `supply`) over every finite extension `E` of the starting field some element of a set `S` is a root of a cubic over `E` with no root in `E`, then such a sequence can be chosen in `S`, and `S` generates a field of infinite degree. That the adjoint traces of a plane supply such a cubic over every finite extension (Sections 10.1–10.3, through `ℓ`-adic images and Chebotarev density) is not formalized.

## Not formalized here

- Theorems A and B, Theorem C(1)–(3), Theorem C(4) and Theorem D as statements about automorphic representations, their Galois representations and their L-functions, and Lemma 3.1, Proposition 3.2, Corollary 3.3, Proposition 4.1, Corollary 4.2, Proposition 6.1, Proposition 9.1, Proposition B.1 and Corollary B.2 as statements about cusps and members. Selected algebraic and combinatorial steps of their proofs are the theorems above.
- Theorems E, F, G and H, Lemma 13.1 and Proposition A.1, which are proved in two companion papers that keep this paper's numbering.

## Where the Lean proof takes another route

- Section 8.5: the printed proof shows transitivity on pairs by an orbit-graph argument and then excludes the primitive case through distinct subset products and solvable groups. The Lean proof shows directly that five divides the order of a primitive group on six letters. If it did not, a point stabilizer, of index six, would either contain a three-cycle or be a two-group. In the first case Jordan's theorem on primitive groups containing a three-cycle gives the whole alternating group, whose order is divisible by five; the second case is impossible by a count of fixed points. Cauchy's theorem then gives a five-cycle, and the five-cycle gives transitivity on pairs. The primitive case of Theorem C(4) then follows from the five-cycle case.
- Section 8.4, the multiplier: the printed proof uses that `g` acts trivially on the sixth roots of unity in the splitting field. The Lean proof uses instead that `d` is a product of two of the roots, so that `g⁵` fixes `d`, and that `g` fixes `d⁶`, the square of the product of all six roots. The orbit of `d³` under `g` then has one or five elements, all roots of `y² = d⁶`, so `g` fixes `d³`; in the same way, with `y³ = d³`, `g` fixes `d`.

## How the release was checked

All checks ran with Lean 4.35.0 and Mathlib 4.35.0 on the release's Lean files.

- The command of [README.md](README.md), `bash scripts/check.sh`, ran from an empty build directory. It builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for the 18 mapped theorems with [AUDIT.md](AUDIT.md). Every theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.
- Lean's kernel replay (`leanchecker`) re-checked every module that declares a theorem.
- The full export of the library's declarations was checked by seven runs of five independent checkers: Lean's own checker in default and paranoid mode, lean4lean, con-leche, con-ron, and NanoDa in two versions (the version bundled with the comparator, and NanoDa 0.4.32). All seven checker runs passed.
- `lake comparator`, in standard and paranoid mode with NanoDa 0.4.32 (see [../comparator/README.md](../comparator/README.md)), confirmed that each of the 18 theorems of `comparator/Challenge.lean` is proved in the library with exactly that statement and only the three standard axioms.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
