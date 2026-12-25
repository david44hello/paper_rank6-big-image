# Lean 4 formalization: Theorem B, Theorem C(1), Sections 3–4, and the algebraic core

The paper link stands on the front page of this repository.

This folder formalizes in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) the five foundational automorphic and Galois objects of *Exterior Cubes Break the Rank-Six Galois Irreducibility Barrier* (`P102_1D/AutomorphicGL.lean`, `P102_1D/PartialLFunctions.lean`, `P102_1D/GaloisReps.lean`, `P102_1D/MonodromyAndLie.lean`, `P102_1D/GSpin6AndTransfers.lean`) and proves 29 mapped theorems from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms:

- **Theorem B** (`P102_1D.Section5.theoremB_full`): both Part 1 (orthogonal `Sym² ⊗ d⁻¹` pole at `s = 1`, ordinary multiplier, quadratic discriminant `δ`, and irreducibility when `δ = 1` or the quadratic field of `δ` is totally real or CM) and Part 2 (twisted exterior-square transfer from cuspidal `GL_4`).
- **Theorem C(1)** (`P102_1D.Section4.theoremC1_full`): no attached member has a line; if a member is reducible, it has no line on any finite-index subgroup, and every prime-cyclic base-change tower stays cuspidal with no nontrivial unitary self-twist.
- **Sections 3 and 4** on the five real objects: binary irreducibility (`binary_cusp_irreducible`), Lemma 3.1 (`lemma3_1_ternary_irreducible`), Proposition 3.2 in ranks 4 and 6 (`prop3_2_rank4_ordinary_multiplier`, `prop3_2_rank6_ordinary_multiplier`), Corollary 3.3 (`corollary3_3_rank4_irreducible`), Proposition 4.1 (`prop4_1_hecke_root_forces_quad_selftwist`), and Corollary 4.2 (`corollary4_2_no_line`).
- **Analytic L-function exclusion tests of Section 7.1**: `sec7_1_exclude_parallel_triples` and `sec7_1_dual_triples_contra`.
- **Algebraic and combinatorial core (`Rank6BigImage`, 18 unconditional theorems)**: all displayed identities of Sections 3 and 4, the five-cycle and primitive-group tests of Sections 8.4 and 8.5, the deduction of Theorem C(4) from the root obstruction, and the adjoint-trace formula and degree-`3^r` tower of Theorem D.

Published theorems of other authors invoked in Theorem B, Theorem C(1), and Sections 3–4 enter explicitly as typed fields of six cited-input structures (`AutomorphicLInputs`, `BaseChangeInputs`, `GaloisAttachmentInputs`, `TheoremBTransferInputs`, `AlgebraicGroupInputs`, `TheoremC1Inputs`), never as Lean axioms. Theorem A, global partition propagation in Theorem C(2)–(4), Theorem D on polarized cusps, and Propositions 6.1, 9.1, B.1 and Corollary B.2 are deferred to a subsequent release.

Detailed theorem-by-theorem mapping and list of cited external inputs: [WHAT_TO_READ.md](WHAT_TO_READ.md) and [CLAIM_MAP.tsv](CLAIM_MAP.tsv).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It verifies `FROZEN_STATEMENTS_SHA256SUMS`, scans every Lean source file for forbidden constructs, builds the entire library, and checks the kernel axioms of all 29 mapped declarations against [AUDIT.md](AUDIT.md).
3. To verify every statement in [Challenge.lean](Challenge.lean) against [Solution.lean](Solution.lean) with `lake comparator` (including NanoDa):

       lake --no-cache comparator --config=comparator.json

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
