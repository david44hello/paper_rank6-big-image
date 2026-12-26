<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Conditional Lean 4 counterparts of **Theorem B** (`P102_1D.Section5.theoremB_full`) and **Theorem C(1)** (`P102_1D.Section4.theoremC1_full`) — exported as two compared declarations in `Challenge.lean` (partial scope for the paper: Theorem A, Theorem D, Proposition 9.1, and Appendix B are not formalized, and library-only conditional Section 6–8 results depending on `TorusAndWeylInputs` are excluded from `Challenge.lean`) — are proved given explicit typed inputs (cited bibliography results together with the paper-specific arithmetic-geometry deductions and connecting bridges of this paper's own proof from §§2.1–2.3, 3.1–3.2, 4.1–4.3, and 5.1–5.4 listed below; no custom Lean axioms).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | proofs accepted by Lean 4's kernel (`v4.35.0`) | passed |
| nanoda | independent proof checker (`nanoda 0.4.32`) run alongside Comparator | passed |
| Comparator | the two proved declarations match the exact statements in `Challenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_rank6-big-image/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization: *Exterior Cubes Break the Rank-Six Galois Irreducibility Barrier*

Theorem numbers as in version 1 of the paper.

The paper link stands on the front page of this repository (`doi:10.5281/zenodo.25327605`). This folder constructs in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`, checked by Lean 4, `nanoda 0.4.32`, and `lake comparator`) the five foundational automorphic and Galois objects (`P102_1D/AutomorphicGL.lean`, `P102_1D/PartialLFunctions.lean`, `P102_1D/GaloisReps.lean`, `P102_1D/MonodromyAndLie.lean`, `P102_1D/GSpin6AndTransfers.lean`) and proves two compared headline theorems in [Challenge.lean](Challenge.lean) using only Lean's three standard axioms and no custom Lean axioms:

- **Theorem B** (`P102_1D.Section5.theoremB_full`): both Part 1 (orthogonal `Sym² ⊗ d⁻¹` pole at `s = 1`, ordinary multiplier, quadratic discriminant `δ = ω_R / d³`, and irreducibility of every attached member at every prime whenever `δ = 1` or the quadratic field of `δ` is totally real or CM) and Part 2 (twisted exterior-square transfer from a cuspidal `GL_4` representation forces irreducibility of every attached member at every prime).
- **Theorem C(1)** (`P102_1D.Section4.theoremC1_full`): no attached member has a line; if a member is reducible, it has no line on any finite-index subgroup, and every prime-cyclic base-change tower stays cuspidal with no nontrivial self-twist.

## Explicit Inputs and Scope (`partial`)

Both compared theorems are conditional on six typed `Prop`-valued interface structures (`AutomorphicLInputs`, `BaseChangeInputs`, `GaloisAttachmentInputs`, `TheoremBTransferInputs`, `AlgebraicGroupInputs` in [P102_1D/ExternalInputs.lean](P102_1D/ExternalInputs.lean) and `TheoremC1Inputs` in [P102_1D/TheoremC_Inputs.lean](P102_1D/TheoremC_Inputs.lean)), which are passed as theorem inputs rather than proved in Lean (note that `theoremC1_full` accepts the full shared `TheoremBTransferInputs` bundle as a hypothesis):

1. **Cited bibliography results and textbook facts (assumed as typed inputs, not proved in Lean):** `[BB]` (Blomer–Brumley Ramanujan bound), `[Co]` (Cogdell standard/Hecke/Rankin–Selberg `L`-function pole orders and GSMO isobaric uniqueness), `[Sh]`/`[Be]`/`[Ta]` (Shahidi/Belt/Takeda `Sym²` and `∧²` analytic properties), `[GiR, Thm 3.2]` (Ginzburg–Rallis `∧³` analytic properties), `[AC]` (Arthur–Clozel prime-cyclic base change), `[HLTT]`/`[AHTW]` (Galois attachment and de Rhamness), `[BH]` (Böckle–Hui algebraic Hecke characters from lines), `[Ch]` (Conrad/Chevalley congruence-subgroup theorem), `[Pat, Lem 2.3.4]` (Patrikis Weil–Artin infinity exponents), `[RAd]` (Ramakrishnan `GL_3` adjoint transfer), `[Ra, Thm M]` (Ramakrishnan binary tensor transfer), `[HS]`/`[GT]` (Hundley–Sayag and Gee–Taïbi `GSpin_6` descent and Hiraga–Saito restriction), `[MW]` (Mœglin–Waldspurger discrete `GL_4` classification), `[Ki, Thm 5.3.1]` (Kim `∧² : GL_4 → GL_6`), global CFT, Chebotarev/Brauer–Nesbitt, Clifford theory, and Humphreys/Borel dim-4 classification.
2. **Paper-specific arithmetic-geometry deductions and connecting bridges of this paper's own proof** packaged alongside those cited inputs because the ambient automorphic/local-global machinery is not yet in Mathlib `v4.35.0`:
   - *Shared by both Theorem B and Theorem C(1):* totally real de Rham attachment via CM quadratic descent (§§2.1–2.2, `exists_attached_CM`); complex archimedean temperedness/regularity/matching of exterior-square parameters and the Galois exterior-square comparison (5.2) `ρ ≃ β ⊗ ∧² U` (§§2.1, 5.1–5.2, `kim_ext2_arch_and_galois`); square-multiplier `GSpin_6` descent with standard transfer (§5.1, `arthur_gee_taibi_descent`); `GSpin_6 → GL_4` recovery of discrete unitary `P` and `η` satisfying (5.1) (§5.1, `hiraga_saito_restriction`); twisted exterior-square isobaric decomposition of `P₁ ⊞ P₂` containing a `GL_1` character summand (§5.3, `ramakrishnan_binary_tensor`); quadratic base-change `Sym²` incomplete Euler-product factorization (§5.4, `quadratic_bc_sym2_factor`); Galois bilinear-pairing-to-automorphic-ordinary-multiplier bridge (§§2.2, 5.3, `galois_cft_and_dual_bridge`); rank-2 and rank-4 unitary CM twist construction giving a regular algebraic cusp at net shift zero (§§3.1, 5.2, `chevalley_cm_twist_integral`); fresh-ramified CM quadratic extension with universal self-twist exclusion (§§2.2, 5.4, `exists_cm_quadratic_fresh_ram`); prime-cyclic base change with regular algebraic split constituents and rank correction `t_sub = t + (n/ℓ - n)/2` (§§2.1, 2.3, 4.2, 5.4, `cyclic_base_change`); split cyclic base-change direct-sum decomposition into pairwise nonisomorphic, transitively permuted Galois blocks (§§2.2, 4.2, 5.4, `attached_unique_and_bc`); unitary Hecke root, inverse-twist regular algebraic cuspidal realization at `(n-1)/2`, and attached de Rham representation with a fixed Galois line (§§2.2, 3.1–3.2, 4.1, `line_gives_unitary_hecke_root`); `GL_3` adjoint transfer with nonzero integral angular-difference condition on binary infinity parameters and Galois comparison `ρ_P ≃ Ad(ρ_f)` (§3.1, `ramakrishnan_gl3_adjoint`); plus the elementary extensions `sym2_ext2_analytic` (unit at real `r > 1`), `ext3_analytic` (omission-set enlargement), `ordinary_multiplier_arch_reflection` (§§2.2, 5.2), and `two_plane_decomp_hecke_dets` (§3.2 spectral split, plane duality, and determinant identities).
   - *Theorem B only:* specialized 4-dimensional irreducible Clifford/classification disjunction (irreducible exterior square vs Galois bilinear multiplier vs exchanged `2+2` blocks with quadratic character vs transitive 4-line monomial) together with distinctness of the six monomial pair characters (§5.3, `dim4_clifford_and_weyl`).
   - *Theorem C(1) only:* prime-order self-twist Galois character and invertible intertwiner preserving every irreducible constituent (§§2.2, 4.1, 4.3, `ht_regular_selftwist`); stabilizer-field data (`D/F`, `L/F`, `Gal(L/F) ↪ S_j`), line over `L`, fibrewise distinct infinity exponents, parallel-exponent vs CM-factorization alternative, and conditional prime-cyclic totally real/CM tower construction to `L` (§4.2, `clifford_line_extension`); plus `cft_prime_cyclic_field` (trivialized changed central character, §4.1) and `attached_restriction` (finite-restriction comparison and de Rham invariance, §§2.2, 4.1).
3. **Foundational note:** while `CanonicalBdRPlus` and `CanonicalAcris` in [P102_1D/GaloisReps.lean](P102_1D/GaloisReps.lean) are proved nontrivial, constructing a full inhabitant of `CanonicalLocalFontaineData F p v` remains unformalized.

**Library-only and unformalized results:**
- Additional conditional theorems for **Proposition 6.1** and **Theorem C(2)–(4)** (`P102_1D.Section678.*`, which additionally depend on `TorusAndWeylInputs` packaging arithmetic/torus-transfer reductions from §§2.2, 4.4, 6.1–6.3, 7.1–7.3, and 8.1–8.4) and unconditional pure-Mathlib algebraic/combinatorial lemmas (`Rank6BigImage.*`, `P102_1D.Stage2Algebra.*`) remain proved in the library and are **excluded from [Challenge.lean](Challenge.lean)**.
- **Theorem A**, **Theorem D** on polarized cusps, **Proposition 9.1**, **Appendix B** (Proposition B.1 and Corollary B.2), and companion-paper **Theorems E–H** are not formalized in this release. See [WHAT_TO_READ.md](WHAT_TO_READ.md), [CLAIM_MAP.tsv](CLAIM_MAP.tsv), and [formalization.yaml](formalization.yaml).

## How to Verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It verifies `FROZEN_STATEMENTS_SHA256SUMS`, scans every Lean source file for forbidden constructs, builds the entire library, and checks the kernel axioms of all mapped declarations in `CLAIM_MAP.tsv`.
3. To verify the two compared headline declarations in [Challenge.lean](Challenge.lean) against [Solution.lean](Solution.lean) with `lake comparator` using `nanoda 0.4.32`:

       lake --no-cache comparator --config=comparator.json

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [LICENSE](../LICENSE).
