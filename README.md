# Exterior Cubes Break the Rank-Six Galois Irreducibility Barrier

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)  
**Paper:** [Zenodo 25327605](https://zenodo.org/records/25327605)

This repository contains the frozen manuscript (`v1`), public LaTeX source, and Lean 4 formalization companion (`lean/`) for *Exterior Cubes Break the Rank-Six Galois Irreducibility Barrier*.

This paper is Part I of a three-paper series with *One Symplectic Member Forces Strong Irreducibility at Almost Every Prime in Rank Six* (Part II) and *Trace Zero Decides Strong Irreducibility and Full Adelic Image for Non-Self-Dual GL(3) and GL(4)* (Part III).

## Summary

For every regular algebraic polarized cuspidal automorphic representation of `GL₆` over `ℚ` or an imaginary quadratic field, every attached Galois representation at an odd prime is proved irreducible, and at `p = 2` the conclusion follows from a known modularity theorem at the prime `2`. Over totally real and CM fields, every member is irreducible for orthogonal cusps whose discriminant is trivial or cuts out a totally real or CM extension, including all exterior-square transfers from `GL₄`. For an arbitrary cusp no member contains a line; without ordinary essential self-duality the constituent dimensions are independent of the coefficient prime; a single good polynomial whose Galois group on its six roots contains a five-cycle or acts primitively forces irreducibility at every prime; and if some member of a polarized cusp were reducible, it would contain a plane whose adjoint Frobenius traces generate a field of infinite degree over `ℚ`.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/rank6_big_image_v1.pdf` | Frozen `v1` manuscript PDF (28 pages) |
| `paper/rank6_big_image.tex` | Public LaTeX source for `v1` |
| `lean/` | Lean 4 (`v4.35.0`) formalization companion (`partial`, `44` mapped declarations across `39` `.lean` files, `0` custom axioms; see scope below) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and Lean companion files |

## Summary and Scope (`partial`)

Lean 4 source: https://github.com/david44hello/paper_rank6-big-image/tree/main/lean (checked with lake comparator using nanoda 0.4.32).

In Lean 4 (`v4.35.0`, Mathlib `v4.35.0`), this package constructs the five foundational automorphic and Galois objects (`AutomorphicGL`, `PartialLFunctions`, `GaloisReps`, `MonodromyAndLie`, `GSpin6AndTransfers`) and proves two compared headline theorems in [`lean/Challenge.lean`](lean/Challenge.lean) — **Theorem B** (`P102_1D.Section5.theoremB_full`) and **Theorem C(1)** (`P102_1D.Section4.theoremC1_full`) — using only Lean's three standard axioms and no custom Lean axioms.

**Assumed inputs (not formalized in Lean):** Both compared theorems are conditional on explicit typed `Prop`-valued interface structures (`AutomorphicLInputs`, `BaseChangeInputs`, `GaloisAttachmentInputs`, `TheoremBTransferInputs`, `AlgebraicGroupInputs`, and `TheoremC1Inputs` in `lean/P102_1D/ExternalInputs.lean` and `lean/P102_1D/TheoremC_Inputs.lean`; note that `theoremC1_full` takes the full shared `TheoremBTransferInputs` bundle as a hypothesis). Those structures combine cited bibliography results (`[BB]`, `[GR]`, `[Co]`, `[Sh]`, `[Be]`, `[Ta]`, `[GiR]`, `[AC]`, `[HLTT]`, `[AHTW]`, `[BH]`, `[Ch]`, `[Pat]`, `[RAd]`, `[Ra]`, `[HS]`, `[GT]`, `[MW]`, `[Ki]`) and textbook facts (global CFT, Chebotarev/Brauer–Nesbitt, Clifford theory, Humphreys/Borel classification) together with paper-specific arithmetic-geometry deductions and connecting bridges of this paper's own proof from §§2.1–2.3, 3.1–3.2, 4.1–4.3, and 5.1–5.4:
- **Shared by both Theorem B and Theorem C(1):** totally real de Rham attachment via CM quadratic descent (`exists_attached_CM`, §§2.1–2.2); complex archimedean temperedness/regularity/matching of exterior-square parameters and the Galois exterior-square comparison (5.2) `ρ ≃ β ⊗ ∧² U` (`kim_ext2_arch_and_galois`, §§2.1, 5.1–5.2); square-multiplier `GSpin_6` descent with standard transfer (`arthur_gee_taibi_descent`, §5.1); `GSpin_6 → GL_4` recovery of discrete unitary `P` and `η` satisfying (5.1) (`hiraga_saito_restriction`, §5.1); twisted exterior-square isobaric decomposition of `P₁ ⊞ P₂` containing a `GL_1` character summand (`ramakrishnan_binary_tensor`, §5.3); quadratic base-change `Sym²` incomplete Euler-product factorization (`quadratic_bc_sym2_factor`, §5.4); Galois bilinear-pairing-to-automorphic-ordinary-multiplier bridge (`galois_cft_and_dual_bridge`, §§2.2, 5.3); rank-2 and rank-4 unitary CM twist construction giving a regular algebraic cusp at net shift zero (`chevalley_cm_twist_integral`, §§3.1, 5.2); fresh-ramified CM quadratic extension with universal self-twist exclusion (`exists_cm_quadratic_fresh_ram`, §§2.2, 5.4); prime-cyclic base change with regular algebraic split constituents and rank correction `t_sub = t + (n/ℓ - n)/2` (`cyclic_base_change`, §§2.1, 2.3, 4.2, 5.4); split cyclic base-change decomposition into pairwise nonisomorphic, transitively permuted Galois blocks (`attached_unique_and_bc`, §§2.2, 4.2, 5.4); unitary Hecke root, inverse-twist regular algebraic cuspidal realization at `(n-1)/2`, and attached de Rham representation with a fixed Galois line (`line_gives_unitary_hecke_root`, §§2.2, 3.1–3.2, 4.1); `GL_3` adjoint transfer with nonzero integral angular-difference condition on binary infinity parameters and Galois comparison `ρ_P ≃ Ad(ρ_f)` (`ramakrishnan_gl3_adjoint`, §3.1); plus elementary extensions (`sym2_ext2_analytic` unit at real `r > 1`, `ext3_analytic` omission-set enlargement, `ordinary_multiplier_arch_reflection`, and `two_plane_decomp_hecke_dets` §3.2 determinant identities).
- **Theorem B only:** specialized 4-dimensional irreducible Clifford/classification disjunction (irreducible exterior square vs Galois bilinear multiplier vs exchanged `2+2` blocks with quadratic character vs transitive 4-line monomial) together with distinctness of the six monomial pair characters (`dim4_clifford_and_weyl`, §5.3).
- **Theorem C(1) only:** prime-order self-twist Galois character and invertible intertwiner preserving every irreducible constituent (`ht_regular_selftwist`, §§2.2, 4.1, 4.3); stabilizer-field data (`D/F`, `L/F`, `Gal(L/F) ↪ S_j`), line over `L`, fibrewise distinct infinity exponents, parallel-exponent vs CM-factorization alternative, and conditional prime-cyclic totally real/CM tower construction to `L` (`clifford_line_extension`, §4.2); plus `cft_prime_cyclic_field` (trivialized changed central character, §4.1) and `attached_restriction` (§§2.2, 4.1).
- **Foundational obligation:** while `CanonicalBdRPlus` and `CanonicalAcris` in `lean/P102_1D/GaloisReps.lean` are proved nontrivial, constructing a full inhabitant of `CanonicalLocalFontaineData F p v` remains unformalized.

**Library-only and omitted results:** Additional conditional library theorems proving **Proposition 6.1** and **Theorem C(2)–(4)** (`P102_1D.Section678.*`, which additionally depend on `TorusAndWeylInputs` packaging arithmetic/torus-transfer reductions of §§2.2, 4.4, 6.1–6.3, 7.1–7.3, and 8.1–8.4) and unconditional pure-Mathlib algebraic/combinatorial lemmas (`Rank6BigImage.*`, `P102_1D.Stage2Algebra.*`) remain in the library and are excluded from `lean/Challenge.lean`. **Theorem A**, **Theorem D**, **Proposition 9.1**, **Appendix B** (Proposition B.1 and Corollary B.2), and companion-paper **Theorems E–H** are not formalized in this release. Full details stand in [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`lean/formalization.yaml`](lean/formalization.yaml).

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
(cd lean && lake --no-cache comparator --config=comparator.json)
```

## License

Lean 4 formalization companion and repository documentation: Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion and repository documentation (`lean/` and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
