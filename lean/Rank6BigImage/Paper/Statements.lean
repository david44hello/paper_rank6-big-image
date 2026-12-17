-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Rank6BigImage.Defs.Spectra
public import Rank6BigImage.Defs.Groups
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.FieldTheory.Normal.Basic
public import Rank6BigImage.Proofs.C4
public import Rank6BigImage.Proofs.Trace
public import Rank6BigImage.Proofs.Quintic
public import Rank6BigImage.Proofs.Spectra
public import Rank6BigImage.Proofs.Cubic

/-!
# Statements: the algebraic and combinatorial core of
"Irreducibility in rank six and images of compatible systems"

One theorem per formalized claim, named by the paper's numbering. The automorphic and Galois
inputs of the paper (cuspidal automorphic representations, their Galois representations,
L-functions) are not formalized here. Where a claim rests on them, only its algebraic or
combinatorial step is stated, and the paper's own intermediate facts enter as explicit
hypotheses.
-/

public section

namespace Rank6BigImage

open Multiset

/-! ## Section 3. Identities of spectra in low rank -/

/-- Lemma 3.1, its displayed identity: for `P = 1 + B` with `B` a plane of determinant `b`,
`P - b P^∨ = 1 - b`. -/
theorem lemma3_1_identity {M : Type*} [CommGroup M] (B : Multiset M) (hB : card B = 2) :
    vl (1 ::ₘ B) - ch B.prod * vl (dualL (1 ::ₘ B)) = ch 1 - ch B.prod :=
  lemma3_1_identity_proof B hB

/-- Corollary 3.3, its displayed identity: for `P = 1 + B` with `B` ternary of determinant `b`,
`P + b P^∨ - ∧²P = 1 + b`. -/
theorem corollary3_3_identity {M : Type*} [CommGroup M] (B : Multiset M) (hB : card B = 3) :
    vl (1 ::ₘ B) + ch B.prod * vl (dualL (1 ::ₘ B)) - vl (wedge 2 (1 ::ₘ B))
      = ch 1 + ch B.prod :=
  corollary3_3_identity_proof B hB

/-- Proposition 3.2, the two displayed identities before (3.1). Here `R = W + B` with `B` a
plane of determinant `b`, `W^∨ m = W`, `x = b/m`, `D = End R`, `T = End B`,
`S = Sym²R/m`, `S' = m Sym²(R^∨)`, `X = ∧²R/m`, `X' = m ∧²(R^∨)`. -/
theorem prop3_2_identities {M : Type*} [CommGroup M] (W B : Multiset M) (m : M)
    (hB : card B = 2) (hW : vl (dualL W) * ch m = vl W) :
    let R := W + B
    let x := B.prod / m
    let D := vl R * vl (dualL R)
    let T := vl B * vl (dualL B)
    let S := ch m⁻¹ * vl (sym2L R)
    let S' := ch m * vl (sym2L (dualL R))
    let X := ch m⁻¹ * vl (wedge 2 R)
    let X' := ch m * vl (wedge 2 (dualL R))
    (S + X' - D = (ch x - 1) * T + ch x⁻¹ - ch x) ∧
      (S' + X - D = (ch x⁻¹ - 1) * T + ch x - ch x⁻¹) :=
  prop3_2_identities_proof W B m hB hW

/-- Proposition 3.2, identity (3.1):
`x S + x X' + x² S' + x² X - (x + x²) D = (1 - x)(1 - x²)`. -/
theorem prop3_2_eq3_1 {M : Type*} [CommGroup M] (W B : Multiset M) (m : M)
    (hB : card B = 2) (hW : vl (dualL W) * ch m = vl W) :
    let R := W + B
    let x := B.prod / m
    let D := vl R * vl (dualL R)
    let S := ch m⁻¹ * vl (sym2L R)
    let S' := ch m * vl (sym2L (dualL R))
    let X := ch m⁻¹ * vl (wedge 2 R)
    let X' := ch m * vl (wedge 2 (dualL R))
    ch x * S + ch x * X' + ch (x ^ 2) * S' + ch (x ^ 2) * X - (ch x + ch (x ^ 2)) * D
      = (1 - ch x) * (1 - ch (x ^ 2)) :=
  prop3_2_eq3_1_proof W B m hB hW

/-- Proposition 3.2, finiteness: the four dualities `R^∨ m x^j ≃ R`, `j = -1, 1, 2, -2`, give
`x^(nj-2) = 1` on determinants with `nj - 2 ≠ 0` in rank `n ≥ 3`, so `x` has finite order. -/
theorem prop3_2_finite_order {G : Type*} [Group G] (x : G) (n j : ℤ) (hn : 3 ≤ n)
    (hj : j = -1 ∨ j = 1 ∨ j = 2 ∨ j = -2) (hx : x ^ (n * j - 2) = 1) : IsOfFinOrder x :=
  prop3_2_finite_order_proof x n j hn hj hx

/-! ## Section 4. A Hecke root in rank six -/

/-- Proposition 4.1, identity (4.1): for `P = 1 + B` with `B` of rank five and `δ = det B`,
`∧³P = ∧²P + δ ∧²(P^∨) - P - δ P^∨ + 1 + δ`. -/
theorem prop4_1_eq4_1 {M : Type*} [CommGroup M] (B : Multiset M) (hB : card B = 5) :
    vl (wedge 3 (1 ::ₘ B))
      = vl (wedge 2 (1 ::ₘ B)) + ch B.prod * vl (wedge 2 (dualL (1 ::ₘ B)))
        - vl (1 ::ₘ B) - ch B.prod * vl (dualL (1 ::ₘ B)) + ch 1 + ch B.prod :=
  prop4_1_eq4_1_proof B hB

/-! ## Section 8.4. A five-cycle -/

/-- Section 8.4, first paragraph: a field automorphism `g` cycling five of six distinct nonzero
roots and fixing the sixth fixes no product of two, or of three, distinct positions. -/
theorem sec8_4_no_fixed_small_product {K : Type*} [Field K] (r : Fin 6 → K)
    (hr : Function.Injective r) (h0 : ∀ i, r i ≠ 0) (σ : Equiv.Perm (Fin 6))
    (hσ : σ.cycleType = {5}) (g : K ≃+* K) (hg : ∀ i, g (r i) = r (σ i))
    (S : Finset (Fin 6)) (hS : S.card = 2 ∨ S.card = 3) :
    g (∏ i ∈ S, r i) ≠ ∏ i ∈ S, r i :=
  sec8_4_no_fixed_small_product_proof r hr h0 σ hσ g hg S hS

/-- Section 8.4, second paragraph: with such an element, no value `d` preserves the list of
roots under `z ↦ d/z` (no ordinary multiplier at the place). -/
theorem sec8_4_no_multiplier {K : Type*} [Field K] (r : Fin 6 → K)
    (hr : Function.Injective r) (h0 : ∀ i, r i ≠ 0) (σ : Equiv.Perm (Fin 6))
    (hσ : σ.cycleType = {5}) (g : K ≃+* K) (hg : ∀ i, g (r i) = r (σ i)) (d : K)
    (hd : (Finset.univ.val.map fun i => d / r i) = Finset.univ.val.map r) : False :=
  sec8_4_no_multiplier_proof r hr h0 σ hσ g hg d hd

/-- Section 8.4, third and fourth paragraphs: with such an element, there is no nonempty
invariant list of at most three products of two or three distinct positions. -/
theorem sec8_4_no_invariant_list {K : Type*} [Field K] (r : Fin 6 → K)
    (hr : Function.Injective r) (h0 : ∀ i, r i ≠ 0) (σ : Equiv.Perm (Fin 6))
    (hσ : σ.cycleType = {5}) (g : K ≃+* K) (hg : ∀ i, g (r i) = r (σ i))
    (H : Multiset (Finset (Fin 6))) (hne : H ≠ 0) (hcard : card H ≤ 3)
    (hsize : ∀ S ∈ H, S.card = 2 ∨ S.card = 3)
    (hinv : H.map (fun S => g (∏ i ∈ S, r i)) = H.map (fun S => ∏ i ∈ S, r i)) : False :=
  sec8_4_no_invariant_list_proof r hr h0 σ hσ g hg H hne hcard hsize hinv

/-- Section 8.4, last paragraph: a group of permutations of six positions which preserves five
of them and is transitive on those five contains a five-cycle (an irreducible quintic factor). -/
theorem sec8_4_quintic_five_cycle (G : Subgroup (Equiv.Perm (Fin 6))) (T : Finset (Fin 6))
    (hT : T.card = 5) (hstab : ∀ g ∈ G, ∀ a ∈ T, g a ∈ T)
    (htrans : ∀ a ∈ T, ∀ b ∈ T, ∃ g ∈ G, g a = b) :
    ∃ σ ∈ G, σ.cycleType = {5} :=
  sec8_4_quintic_five_cycle_proof G T hT hstab htrans

/-- Section 8.4, last paragraph: in a normal extension `K` of the coefficient field `E`
containing six distinct roots of a sextic `p`, an irreducible quintic factor `q` of `p` over `E`
gives a five-cycle among the permutations of the roots induced by the automorphisms over `E`
("in particular an irreducible factor of degree five suffices"). -/
theorem sec8_4_irreducible_quintic {E K : Type*} [Field E] [Field K] [Algebra E K]
    [Normal E K] (p q : Polynomial E) (hp : p.natDegree = 6) (hq : q.natDegree = 5)
    (hirr : Irreducible q) (hdiv : q ∣ p) (r : Fin 6 → K) (hr : Function.Injective r)
    (hroot : ∀ i, Polynomial.aeval (r i) p = 0) (Γ : Subgroup (K ≃+* K))
    (hΓ : ∀ g : K ≃ₐ[E] K, g.toRingEquiv ∈ Γ) :
    ∃ σ ∈ inducedPerms r Γ, σ.cycleType = {5} :=
  sec8_4_irreducible_quintic_proof p q hp hq hirr hdiv r hr hroot Γ hΓ

/-! ## Section 8.5. A primitive group -/

/-- Section 8.5, first paragraph: a primitive permutation group on six letters is transitive on
unordered pairs. -/
theorem sec8_5_primitive_pair_transitive (G : Subgroup (Equiv.Perm (Fin 6)))
    [MulAction.IsPreprimitive G (Fin 6)] (S T : Finset (Fin 6)) (hS : S.card = 2)
    (hT : T.card = 2) : ∃ g ∈ G, S.map (g : Equiv.Perm (Fin 6)).toEmbedding = T :=
  sec8_5_primitive_pair_transitive_proof G S T hS hT

/-- Section 8.5: a primitive permutation group on six letters contains a five-cycle, so the
five-cycle test of Section 8.4 applies to it. -/
theorem sec8_5_primitive_five_cycle (G : Subgroup (Equiv.Perm (Fin 6)))
    [MulAction.IsPreprimitive G (Fin 6)] : ∃ σ ∈ G, σ.cycleType = {5} :=
  sec8_5_primitive_five_cycle_proof G

/-! ## Theorem C(4) -/

/-- Theorem C(4), the deduction from the root obstruction (Sections 8.4 and 8.5). This is NOT
Theorem C(4) as an automorphic statement: `Reducible` is an arbitrary proposition standing for
"some member is reducible", and the paper's reduction (Sections 2.4, 7.3, 8.3 and C(3)) enters
as the hypothesis `hpaper`: it gives either an ordinary multiplier, whose value `d` at the place
preserves the roots `r` under `z ↦ d/z`, or a nonempty list, invariant under the group `Γ` of
field automorphisms, of at most three products of two or three distinct positions. If the
permutations of the six distinct nonzero roots induced by `Γ` contain a five-cycle, or contain a
primitive group, then `Reducible` fails. -/
theorem theoremC4_given_reduction {K : Type*} [Field K] (r : Fin 6 → K) (hr : Function.Injective r)
    (h0 : ∀ i, r i ≠ 0) (Γ : Subgroup (K ≃+* K))
    (hgrp : (∃ σ ∈ inducedPerms r Γ, σ.cycleType = {5}) ∨
      ∃ G : Subgroup (Equiv.Perm (Fin 6)),
        (G : Set (Equiv.Perm (Fin 6))) ⊆ inducedPerms r Γ ∧ MulAction.IsPreprimitive G (Fin 6))
    (Reducible : Prop)
    (hpaper : Reducible →
      (∃ d : K, (Finset.univ.val.map fun i => d / r i) = Finset.univ.val.map r) ∨
      ∃ H : Multiset (Finset (Fin 6)), H ≠ 0 ∧ card H ≤ 3 ∧
        (∀ S ∈ H, S.card = 2 ∨ S.card = 3) ∧
        ∀ g ∈ Γ, H.map (fun S => g (∏ i ∈ S, r i)) = H.map (fun S => ∏ i ∈ S, r i)) :
    ¬ Reducible :=
  theoremC4_given_reduction_proof r hr h0 Γ hgrp Reducible hpaper

/-! ## Theorem D: adjoint traces of a plane -/

/-- Theorem D, the displayed formula: `tr Ad A = (tr A)² / det A - 1` for an invertible
`2 × 2` matrix. -/
theorem theoremD_adjoint_trace {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K)
    (hA : A.det ≠ 0) : adTrace A = A.trace ^ 2 / A.det - 1 :=
  theoremD_adjoint_trace_proof A hA

/-- Theorem D and Section 10.3: if each of a sequence of elements has degree three over the
field generated by the preceding ones, then after `r` steps the degree is `3^r`. -/
theorem theoremD_tower_degree {F L : Type*} [Field F] [Field L] [Algebra F L] (t : ℕ → L)
    (r : ℕ)
    (h3 : ∀ k < r, (minpoly (IntermediateField.adjoin F (t '' Set.Iio k)) (t k)).natDegree = 3) :
    Module.finrank F (IntermediateField.adjoin F (t '' Set.Iio r)) = 3 ^ r :=
  theoremD_tower_degree_proof t r h3

/-- Theorem D: such a sequence generates a field of infinite degree. -/
theorem theoremD_infinite_degree {F L : Type*} [Field F] [Field L] [Algebra F L] (t : ℕ → L)
    (h3 : ∀ k, (minpoly (IntermediateField.adjoin F (t '' Set.Iio k)) (t k)).natDegree = 3) :
    ¬ FiniteDimensional F (IntermediateField.adjoin F (Set.range t)) :=
  theoremD_infinite_degree_proof t h3

/-- Theorem D and Sections 10.2-10.3, from one cubic test per field to the infinite tower: if
over every finite extension `E` of the starting field inside `L` some element of `S` is a root of
a cubic over `E` with no root in `E`, then elements of `S` can be chosen successively, each of
degree three over the field generated by the preceding ones, and `S` generates a field of infinite
degree. -/
theorem theoremD_from_cubic_tests {F L : Type*} [Field F] [Field L] [Algebra F L] (S : Set L)
    (supply : ∀ E : IntermediateField F L, FiniteDimensional F E →
      ∃ x ∈ S, ∃ p : Polynomial E, p.natDegree = 3 ∧
        (∀ y : E, p.eval y ≠ 0) ∧ Polynomial.aeval x p = 0) :
    (∃ t : ℕ → L, (∀ n, t n ∈ S) ∧
      (∀ n, (minpoly (IntermediateField.adjoin F (t '' Set.Iio n)) (t n)).natDegree = 3) ∧
      (∀ n, Module.finrank F (IntermediateField.adjoin F (t '' Set.Iio n)) = 3 ^ n)) ∧
    ¬ FiniteDimensional F (IntermediateField.adjoin F S) :=
  theoremD_from_cubic_tests_proof S supply

end Rank6BigImage
