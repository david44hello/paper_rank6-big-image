-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Rank6BigImage.Defs.Spectra
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Multiset.Powerset
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Proofs of the identities of spectra (paper, Sections 3 and 4)

Proofs of the rows `lemma3_1_identity`, `corollary3_3_identity`, `prop3_2_identities`,
`prop3_2_eq3_1`, `prop3_2_finite_order` and `prop4_1_eq4_1` of `Rank6BigImage.Paper.Statements`.

Method. `ch` is multiplicative and `vl`, `dualL`, `wedge` have simple recursions on `cons`.
Once a list of fixed length is written out as `b₁ ::ₘ ⋯ ::ₘ 0`, each identity becomes a
polynomial identity in the characters `ch bᵢ` and `ch bᵢ⁻¹`, modulo the relations
`ch bᵢ * ch bᵢ⁻¹ = 1`; `linear_combination` closes it with explicit coefficients.
For Proposition 3.2 the arbitrary self-dual part `W` enters through `vl W`, `vl (∧² W)` and
`vl (W.map (· ^ 2))` and their duals. The hypothesis `W^∨ m = W` is transported to the squares
by the ring endomorphism `ψ²` of `ℤ[M]` (induced by `z ↦ z²`), and to `∧²` by the identity
`2 ∧² s + ψ² s = s²` and the absence of `2`-torsion in `ℤ[M]`.
-/

public section

namespace Rank6BigImage

namespace SpectraAux

open Multiset

/-- A multiset of length `n + 1` is a `cons`. -/
theorem exists_cons_of_card_succ {α : Type*} {s : Multiset α} {n : ℕ} (h : card s = n + 1) :
    ∃ a t, s = a ::ₘ t ∧ card t = n := by
  obtain ⟨a, ha⟩ := card_pos_iff_exists_mem.mp (by omega : 0 < card s)
  obtain ⟨t, rfl⟩ := exists_cons_of_mem ha
  exact ⟨a, t, rfl, by simpa using h⟩

variable {M : Type*} [CommGroup M]

theorem ch_mul (a b : M) : ch (a * b) = ch a * ch b := map_mul (MonoidAlgebra.of ℤ M) a b

theorem ch_one : ch (1 : M) = 1 := map_one (MonoidAlgebra.of ℤ M)

theorem ch_pow (a : M) (n : ℕ) : ch (a ^ n) = ch a ^ n := map_pow (MonoidAlgebra.of ℤ M) a n

theorem ch_mul_inv (a : M) : ch a * ch a⁻¹ = 1 := by
  rw [← ch_mul, mul_inv_cancel, ch_one]

theorem vl_zero : vl (0 : Multiset M) = 0 := by simp [vl]

theorem vl_cons (a : M) (s : Multiset M) : vl (a ::ₘ s) = ch a + vl s := by simp [vl]

theorem vl_add (s t : Multiset M) : vl (s + t) = vl s + vl t := by simp [vl]

theorem dualL_zero : dualL (0 : Multiset M) = 0 := by simp [dualL]

theorem dualL_cons (a : M) (s : Multiset M) : dualL (a ::ₘ s) = a⁻¹ ::ₘ dualL s := by
  simp [dualL]

theorem vl_map_mul (a : M) (s : Multiset M) : vl (s.map (a * ·)) = ch a * vl s := by
  induction s using Multiset.induction_on with
  | empty => simp [vl]
  | cons b s ih => rw [Multiset.map_cons, vl_cons, vl_cons, ih, ch_mul]; ring

theorem wedge_succ_cons (k : ℕ) (a : M) (s : Multiset M) :
    wedge (k + 1) (a ::ₘ s) = wedge (k + 1) s + (wedge k s).map (a * ·) := by
  simp [wedge, Multiset.map_map]

theorem vl_wedge_zero (s : Multiset M) : vl (wedge 0 s) = 1 := by
  simp [wedge, vl, ch_one]

theorem vl_wedge_succ_zero (k : ℕ) : vl (wedge (k + 1) (0 : Multiset M)) = 0 := by
  simp [wedge, vl, powersetCard_zero_right]

theorem vl_wedge_succ_cons (k : ℕ) (a : M) (s : Multiset M) :
    vl (wedge (k + 1) (a ::ₘ s)) = vl (wedge (k + 1) s) + ch a * vl (wedge k s) := by
  rw [wedge_succ_cons, vl_add, vl_map_mul]

theorem vl_wedge_one (s : Multiset M) : vl (wedge 1 s) = vl s := by
  induction s using Multiset.induction_on with
  | empty => rw [vl_wedge_succ_zero, vl_zero]
  | cons a s ih => rw [vl_wedge_succ_cons, ih, vl_wedge_zero, vl_cons]; ring

/-- `2 ∧² s + ψ² s = s²` for the list `s`. -/
theorem two_vl_wedge_two (s : Multiset M) :
    2 * vl (wedge 2 s) + vl (s.map (· ^ 2)) = vl s ^ 2 := by
  induction s using Multiset.induction_on with
  | empty => rw [vl_wedge_succ_zero, Multiset.map_zero, vl_zero]; ring
  | cons a s ih =>
    rw [vl_wedge_succ_cons, vl_wedge_one, Multiset.map_cons, vl_cons, vl_cons, ch_pow]
    linear_combination ih

/-- `ℤ[M]` has no `2`-torsion. -/
theorem eq_of_two_mul_eq {a b : VList M} (h : 2 * a = 2 * b) : a = b := by
  have h' : a + a = b + b := by rw [← two_mul, ← two_mul]; exact h
  refine MonoidAlgebra.coeff_injective (Finsupp.ext fun g => ?_)
  have hg := congrArg (fun z : VList M => z.coeff g) h'
  simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply] at hg
  omega

/-- The hypothesis `W^∨ m = W` transported to squares by `ψ²`. -/
theorem vl_map_sq_of {W : Multiset M} {m : M} (hW : vl (dualL W) * ch m = vl W) :
    vl ((dualL W).map (· ^ 2)) * ch m ^ 2 = vl (W.map (· ^ 2)) := by
  let F : VList M →ₐ[ℤ] VList M :=
    MonoidAlgebra.lift ℤ (VList M) M ((MonoidAlgebra.of ℤ M).comp (powMonoidHom 2))
  have hF : ∀ a : M, F (ch a) = ch (a ^ 2) := fun a => by
    simp only [F, ch, MonoidAlgebra.lift_of, MonoidHom.comp_apply, powMonoidHom_apply]
  have hFv : ∀ s : Multiset M, F (vl s) = vl (s.map (· ^ 2)) := by
    intro s
    induction s using Multiset.induction_on with
    | empty => rw [vl_zero, _root_.map_zero, Multiset.map_zero, vl_zero]
    | cons a s ih => rw [vl_cons, _root_.map_add, hF, ih, Multiset.map_cons, vl_cons]
  have h := congrArg F hW
  rwa [_root_.map_mul, hFv, hFv, hF, ch_pow] at h

/-- The hypothesis `W^∨ m = W` transported to exterior squares. -/
theorem vl_wedge_two_of {W : Multiset M} {m : M} (hW : vl (dualL W) * ch m = vl W) :
    vl (wedge 2 (dualL W)) * ch m ^ 2 = vl (wedge 2 W) := by
  apply eq_of_two_mul_eq
  have hS := vl_map_sq_of hW
  have kW := two_vl_wedge_two W
  have kQ := two_vl_wedge_two (dualL W)
  linear_combination ch m ^ 2 * kQ - kW - hS + (vl (dualL W) * ch m + vl W) * hW

end SpectraAux

open Multiset SpectraAux

/-- Lemma 3.1, its displayed identity. -/
theorem lemma3_1_identity_proof {M : Type*} [CommGroup M] (B : Multiset M) (hB : card B = 2) :
    vl (1 ::ₘ B) - ch B.prod * vl (dualL (1 ::ₘ B)) = ch 1 - ch B.prod := by
  obtain ⟨b1, B1, rfl, hB1⟩ := exists_cons_of_card_succ hB
  obtain ⟨b2, B2, rfl, hB2⟩ := exists_cons_of_card_succ hB1
  obtain rfl := Multiset.card_eq_zero.mp hB2
  simp only [vl_cons, vl_zero, dualL_cons, dualL_zero, Multiset.prod_cons, Multiset.prod_zero,
    ch_mul, ch_one, inv_one]
  linear_combination (-ch b2) * (ch_mul_inv b1) + (-ch b1) * (ch_mul_inv b2)

/-- Corollary 3.3, its displayed identity. -/
theorem corollary3_3_identity_proof {M : Type*} [CommGroup M] (B : Multiset M)
    (hB : card B = 3) :
    vl (1 ::ₘ B) + ch B.prod * vl (dualL (1 ::ₘ B)) - vl (wedge 2 (1 ::ₘ B))
      = ch 1 + ch B.prod := by
  obtain ⟨b1, B1, rfl, hB1⟩ := exists_cons_of_card_succ hB
  obtain ⟨b2, B2, rfl, hB2⟩ := exists_cons_of_card_succ hB1
  obtain ⟨b3, B3, rfl, hB3⟩ := exists_cons_of_card_succ hB2
  obtain rfl := Multiset.card_eq_zero.mp hB3
  simp only [vl_cons, vl_zero, dualL_cons, dualL_zero, vl_wedge_succ_cons, vl_wedge_zero,
    vl_wedge_succ_zero, Multiset.prod_cons, Multiset.prod_zero, ch_mul, ch_one, inv_one]
  linear_combination (ch b2 * ch b3) * (ch_mul_inv b1) + (ch b1 * ch b3) * (ch_mul_inv b2)
    + (ch b1 * ch b2) * (ch_mul_inv b3)

/-- Proposition 3.2, the two displayed identities before (3.1). -/
theorem prop3_2_identities_proof {M : Type*} [CommGroup M] (W B : Multiset M) (m : M)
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
      (S' + X - D = (ch x⁻¹ - 1) * T + ch x - ch x⁻¹) := by
  obtain ⟨b1, B1, rfl, hB1⟩ := exists_cons_of_card_succ hB
  obtain ⟨b2, B2, rfl, hB2⟩ := exists_cons_of_card_succ hB1
  obtain rfl := Multiset.card_eq_zero.mp hB2
  have hS := vl_map_sq_of hW
  have h2W := vl_wedge_two_of hW
  have kQ := two_vl_wedge_two (dualL W)
  have h1 := ch_mul_inv b1
  have h2 := ch_mul_inv b2
  have hm := ch_mul_inv m
  dsimp only
  simp only [sym2L, Multiset.add_cons, add_zero, vl_cons, vl_zero, vl_add, dualL_cons, dualL_zero,
    Multiset.map_cons, vl_wedge_succ_cons, vl_wedge_one, vl_wedge_zero, Multiset.prod_cons,
    Multiset.prod_zero, mul_one, div_eq_mul_inv, mul_inv, inv_inv, ch_mul, ch_pow, zero_add]
  constructor
  · linear_combination (vl (dualL W) - ch m⁻¹ * ch b1 - ch m⁻¹ * ch b2 + ch b1⁻¹ + ch b2⁻¹) * hW
      + (-ch m⁻¹) * hS + (-ch m⁻¹) * h2W + (ch m ^ 2 * ch m⁻¹) * kQ
      + (-ch m⁻¹ * ch b1 * ch b2 - ch m⁻¹ * ch b2 ^ 2) * h1
      + (-ch m⁻¹ * ch b1 ^ 2 - ch m⁻¹ * ch b1 * ch b2) * h2
      + (vl (dualL W) ^ 2 * ch m + vl (dualL W) * ch b1 + vl (dualL W) * ch b2
          - vl (wedge 2 (dualL W)) * ch m) * hm
  · linear_combination (vl (dualL W) - ch m⁻¹ * ch b1 - ch m⁻¹ * ch b2 + ch b1⁻¹ + ch b2⁻¹) * hW
      + (-ch m⁻¹) * h2W + (ch m) * kQ
      + (-ch m * ch b1⁻¹ * ch b2⁻¹ - ch m * ch b2⁻¹ ^ 2) * h1
      + (-ch m * ch b1⁻¹ ^ 2 - ch m * ch b1⁻¹ * ch b2⁻¹) * h2
      + (vl (dualL W) * ch b1 + vl (dualL W) * ch b2 + vl (wedge 2 (dualL W)) * ch m) * hm

/-- Proposition 3.2, identity (3.1). -/
theorem prop3_2_eq3_1_proof {M : Type*} [CommGroup M] (W B : Multiset M) (m : M)
    (hB : card B = 2) (hW : vl (dualL W) * ch m = vl W) :
    let R := W + B
    let x := B.prod / m
    let D := vl R * vl (dualL R)
    let S := ch m⁻¹ * vl (sym2L R)
    let S' := ch m * vl (sym2L (dualL R))
    let X := ch m⁻¹ * vl (wedge 2 R)
    let X' := ch m * vl (wedge 2 (dualL R))
    ch x * S + ch x * X' + ch (x ^ 2) * S' + ch (x ^ 2) * X - (ch x + ch (x ^ 2)) * D
      = (1 - ch x) * (1 - ch (x ^ 2)) := by
  have h := prop3_2_identities_proof W B m hB hW
  dsimp only at h ⊢
  obtain ⟨e1, e2⟩ := h
  have hx := ch_mul_inv (B.prod / m)
  rw [ch_pow]
  linear_combination ch (B.prod / m) * e1 + ch (B.prod / m) ^ 2 * e2
    + (vl B * vl (dualL B) * ch (B.prod / m) + 1 - ch (B.prod / m)) * hx

/-- Proposition 3.2, finiteness of the order of `x`. -/
theorem prop3_2_finite_order_proof {G : Type*} [Group G] (x : G) (n j : ℤ) (hn : 3 ≤ n)
    (hj : j = -1 ∨ j = 1 ∨ j = 2 ∨ j = -2) (hx : x ^ (n * j - 2) = 1) : IsOfFinOrder x := by
  refine isOfFinOrder_iff_zpow_eq_one.mpr ⟨n * j - 2, ?_, hx⟩
  rcases hj with rfl | rfl | rfl | rfl <;> omega

/-- Proposition 4.1, identity (4.1). -/
theorem prop4_1_eq4_1_proof {M : Type*} [CommGroup M] (B : Multiset M) (hB : card B = 5) :
    vl (wedge 3 (1 ::ₘ B))
      = vl (wedge 2 (1 ::ₘ B)) + ch B.prod * vl (wedge 2 (dualL (1 ::ₘ B)))
        - vl (1 ::ₘ B) - ch B.prod * vl (dualL (1 ::ₘ B)) + ch 1 + ch B.prod := by
  obtain ⟨b1, B1, rfl, hB1⟩ := exists_cons_of_card_succ hB
  obtain ⟨b2, B2, rfl, hB2⟩ := exists_cons_of_card_succ hB1
  obtain ⟨b3, B3, rfl, hB3⟩ := exists_cons_of_card_succ hB2
  obtain ⟨b4, B4, rfl, hB4⟩ := exists_cons_of_card_succ hB3
  obtain ⟨b5, B5, rfl, hB5⟩ := exists_cons_of_card_succ hB4
  obtain rfl := Multiset.card_eq_zero.mp hB5
  simp only [vl_cons, vl_zero, dualL_cons, dualL_zero, vl_wedge_succ_cons, vl_wedge_zero,
    vl_wedge_succ_zero, Multiset.prod_cons, Multiset.prod_zero, ch_mul, ch_one, inv_one]
  linear_combination
    (-ch b2 * ch b3 * ch b4 * ch b5 * ch b2⁻¹ - ch b2 * ch b3 * ch b4 * ch b5 * ch b3⁻¹
      - ch b2 * ch b3 * ch b4 * ch b5 * ch b4⁻¹ - ch b2 * ch b3 * ch b4 * ch b5 * ch b5⁻¹)
        * (ch_mul_inv b1)
    + (-ch b1 * ch b3 * ch b4 * ch b5 * ch b3⁻¹ - ch b1 * ch b3 * ch b4 * ch b5 * ch b4⁻¹
      - ch b1 * ch b3 * ch b4 * ch b5 * ch b5⁻¹ - ch b3 * ch b4 * ch b5) * (ch_mul_inv b2)
    + (-ch b1 * ch b2 * ch b4 * ch b5 * ch b4⁻¹ - ch b1 * ch b2 * ch b4 * ch b5 * ch b5⁻¹
      - ch b1 * ch b4 * ch b5 - ch b2 * ch b4 * ch b5) * (ch_mul_inv b3)
    + (-ch b1 * ch b2 * ch b3 * ch b5 * ch b5⁻¹ - ch b1 * ch b2 * ch b5 - ch b1 * ch b3 * ch b5
      - ch b2 * ch b3 * ch b5) * (ch_mul_inv b4)
    + (-ch b1 * ch b2 * ch b3 - ch b1 * ch b2 * ch b4 - ch b1 * ch b3 * ch b4
      - ch b2 * ch b3 * ch b4) * (ch_mul_inv b5)

end Rank6BigImage
