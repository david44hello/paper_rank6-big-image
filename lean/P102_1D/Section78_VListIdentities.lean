-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Rank6BigImage.Proofs.Spectra
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Additional Virtual-List Identities of the paper (§4.1, §7.1, §8.1)

Unconditional pure-Mathlib proofs (completely proved, no custom axioms) extending the v1 `Rank6BigImage`
virtual-list identities to cover:
- §4.1 remark: repeated root `P = 2·1 + U` (`card U = 4`, `δ = det U`):
  `∧³ P - 2 ∧² P + 3 P - δ P^∨ = 4·1 - 2 δ`;
- §7.1, eq. (7.1): parallel triples `R = A + u A` (`card A = 3`, `a = det A`):
  `(1 + u) (a⁻¹ ∧³ R) = (1 + u)(1 + u³) + u² End R`;
- §7.1, eq. (7.2): dual triples `R = A + m A^∨` (`card A = 3`, `a = det A`, `a² = m³`):
  `a⁻¹ ∧³ R + m⁻¹ ∧² R = 2 + 2 (m a⁻¹) R + m⁻¹ Sym² R`;
- §8.1, eq. (8.1): coset trace identity for a plane `A` plus traceless `W` on a quadratic coset.
-/

noncomputable section

open Multiset Rank6BigImage Rank6BigImage.SpectraAux

namespace P102_1D.VListExtra

variable {M : Type*} [CommGroup M]

theorem dualL_add (s t : Multiset M) : dualL (s + t) = dualL s + dualL t := by
  simp [dualL]

theorem dualL_map_mul (u : M) (s : Multiset M) :
    dualL (s.map (u * ·)) = (dualL s).map (u⁻¹ * ·) := by
  simp only [dualL, Multiset.map_map, Function.comp_def]
  congr 1; ext x; rw [mul_inv, mul_comm]

theorem vl_wedge2_add (A B : Multiset M) :
    vl (wedge 2 (A + B)) = vl (wedge 2 A) + vl A * vl B + vl (wedge 2 B) := by
  induction A using Multiset.induction_on with
  | empty => simp [vl_zero, vl_wedge_succ_zero]
  | cons a s ih =>
    rw [cons_add, vl_wedge_succ_cons, vl_wedge_succ_cons, vl_wedge_one, vl_wedge_one,
      vl_add, vl_cons, ih]
    ring

theorem vl_wedge3_add (A B : Multiset M) :
    vl (wedge 3 (A + B)) =
      vl (wedge 3 A) + vl (wedge 2 A) * vl B + vl A * vl (wedge 2 B) + vl (wedge 3 B) := by
  induction A using Multiset.induction_on with
  | empty => simp [vl_zero, vl_wedge_succ_zero]
  | cons a s ih =>
    rw [cons_add, vl_wedge_succ_cons, vl_wedge_succ_cons, vl_wedge_succ_cons,
      vl_wedge_one, vl_wedge2_add, vl_cons, ih]
    ring

theorem vl_wedge_map_mul (k : ℕ) (u : M) (s : Multiset M) :
    vl (wedge k (s.map (u * ·))) = ch u ^ k * vl (wedge k s) := by
  induction k generalizing s with
  | zero => simp [vl_wedge_zero]
  | succ k ih =>
    induction s using Multiset.induction_on with
    | empty => simp [vl_wedge_succ_zero]
    | cons a s ihs =>
      rw [Multiset.map_cons, vl_wedge_succ_cons, vl_wedge_succ_cons, ihs, ih, ch_mul, pow_succ]
      ring

theorem vl_wedge3_card3 (A : Multiset M) (hA : card A = 3) :
    vl (wedge 3 A) = ch A.prod := by
  obtain ⟨x, t₁, rfl, ht₁⟩ := exists_cons_of_card_succ hA
  obtain ⟨y, t₂, rfl, ht₂⟩ := exists_cons_of_card_succ ht₁
  obtain ⟨z, t₃, rfl, ht₃⟩ := exists_cons_of_card_succ ht₂
  rw [card_eq_zero] at ht₃; subst ht₃
  simp only [prod_cons, prod_zero, mul_one, vl_wedge_succ_cons, vl_wedge_zero,
    vl_wedge_succ_zero, ch_mul]
  ring

theorem vl_wedge2_card3 (A : Multiset M) (hA : card A = 3) :
    vl (wedge 2 A) = ch A.prod * vl (dualL A) := by
  obtain ⟨x, t₁, rfl, ht₁⟩ := exists_cons_of_card_succ hA
  obtain ⟨y, t₂, rfl, ht₂⟩ := exists_cons_of_card_succ ht₁
  obtain ⟨z, t₃, rfl, ht₃⟩ := exists_cons_of_card_succ ht₂
  rw [card_eq_zero] at ht₃; subst ht₃
  simp only [prod_cons, prod_zero, mul_one, dualL_cons, dualL_zero,
    vl_wedge_succ_cons, vl_wedge_zero, vl_wedge_succ_zero, vl_cons, vl_zero, ch_mul]
  linear_combination
    (-ch y * ch z) * ch_mul_inv x + (-ch x * ch z) * ch_mul_inv y + (-ch x * ch y) * ch_mul_inv z

theorem vl_sym2_sub_wedge2 (s : Multiset M) :
    vl (sym2L s) = vl (wedge 2 s) + vl (s.map (· ^ 2)) := by
  simp [sym2L, vl_add]

theorem vl_sym2_add_wedge2 (s : Multiset M) :
    vl (sym2L s) + vl (wedge 2 s) = vl s ^ 2 := by
  rw [vl_sym2_sub_wedge2]
  have h := two_vl_wedge_two s
  linear_combination h

/-- The paper, Section 4.1 remark: for `P = 1 ::ₘ 1 ::ₘ U` with `card U = 4` and `δ = U.prod`,
`∧³ P - 2 ∧² P + 3 P - δ P^∨ = 4·1 - 2 δ`. -/
theorem sec4_1_repeated_root (U : Multiset M) (hU : card U = 4) :
    let P := (1 : M) ::ₘ (1 : M) ::ₘ U
    vl (wedge 3 P) - 2 * vl (wedge 2 P) + 3 * vl P - ch U.prod * vl (dualL P)
      = 4 * ch (1 : M) - 2 * ch U.prod := by
  obtain ⟨u₁, t₁, rfl, ht₁⟩ := exists_cons_of_card_succ hU
  obtain ⟨u₂, t₂, rfl, ht₂⟩ := exists_cons_of_card_succ ht₁
  obtain ⟨u₃, t₃, rfl, ht₃⟩ := exists_cons_of_card_succ ht₂
  obtain ⟨u₄, t₄, rfl, ht₄⟩ := exists_cons_of_card_succ ht₃
  rw [card_eq_zero] at ht₄; subst ht₄
  simp only [prod_cons, prod_zero, mul_one, dualL_cons, dualL_zero, inv_one,
    vl_wedge_succ_cons, vl_wedge_zero, vl_wedge_succ_zero,
    vl_cons, vl_zero, ch_mul, ch_one]
  linear_combination
    (-ch u₂ * ch u₃ * ch u₄) * ch_mul_inv u₁ +
    (-ch u₁ * ch u₃ * ch u₄) * ch_mul_inv u₂ +
    (-ch u₁ * ch u₂ * ch u₄) * ch_mul_inv u₃ +
    (-ch u₁ * ch u₂ * ch u₃) * ch_mul_inv u₄

/-- The paper, Section 7.1, eq. (7.1): for parallel triples `R = A + u A` with `card A = 3`
and `a = A.prod`,
`(1 + ch u) * (ch a⁻¹ * vl (wedge 3 R)) = (1 + ch u) * (1 + ch (u ^ 3)) + ch (u ^ 2) * (vl R * vl (dualL R))`. -/
theorem eq7_1_parallel_triples (A : Multiset M) (u : M) (hA : card A = 3) :
    let R := A + A.map (u * ·)
    (1 + ch u) * (ch A.prod⁻¹ * vl (wedge 3 R))
      = (1 + ch u) * (1 + ch (u ^ 3)) + ch (u ^ 2) * (vl R * vl (dualL R)) := by
  dsimp only
  rw [vl_wedge3_add, vl_wedge_map_mul, vl_wedge_map_mul, vl_map_mul,
    vl_wedge3_card3 A hA, vl_wedge2_card3 A hA, vl_add, vl_map_mul,
    dualL_add, dualL_map_mul, vl_add, vl_map_mul, ch_pow, ch_pow]
  have ha := ch_mul_inv A.prod
  have hu := ch_mul_inv u
  linear_combination
    (1 + ch u) * (1 + ch u ^ 3 + (ch u + ch u ^ 2) * (vl A * vl (dualL A))) * ha -
    (1 + ch u) * ch u * (vl A * vl (dualL A)) * hu

/-- The paper, Section 7.1, eq. (7.2): for dual triples `R = A + m A^∨` with `card A = 3`,
`a = A.prod`, and `a ^ 2 = m ^ 3` (which holds when `det B = det A = a`),
`ch a⁻¹ * vl (wedge 3 R) + ch m⁻¹ * vl (wedge 2 R) = 2 + 2 * ch (m * a⁻¹) * vl R + ch m⁻¹ * vl (sym2L R)`. -/
theorem eq7_2_dual_triples (A : Multiset M) (m : M) (hA : card A = 3)
    (hdet : A.prod ^ 2 = m ^ 3) :
    let R := A + (dualL A).map (m * ·)
    ch A.prod⁻¹ * vl (wedge 3 R) + ch m⁻¹ * vl (wedge 2 R)
      = 2 + 2 * ch (m * A.prod⁻¹) * vl R + ch m⁻¹ * vl (sym2L R) := by
  dsimp only
  set B := (dualL A).map (m * ·)
  have hcardD : card (dualL A) = 3 := by simp [dualL, hA]
  have hprodD : (dualL A).prod = A.prod⁻¹ := by
    clear hA hdet hcardD B
    induction A using Multiset.induction_on with
    | empty => simp [dualL]
    | cons x s ih =>
      rw [dualL_cons, Multiset.prod_cons, ih, Multiset.prod_cons, mul_inv, mul_comm]
  have hdualD : dualL (dualL A) = A := by
    simp [dualL, Multiset.map_map]
  have hw3A : vl (wedge 3 A) = ch A.prod := vl_wedge3_card3 A hA
  have hw2A : vl (wedge 2 A) = ch A.prod * vl (dualL A) := vl_wedge2_card3 A hA
  have hw3D : vl (wedge 3 (dualL A)) = ch A.prod⁻¹ := by
    rw [vl_wedge3_card3 (dualL A) hcardD, hprodD]
  have hw2D : vl (wedge 2 (dualL A)) = ch A.prod⁻¹ * vl A := by
    rw [vl_wedge2_card3 (dualL A) hcardD, hprodD, hdualD]
  have hdet_ch : ch A.prod ^ 2 = ch m ^ 3 := by
    have h1 := congrArg ch hdet
    rwa [ch_pow, ch_pow] at h1
  have hsym_eq : vl (sym2L (A + B)) = vl (A + B) ^ 2 - vl (wedge 2 (A + B)) := by
    have h := vl_sym2_add_wedge2 (A + B)
    linear_combination h
  rw [hsym_eq, vl_wedge3_add, vl_wedge2_add, vl_add]
  simp only [B, vl_wedge_map_mul, vl_map_mul, hw3A, hw2A, hw3D, hw2D, ch_mul]
  have ha := ch_mul_inv A.prod
  have hm := ch_mul_inv m
  have ha2 : ch A.prod⁻¹ ^ 2 * ch m ^ 3 = 1 := by
    linear_combination (-ch A.prod⁻¹ ^ 2) * hdet_ch + (ch A.prod * ch A.prod⁻¹ + 1) * ha
  have hm_a : ch m ^ 2 * ch A.prod⁻¹ = ch A.prod * ch m⁻¹ := by
    linear_combination (-ch A.prod⁻¹ * ch m⁻¹) * hdet_ch +
      ch A.prod * ch m⁻¹ * ha - ch m ^ 2 * ch A.prod⁻¹ * hm
  linear_combination
    ha + ha2 +
    ch m * (vl (dualL A) ^ 2) * ha -
    ch m * (vl (dualL A) ^ 2) * hm -
    2 * vl (dualL A) * hm_a +
    2 * ch A.prod⁻¹ * ch m * vl A * hm -
    ch A.prod⁻¹ ^ 2 * ch m ^ 2 * vl A ^ 2 * hm +
    ch m⁻¹ * vl A ^ 2 * ha2

/-- Section 8.1, eq. (8.1) (exact virtual-list identity on the nonidentity coset `η = -1`):
for `R = A + B` where `A` is a plane (`card A = 2`, `a = A.prod`) and `B` is stable under
multiplication by an involution `m1` (`m1⁻¹ = m1`, `B.map (m1 * ·) = B` — e.g. `m1 = -1` for
a block-off-diagonal `4×4` matrix exchanging two planes on the nonidentity coset!), in `ℤ[M]`:
  `vl R * vl (dualL R) + ch m1 * ch A.prod⁻¹ * (vl R * vl R)`
    `= ch m1 * (vl R * vl (dualL R)) + ch A.prod⁻¹ * (vl R * vl R)`.
(Holds WITHOUT requiring `dualL R * ch a = vl R`!) -/
theorem eq8_1_vlist_coset (m1 : M) (hm1_inv : m1⁻¹ = m1)
    (A B : Multiset M) (hA : card A = 2) (hB : B.map (m1 * ·) = B) :
    let R := A + B
    vl R * vl (dualL R) + ch m1 * ch A.prod⁻¹ * (vl R * vl R) =
      ch m1 * (vl R * vl (dualL R)) + ch A.prod⁻¹ * (vl R * vl R) := by
  dsimp only
  have hA_dual : vl (dualL A) = ch A.prod⁻¹ * vl A := by
    obtain ⟨x, t₁, rfl, ht₁⟩ := exists_cons_of_card_succ hA
    obtain ⟨y, t₂, rfl, ht₂⟩ := exists_cons_of_card_succ ht₁
    rw [card_eq_zero] at ht₂; subst ht₂
    simp only [prod_cons, prod_zero, mul_one, mul_inv, dualL_cons, dualL_zero,
      vl_cons, vl_zero, ch_mul]
    linear_combination (-ch y⁻¹) * ch_mul_inv x + (-ch x⁻¹) * ch_mul_inv y
  have hB_fix : ch m1 * vl B = vl B := by
    rw [← vl_map_mul, hB]
  have hBd_fix : ch m1 * vl (dualL B) = vl (dualL B) := by
    have hBd : (dualL B).map (m1 * ·) = dualL B := by
      conv_rhs => rw [← hB]
      rw [dualL_map_mul, hm1_inv]
    rw [← vl_map_mul, hBd]
  rw [vl_add, dualL_add, vl_add, hA_dual]
  linear_combination
    -((vl A + vl B) * (hBd_fix - ch A.prod⁻¹ * hB_fix))

/-- Section 8.1, eq. (8.1) (trace identity on the nonidentity coset):
if `t_R = a₁ + a₂` (`a = a₁ a₂ ≠ 0`, since `tr W = 0`) and `t_dual = a₁⁻¹ + a₂⁻¹`
(since `tr W^∨ = 0`), then `t_dual = t_R / a` and `(1 - η) (t_R * t_dual) = (1 - η) (t_R^2 / a)`. -/
theorem eq8_1_coset_trace_id {K : Type*} [Field K] (a₁ a₂ η : K)
    (h1 : a₁ ≠ 0) (h2 : a₂ ≠ 0) :
    (1 - η) * ((a₁ + a₂) * (a₁⁻¹ + a₂⁻¹)) = (1 - η) * ((a₁ + a₂) ^ 2 / (a₁ * a₂)) := by
  field_simp [h1, h2]
  ring

end P102_1D.VListExtra
