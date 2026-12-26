-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import P102_1D.Perm4AndWeights

@[expose] public section

/-!
# Stage-2 Unconditional Pure-Mathlib Algebraic, Combinatorial, Matrix, and Weight Cores

Every theorem in this file is proved completely unconditionally from Mathlib (complete proofs, no custom
axioms), formalizing the self-contained algebraic, finite-group, torus-weight, polynomial, and
matrix calculations of §§4.2, 4.4, 6.1, 7.2–7.3, 9.1–9.2, 10.2–10.3, and 11.1–11.3 of the paper:
- `isSolvable_perm_fin_le_four`: `S_j` is solvable for `j ≤ 4` (§4.2);
- `so3_det_sub_one_eq_zero`: every `A ∈ SO_3(K)` (`2 ≠ 0`) has eigenvalue `1` (§4.4);
- `s3_transitive_index_le_two_cyclic3`: every transitive `G ≤ S_3` has an index-`≤ 2` cyclic
  order-3 subgroup `G ∩ A_3` (§6.1);
- `sl3_prod_sl3_only_pure_zero_triples`, `plane_plus_four_no_zero_triple_indep`,
  `odd_coroot_no_zero_triple`, `plane_plus_four_indep_odd_no_zero_triple`,
  `sl2_tensor_so3_even_zero_sum`, `sl2_tensor_so3_split_weights` (§§7.2–7.3, 9.1);
- `ratio_mult4_recovery_9_2`: multiplicity-4 ratio recovery of `{z, z⁻¹}` in (9.3) (§9.2);
- `adjoint_cubic_from_sextic_10_1` & `adjoint_cubic_root_of_pair`: explicit coefficients of
  the pair-sum cubic (10.1) and adjoint-trace cubic (10.2) and preservation under field maps (§10.3);
- `skewMat2_properties`: traceless skew-adjoint `Z_b` for both `Sp` and `SO` forms (§10.2);
- `real_sign_formula_11_1`, `imag_quad_eta_parity_11_3`, `eq_one_of_pow_two_three` (§§9.4, 11.1, 11.3).
-/

noncomputable section

open Finset Multiset Polynomial P102_1D.Weights

namespace P102_1D.Stage2Algebra

/-! ### 1. Section 4.2: Solvability of `S_j` for `j ≤ 4` -/

theorem isSolvable_of_comm {G : Type*} [Group G] (hcomm : ∀ a b : G, a * b = b * a) :
    Group.IsSolvable G := by
  let _ : CommGroup G := { mul_comm := hcomm }
  exact inferInstance

theorem isSolvable_perm_fin3 : Group.IsSolvable (Equiv.Perm (Fin 3)) := by
  have : Group.IsSolvable (Equiv.Perm.sign (α := Fin 3)).ker :=
    isSolvable_of_comm fun ⟨a, ha⟩ ⟨b, hb⟩ => Subtype.ext <| by
      have : ∀ x y : Equiv.Perm (Fin 3),
          Equiv.Perm.sign x = 1 → Equiv.Perm.sign y = 1 → x * y = y * x := by decide
      exact this a b ha hb
  have : Group.IsSolvable (Equiv.Perm.sign (α := Fin 3)).range := inferInstance
  exact Group.isSolvable_of_ker_le_range (Equiv.Perm.sign (α := Fin 3)).ker.subtype
    (Equiv.Perm.sign (α := Fin 3)).rangeRestrict
    (fun x hx => ⟨⟨x, by simpa using congrArg Subtype.val hx⟩, rfl⟩)

theorem isSolvable_perm_fin_le_four (j : ℕ) (hj : j ≤ 4) :
    Group.IsSolvable (Equiv.Perm (Fin j)) := by
  have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases hj_cases with rfl | rfl | rfl | rfl | rfl
  · exact isSolvable_of_comm fun a b => Subsingleton.elim _ _
  · exact isSolvable_of_comm fun a b => Subsingleton.elim _ _
  · exact isSolvable_of_comm (by decide)
  · exact isSolvable_perm_fin3
  · have : Group.IsSolvable (Equiv.Perm (Fin 3)) := isSolvable_perm_fin3
    have : Group.IsSolvable pairingHom.ker :=
      isSolvable_of_comm fun ⟨a, ha⟩ ⟨b, hb⟩ => Subtype.ext <| by
        have : ∀ x y : Equiv.Perm (Fin 4),
            pairingHom x = 1 → pairingHom y = 1 → x * y = y * x := by decide
        exact this a b ha hb
    exact Group.isSolvable_of_ker_le_range pairingHom.ker.subtype pairingHom
      (fun x hx => ⟨⟨x, hx⟩, rfl⟩)

/-- Any group embedding into `S_j` (`j ≤ 4`) is solvable (§4.2). -/
theorem isSolvable_of_injective_perm_le_four {G : Type*} [Group G] {j : ℕ} (hj : j ≤ 4)
    (φ : G →* Equiv.Perm (Fin j)) (hinj : Function.Injective φ) : Group.IsSolvable G := by
  have : Group.IsSolvable (Equiv.Perm (Fin j)) := isSolvable_perm_fin_le_four j hj
  have : Group.IsSolvable (⊥ : Subgroup G) := isSolvable_of_comm fun a b => Subsingleton.elim _ _
  exact Group.isSolvable_of_ker_le_range (⊥ : Subgroup G).subtype φ
    (fun x hx => ⟨1, (hinj (hx.trans φ.map_one.symm)).symm⟩)

/-! ### 2. Section 4.4: Every Matrix in `SO_3` Has Eigenvalue `1` -/

/-- The paper, Section 4.4: every `A ∈ SO_3(K)` (`Aᵀ A = 1`, `det A = 1`, `char K ≠ 2`)
satisfies `det (A - 1) = 0`, i.e., `1` is an eigenvalue of `A`. -/
theorem so3_det_sub_one_eq_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (A : Matrix (Fin 3) (Fin 3) K) (horth : A.transpose * A = 1) (hdet : A.det = 1) :
    (A - 1).det = 0 := by
  have h1 : (A - 1).det = -(A - 1).det := by
    calc (A - 1).det = (A - 1).transpose.det := (Matrix.det_transpose (A - 1)).symm
      _ = (A.transpose - 1).det := by simp
      _ = (A.transpose * (1 - A)).det := by
          congr 1; rw [Matrix.mul_sub, Matrix.mul_one, horth]
      _ = A.transpose.det * (1 - A).det := Matrix.det_mul A.transpose (1 - A)
      _ = (1 - A).det := by rw [Matrix.det_transpose, hdet, one_mul]
      _ = (-(A - 1)).det := by congr 1; abel
      _ = (-1 : K) ^ Fintype.card (Fin 3) * (A - 1).det := Matrix.det_neg (A - 1)
      _ = -(A - 1).det := by norm_num
  have h2d : (2 : K) * (A - 1).det = 0 := by
    calc (2 : K) * (A - 1).det = (A - 1).det + (A - 1).det := two_mul _
      _ = (A - 1).det + -(A - 1).det := by conv_rhs => rw [← h1]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2d).resolve_left h2

/-! ### 3. Section 6.1: Transitive Subgroups of `S_3` Have an Index-`≤ 2` Cyclic-3 Subgroup -/

/-- The paper, Section 6.1 (3-block case): any transitive subgroup `G ≤ S_3` has
`H = G ⊓ A_3` of index `≤ 2` in `G` which is cyclic of order `3` and transitive on `Fin 3`. -/
theorem s3_transitive_index_le_two_cyclic3 (G : Subgroup (Equiv.Perm (Fin 3)))
    (htrans : ∀ a b : Fin 3, ∃ g ∈ G, g a = b) :
    let H := G ⊓ alternatingGroup (Fin 3)
    H.relIndex G ≤ 2 ∧
    (∃ g₀ ∈ H, g₀ ≠ 1 ∧ g₀ ^ 3 = 1 ∧ ∀ x ∈ H, x = 1 ∨ x = g₀ ∨ x = g₀ ^ 2) ∧
    (∀ a b : Fin 3, ∃ h ∈ H, h a = b) := by
  classical
  dsimp only
  set H := G ⊓ alternatingGroup (Fin 3)
  have h3_in_G : ∃ g₀ ∈ G, g₀ ≠ 1 ∧ g₀ ^ 3 = 1 := by
    by_contra hno3
    push Not at hno3
    have hno3' : ∀ x ∈ G, ¬ (x ≠ 1 ∧ x ^ 3 = 1) := fun x hx ⟨h1, h3⟩ => hno3 x hx h1 h3
    obtain ⟨k, hk⟩ := s3_no_three_cycle_fixes_point G hno3'
    obtain ⟨g, hgG, hgk⟩ := htrans k (k + 1)
    have hfix := hk g hgG
    rw [hgk] at hfix
    fin_cases k <;> simp at hfix
  obtain ⟨g₀, hg₀G, hg₀ne, hg₀3⟩ := h3_in_G
  have hg₀_sign : Equiv.Perm.sign g₀ = 1 := by
    have : ∀ x : Equiv.Perm (Fin 3), x ≠ 1 → x ^ 3 = 1 → Equiv.Perm.sign x = 1 := by decide
    exact this g₀ hg₀ne hg₀3
  have hg₀H : g₀ ∈ H := ⟨hg₀G, Equiv.Perm.mem_alternatingGroup.mpr hg₀_sign⟩
  have hA3_elems : ∀ x : Equiv.Perm (Fin 3), Equiv.Perm.sign x = 1 →
      x = 1 ∨ x = g₀ ∨ x = g₀ ^ 2 := by
    have : ∀ g : Equiv.Perm (Fin 3), g ≠ 1 → g ^ 3 = 1 →
        ∀ x : Equiv.Perm (Fin 3), Equiv.Perm.sign x = 1 → x = 1 ∨ x = g ∨ x = g ^ 2 := by decide
    exact this g₀ hg₀ne hg₀3
  have hrel : H.relIndex G ≤ 2 := by
    let φ : G →* ℤˣ := Equiv.Perm.sign.comp G.subtype
    have hker : φ.ker = H.subgroupOf G := by
      ext ⟨g, hg⟩
      simp [φ, H, Subgroup.mem_subgroupOf, Equiv.Perm.mem_alternatingGroup]
    have hcard_eq : Nat.card (G ⧸ H.subgroupOf G) = Nat.card φ.range := by
      rw [← hker]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
    change Nat.card (G ⧸ H.subgroupOf G) ≤ 2
    rw [hcard_eq]
    have hle : Nat.card φ.range ≤ Nat.card ℤˣ :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have h2 : Nat.card ℤˣ = 2 := by
      rw [Nat.card_eq_fintype_card]; decide
    omega
  refine ⟨hrel, ⟨g₀, hg₀H, hg₀ne, hg₀3, fun x hx =>
    hA3_elems x (Equiv.Perm.mem_alternatingGroup.mp hx.2)⟩, fun a b => ?_⟩
  have htrans3 : ∀ g : Equiv.Perm (Fin 3), g ≠ 1 → g ^ 3 = 1 →
      ∀ a b : Fin 3, (1 : Equiv.Perm (Fin 3)) a = b ∨ g a = b ∨ (g ^ 2) a = b := by decide
  rcases htrans3 g₀ hg₀ne hg₀3 a b with h1 | h2 | h3
  · exact ⟨1, H.one_mem, h1⟩
  · exact ⟨g₀, hg₀H, h2⟩
  · exact ⟨g₀ ^ 2, H.pow_mem hg₀H 2, h3⟩

/-! ### 4. Sections 7.2–7.3 & 9.1: Additional Pure-Mathlib Torus-Weight Exclusions -/

/-- The paper, Section 7.3: in `SL_3 × SL_3` (two independent triples `{u_j}` and `{v_j}` with
`∑ u_j = 0` and `∑ v_j = 0`), the ONLY 3-element zero-sum subsets are the two pure triples. -/
theorem sl3_prod_sl3_only_pure_zero_triples (S : Finset (Fin 2 × Fin 3)) (hcard : S.card = 3)
    (hzero : ∀ u v : Fin 3 → ℚ, (∑ j : Fin 3, u j) = 0 → (∑ j : Fin 3, v j) = 0 →
      (∑ p ∈ S, if p.1 = 0 then u p.2 else v p.2) = 0) :
    S = Finset.univ.filter (fun p => p.1 = 0) ∨ S = Finset.univ.filter (fun p => p.1 = 1) := by
  refine sl3_dual_only_pure_zero_triples S hcard fun u hu => ?_
  have hneg : (∑ j : Fin 3, -u j) = 0 := by rw [Finset.sum_neg_distrib, hu, neg_zero]
  exact hzero u (fun j => -u j) hu hneg

/-- The paper, Section 7.2 (`2 + 4` propagation exclusion, `SL_4` case). -/
theorem plane_plus_four_no_zero_triple_indep (S : Finset (Fin 2 ⊕ Fin 4)) (hcard : S.card = 3)
    (hzero_x : (∑ p ∈ S, match p with | Sum.inl i => if i = 0 then (1 : ℚ) else -1 | Sum.inr _ => 0) = 0)
    (hzero_4 : ∀ w : Fin 4 → ℚ, (∑ j : Fin 4, w j) = 0 →
      (∑ p ∈ S, match p with | Sum.inl _ => 0 | Sum.inr j => w j) = 0) : False := by
  have hplane_even : (Sum.inl (0 : Fin 2) ∈ S ↔ Sum.inl (1 : Fin 2) ∈ S) := by
    have hval : (∑ p ∈ S, match p with | Sum.inl i => if i = 0 then (1 : ℚ) else -1 | Sum.inr _ => 0) =
        (if Sum.inl (0 : Fin 2) ∈ S then (1 : ℚ) else 0) -
        (if Sum.inl (1 : Fin 2) ∈ S then (1 : ℚ) else 0) := by
      have h1 : (∑ p ∈ S, match p with | Sum.inl i => if i = 0 then (1 : ℚ) else -1 | Sum.inr _ => 0) =
          ∑ p : Fin 2 ⊕ Fin 4, if p ∈ S then
            (match p with | Sum.inl i => if i = 0 then (1 : ℚ) else -1 | Sum.inr _ => 0) else 0 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [h1, Fintype.sum_sum_type, Fin.sum_univ_two]
      simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_self,
        Finset.sum_const_zero, add_zero]
      split_ifs <;> ring
    rw [hval] at hzero_x
    by_cases h0 : Sum.inl (0 : Fin 2) ∈ S <;> by_cases h1 : Sum.inl (1 : Fin 2) ∈ S <;> simp_all
  have hall_eq : ∀ j₁ j₂ : Fin 4, Sum.inr j₁ ∈ S ↔ Sum.inr j₂ ∈ S := by
    intro j₁ j₂
    by_cases h12 : j₁ = j₂
    · rw [h12]
    · let w : Fin 4 → ℚ := fun t => if t = j₁ then 1 else if t = j₂ then -1 else 0
      have hsw : (∑ t : Fin 4, w t) = 0 := by
        fin_cases j₁ <;> fin_cases j₂ <;> simp_all [w, Fin.sum_univ_four]
      have hz := hzero_4 w hsw
      have hval : (∑ p ∈ S, match p with | Sum.inl _ => 0 | Sum.inr t => w t) =
          (if Sum.inr j₁ ∈ S then (1 : ℚ) else 0) - (if Sum.inr j₂ ∈ S then (1 : ℚ) else 0) := by
        have hpart : ∀ p : Fin 2 ⊕ Fin 4,
            (match p with | Sum.inl _ => (0 : ℚ) | Sum.inr t => w t) =
            (if p = Sum.inr j₁ then (1 : ℚ) else 0) - (if p = Sum.inr j₂ then (1 : ℚ) else 0) := by
          intro p
          cases p with
          | inl _ => simp
          | inr t =>
            by_cases h1 : t = j₁ <;> by_cases h2 : t = j₂ <;> simp_all [w]
        simp_rw [hpart, Finset.sum_sub_distrib, Finset.sum_ite_eq']
      rw [hval] at hz
      by_cases a : Sum.inr j₁ ∈ S <;> by_cases b : Sum.inr j₂ ∈ S <;> simp_all
  have hfin : ∀ S : Finset (Fin 2 ⊕ Fin 4),
      (Sum.inl 0 ∈ S ↔ Sum.inl 1 ∈ S) →
      (∀ j₁ j₂ : Fin 4, Sum.inr j₁ ∈ S ↔ Sum.inr j₂ ∈ S) → S.card ≠ 3 := by decide
  exact hfin S hplane_even hall_eq hcard

/-- Parity exclusion (§7.2 & §9.1): if a coroot assigns an ODD integer to every element of `S`,
then `S` cannot have cardinality `3` and sum `0`. -/
theorem odd_coroot_no_zero_triple {ι : Type*} [DecidableEq ι] (S : Finset ι) (hcard : S.card = 3)
    (w : ι → ℤ) (hodd : ∀ i ∈ S, Odd (w i)) (hzero : (∑ i ∈ S, w i) = 0) : False := by
  have hmod : (∑ i ∈ S, w i) % 2 = (S.card : ℤ) % 2 := by
    have : ∀ T : Finset ι, (∀ i ∈ T, Odd (w i)) → (∑ i ∈ T, w i) % 2 = (T.card : ℤ) % 2 := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hT
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
        have ha_odd : w a % 2 = 1 := Int.odd_iff.mp (hT a (Finset.mem_insert_self a s))
        have hs_eq := ih (fun i hi => hT i (Finset.mem_insert_of_mem hi))
        push_cast
        omega
    exact this S hodd
  rw [hzero, hcard] at hmod
  omega

/-- General parity exclusion for independent `plane ⊕ four` where the 4-block has any coroot
with all 4 weights odd (covers `Sp_4`, `Sym³ SL_2`, `SL_2 ⊗ SL_2` independent of the plane!). -/
theorem plane_plus_four_indep_odd_no_zero_triple (S : Finset (Fin 2 ⊕ Fin 4)) (hcard : S.card = 3)
    (hzero_x : (∑ p ∈ S, match p with | Sum.inl i => if i = 0 then (1 : ℤ) else -1 | Sum.inr _ => 0) = 0)
    (w4 : Fin 4 → ℤ) (hodd4 : ∀ j : Fin 4, Odd (w4 j))
    (hzero_4 : (∑ p ∈ S, match p with | Sum.inl _ => (0 : ℤ) | Sum.inr j => w4 j) = 0) : False := by
  let w_tot : Fin 2 ⊕ Fin 4 → ℤ := fun p =>
    match p with
    | Sum.inl i => if i = 0 then 1 else -1
    | Sum.inr j => w4 j
  have hodd_tot : ∀ p ∈ S, Odd (w_tot p) := by
    intro p _
    cases p with
    | inl i =>
      fin_cases i
      · exact ⟨0, by simp [w_tot]⟩
      · exact ⟨-1, by simp [w_tot]⟩
    | inr j => exact hodd4 j
  have hsum_tot : (∑ p ∈ S, w_tot p) = 0 := by
    have hsplit : ∀ p : Fin 2 ⊕ Fin 4, w_tot p =
        (match p with | Sum.inl i => if i = 0 then (1 : ℤ) else -1 | Sum.inr _ => 0) +
        (match p with | Sum.inl _ => (0 : ℤ) | Sum.inr j => w4 j) := by
      intro p; cases p <;> simp [w_tot]
    simp_rw [hsplit, Finset.sum_add_distrib, hzero_x, hzero_4, add_zero]
  exact odd_coroot_no_zero_triple S hcard w_tot hodd_tot hsum_tot

/-- The paper, Section 9.1: on the `SL_2 ⊗ SO_3` weights `±x, ±(x+y), ±(x-y)`, every zero-sum
subset has even cardinality (test at `x = 1, y = 0`), so no 3-element subset has zero sum. -/
theorem sl2_tensor_so3_even_zero_sum (S : Finset (Fin 2 × Fin 3))
    (hzero : ∀ x y : ℤ, (∑ p ∈ S, (if p.1 = 0 then 1 else -1) *
      (x + (if p.2 = 0 then 0 else if p.2 = 1 then y else -y))) = 0) :
    Even S.card := by
  have hz := hzero 1 0
  have hmod : (∑ p ∈ S, (if p.1 = 0 then (1 : ℤ) else -1) *
      (1 + (if p.2 = 0 then 0 else if p.2 = 1 then (0 : ℤ) else -0))) % 2 = (S.card : ℤ) % 2 := by
    have : ∀ T : Finset (Fin 2 × Fin 3),
        (∑ p ∈ T, (if p.1 = 0 then (1 : ℤ) else -1) *
          (1 + (if p.2 = 0 then 0 else if p.2 = 1 then (0 : ℤ) else -0))) % 2 = (T.card : ℤ) % 2 := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
        have ha1 : ((if a.1 = 0 then (1 : ℤ) else -1) *
            (1 + (if a.2 = 0 then 0 else if a.2 = 1 then (0 : ℤ) else -0))) % 2 = 1 := by
          rcases a with ⟨r, j⟩; fin_cases r <;> fin_cases j <;> decide
        push_cast
        omega
    exact this S
  rw [hz] at hmod
  exact Nat.even_iff.mpr (by omega)

/-- The paper, Section 9.1 (convex hull / midpoint identification):
In the weight multiset `W = {(1,0), (-1,0), (1,1), (-1,-1), (1,-1), (-1,1)}` of `SL_2 ⊗ SO_3`,
if `{u, -u}` is removed and the remaining 4 weights form `{u+v, u-v, -u+v, -u-v}`,
then `u = (1, 0)` or `u = (-1, 0)` (the plane block MUST have weights `±x`!). -/
theorem sl2_tensor_so3_split_weights (u v : ℤ × ℤ)
    (hmult : ({u, -u, u + v, u - v, -u + v, -u - v} : Multiset (ℤ × ℤ)) =
      {(1, 0), (-1, 0), (1, 1), (-1, -1), (1, -1), (-1, 1)}) :
    u = (1, 0) ∨ u = (-1, 0) := by
  have hu_mem : u ∈ ({(1, 0), (-1, 0), (1, 1), (-1, -1), (1, -1), (-1, 1)} : Multiset (ℤ × ℤ)) := by
    rw [← hmult]; simp
  have hv_mem : u + v ∈ ({(1, 0), (-1, 0), (1, 1), (-1, -1), (1, -1), (-1, 1)} : Multiset (ℤ × ℤ)) := by
    rw [← hmult]; simp
  have hv2_mem : u - v ∈ ({(1, 0), (-1, 0), (1, 1), (-1, -1), (1, -1), (-1, 1)} : Multiset (ℤ × ℤ)) := by
    rw [← hmult]; simp
  rcases u with ⟨ux, uy⟩
  rcases v with ⟨vx, vy⟩
  have h1 : (ux, uy) = (1, 0) ∨ (ux, uy) = (-1, 0) ∨ (ux, uy) = (1, 1) ∨
      (ux, uy) = (-1, -1) ∨ (ux, uy) = (1, -1) ∨ (ux, uy) = (-1, 1) := by
    simpa [Multiset.mem_cons, Multiset.mem_singleton] using hu_mem
  have h2 : (ux + vx, uy + vy) = (1, 0) ∨ (ux + vx, uy + vy) = (-1, 0) ∨
      (ux + vx, uy + vy) = (1, 1) ∨ (ux + vx, uy + vy) = (-1, -1) ∨
      (ux + vx, uy + vy) = (1, -1) ∨ (ux + vx, uy + vy) = (-1, 1) := by
    simpa [Multiset.mem_cons, Multiset.mem_singleton] using hv_mem
  have h3 : (ux - vx, uy - vy) = (1, 0) ∨ (ux - vx, uy - vy) = (-1, 0) ∨
      (ux - vx, uy - vy) = (1, 1) ∨ (ux - vx, uy - vy) = (-1, -1) ∨
      (ux - vx, uy - vy) = (1, -1) ∨ (ux - vx, uy - vy) = (-1, 1) := by
    simpa [Multiset.mem_cons, Multiset.mem_singleton] using hv2_mem
  have hv_ne0 : (vx, vy) ≠ (0, 0) := by
    intro hv0
    have hvx : vx = 0 := congrArg Prod.fst hv0
    have hvy : vy = 0 := congrArg Prod.snd hv0
    subst hvx; subst hvy
    have hcnt := congrArg (Multiset.count (ux, uy)) hmult
    have hge : 2 ≤ Multiset.count (ux, uy)
        ({(ux, uy), -(ux, uy), (ux, uy) + (0, 0), (ux, uy) - (0, 0),
          -(ux, uy) + (0, 0), -(ux, uy) - (0, 0)} : Multiset (ℤ × ℤ)) := by
      have h0 : (0, 0) = (0 : ℤ × ℤ) := rfl
      rw [h0, add_zero, sub_zero]
      simp only [Multiset.insert_eq_cons, Multiset.count_cons_self]
      have : 1 ≤ Multiset.count (ux, uy)
          (-(ux, uy) ::ₘ (ux, uy) ::ₘ (ux, uy) ::ₘ (-(ux, uy) + 0) ::ₘ {-(ux, uy) - 0}) :=
        Multiset.count_pos.mpr (by simp)
      omega
    rw [hcnt] at hge
    rcases h1 with h | h | h | h | h | h <;> rw [h] at hge <;>
      revert hge <;> decide
  rcases h1 with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  all_goals
    exfalso
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    rcases h2 with h2' | h2' | h2' | h2' | h2' | h2' <;>
      rcases Prod.mk.inj h2' with ⟨h2x, h2y⟩ <;>
      rcases h3 with h3' | h3' | h3' | h3' | h3' | h3' <;>
      rcases Prod.mk.inj h3' with ⟨h3x, h3y⟩ <;>
      first
      | omega
      | (apply hv_ne0; ext <;> omega)

/-! ### 5. Section 9.2: Multiplicity-4 Ratio Recovery for (9.3) -/

/-- The 6 roots `(a, a z, a/z, b, b z, b/z)` of eq. (9.3) in `SL_2 ⊗ SO_3` or `A ⊗ (1 ⊕ B)`. -/
def roots93 {K : Type*} [Field K] (a b z : K) : Fin 6 → K
  | 0 => a
  | 1 => a * z
  | 2 => a / z
  | 3 => b
  | 4 => b * z
  | 5 => b / z

/-- Genericity condition of §9.2: the 5 ratios `{1, z, z⁻¹, z², z⁻²}` and the 10 cross-ratios
`{(a/b) z^k, (b/a) z^k : k ∈ {-2, -1, 0, 1, 2}}` are pairwise distinct. -/
def IsGeneric93 {K : Type*} [Field K] (a b z : K) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ z ≠ 0 ∧
  z ≠ 1 ∧ z ^ 2 ≠ 1 ∧ z ^ 3 ≠ 1 ∧ z ^ 4 ≠ 1 ∧
  (∀ k : ℤ, -4 ≤ k → k ≤ 4 → a / b ≠ z ^ k) ∧
  (∀ k : ℤ, -4 ≤ k → k ≤ 4 → (a / b) ^ 2 ≠ z ^ k)

/-- The paper, Section 9.2: for generic `(a, b, z)` in (9.3), the ordered pairs `(i, j) : Fin 6 × Fin 6`
with ratio `r i / r j = w` (`w ≠ 1`) have cardinality `4` if and only if `w = z` or `w = z⁻¹`! -/
theorem ratio_mult4_recovery_9_2 {K : Type*} [Field K] [DecidableEq K]
    {a b z : K} (hgen : IsGeneric93 a b z) (w : K) (_hw1 : w ≠ 1) :
    (Finset.univ.filter fun p : Fin 6 × Fin 6 => roots93 a b z p.1 / roots93 a b z p.2 = w).card = 4 ↔
      w = z ∨ w = z⁻¹ := by
  obtain ⟨ha, hb, hz, hz1, hz2, hz3, hz4, hab, hab2⟩ := hgen
  have hz_pow_ne : ∀ m n : ℤ, -2 ≤ m → m ≤ 2 → -2 ≤ n → n ≤ 2 → m ≠ n → z ^ m ≠ z ^ n := by
    intro m n hm1 hm2 hn1 hn2 hmn heq
    have hdiv : z ^ (m - n) = 1 := by rw [zpow_sub₀ hz, heq, div_self (zpow_ne_zero n hz)]
    have hne0 : m - n ≠ 0 := sub_ne_zero.mpr hmn
    have hcases : m - n = 1 ∨ m - n = 2 ∨ m - n = 3 ∨ m - n = 4 ∨
        m - n = -1 ∨ m - n = -2 ∨ m - n = -3 ∨ m - n = -4 := by omega
    rcases hcases with h | h | h | h | h | h | h | h <;> rw [h] at hdiv
    · exact hz1 (by simpa using hdiv)
    · exact hz2 (by simpa using hdiv)
    · exact hz3 (by simpa using hdiv)
    · exact hz4 (by simpa using hdiv)
    · exact hz1 (by simpa [zpow_neg, inv_eq_one] using hdiv)
    · exact hz2 (by simpa [zpow_neg, inv_eq_one] using hdiv)
    · exact hz3 (by simpa [zpow_neg, inv_eq_one] using hdiv)
    · exact hz4 (by simpa [zpow_neg, inv_eq_one] using hdiv)
  let sgn : Fin 6 → Fin 6 → ℤ := fun i j =>
    (if i.val < 3 then 1 else 0) - (if j.val < 3 then 1 else 0)
  let exp : Fin 6 → Fin 6 → ℤ := fun i j =>
    (match i.val % 3 with | 0 => 0 | 1 => 1 | _ => -1) -
    (match j.val % 3 with | 0 => 0 | 1 => 1 | _ => -1)
  have hratio : ∀ i j : Fin 6,
      roots93 a b z i / roots93 a b z j = (a / b) ^ (sgn i j) * z ^ (exp i j) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [roots93, sgn, exp, zpow_neg, ha, hb, hz] <;>
      try field_simp [ha, hb, hz]
  have hinj : ∀ (s₁ k₁ s₂ k₂ : ℤ), -1 ≤ s₁ → s₁ ≤ 1 → -1 ≤ s₂ → s₂ ≤ 1 →
      -2 ≤ k₁ → k₁ ≤ 2 → -2 ≤ k₂ → k₂ ≤ 2 →
      (a / b) ^ s₁ * z ^ k₁ = (a / b) ^ s₂ * z ^ k₂ → s₁ = s₂ ∧ k₁ = k₂ := by
    intro s₁ k₁ s₂ k₂ hs1a hs1b hs2a hs2b hk1a hk1b hk2a hk2b heq
    have hab_ne : a / b ≠ 0 := div_ne_zero ha hb
    have hstep : (a / b) ^ (s₁ - s₂) = z ^ (k₂ - k₁) := by
      have h1 : (a / b) ^ s₁ / (a / b) ^ s₂ = z ^ k₂ / z ^ k₁ := by
        rw [div_eq_div_iff (zpow_ne_zero s₂ hab_ne) (zpow_ne_zero k₁ hz)]
        calc (a / b) ^ s₁ * z ^ k₁ = (a / b) ^ s₂ * z ^ k₂ := heq
          _ = z ^ k₂ * (a / b) ^ s₂ := mul_comm _ _
      rwa [← zpow_sub₀ hab_ne, ← zpow_sub₀ hz] at h1
    have hs_cases : s₁ - s₂ = 0 ∨ s₁ - s₂ = 1 ∨ s₁ - s₂ = -1 ∨ s₁ - s₂ = 2 ∨ s₁ - s₂ = -2 := by omega
    rcases hs_cases with hs0 | hs1 | hsm1 | hs2 | hsm2
    · have hss : s₁ = s₂ := by omega
      subst hss
      simp only [sub_self, zpow_zero] at hstep
      by_contra hkne
      have hkne' : k₂ ≠ k₁ := fun h => hkne ⟨rfl, h.symm⟩
      exact hz_pow_ne k₂ k₁ hk2a hk2b hk1a hk1b hkne' (by
        rw [← div_eq_one_iff_eq (zpow_ne_zero k₁ hz), ← zpow_sub₀ hz]
        exact hstep.symm)
    · rw [hs1, zpow_one] at hstep
      exact absurd hstep (hab (k₂ - k₁) (by omega) (by omega))
    · rw [hsm1, zpow_neg_one] at hstep
      have : a / b = z ^ (k₁ - k₂) := by
        rw [← inv_inv (a / b), hstep, ← zpow_neg]; congr 1; omega
      exact absurd this (hab (k₁ - k₂) (by omega) (by omega))
    · rw [hs2, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast] at hstep
      exact absurd hstep (hab2 (k₂ - k₁) (by omega) (by omega))
    · rw [hsm2] at hstep
      have : (a / b) ^ 2 = z ^ (k₁ - k₂) := by
        have h1 : ((a / b) ^ (2 : ℕ))⁻¹ = z ^ (k₂ - k₁) := by
          simpa [zpow_neg, zpow_natCast] using hstep
        rw [← inv_inv ((a / b) ^ 2), h1, ← zpow_neg]; congr 1; omega
      exact absurd this (hab2 (k₁ - k₂) (by omega) (by omega))
  have hcount_pair : ∀ (s₀ k₀ : ℤ), -1 ≤ s₀ → s₀ ≤ 1 → -2 ≤ k₀ → k₀ ≤ 2 →
      (Finset.univ.filter fun p : Fin 6 × Fin 6 =>
        roots93 a b z p.1 / roots93 a b z p.2 = (a / b) ^ s₀ * z ^ k₀) =
      (Finset.univ.filter fun p : Fin 6 × Fin 6 => sgn p.1 p.2 = s₀ ∧ exp p.1 p.2 = k₀) := by
    intro s₀ k₀ hs0a hs0b hk0a hk0b
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hratio]
    constructor
    · intro h
      have hsb : -1 ≤ sgn i j ∧ sgn i j ≤ 1 := by fin_cases i <;> fin_cases j <;> decide
      have hkb : -2 ≤ exp i j ∧ exp i j ≤ 2 := by fin_cases i <;> fin_cases j <;> decide
      exact hinj (sgn i j) (exp i j) s₀ k₀ hsb.1 hsb.2 hs0a hs0b hkb.1 hkb.2 hk0a hk0b h
    · rintro ⟨rfl, rfl⟩; rfl
  constructor
  · intro hcard4
    have hne : (Finset.univ.filter fun p : Fin 6 × Fin 6 =>
        roots93 a b z p.1 / roots93 a b z p.2 = w).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨⟨i₀, j₀⟩, hp₀⟩ := hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₀
    have hw_eq : w = (a / b) ^ (sgn i₀ j₀) * z ^ (exp i₀ j₀) := by rw [← hp₀, hratio]
    have hsb : -1 ≤ sgn i₀ j₀ ∧ sgn i₀ j₀ ≤ 1 := by fin_cases i₀ <;> fin_cases j₀ <;> decide
    have hkb : -2 ≤ exp i₀ j₀ ∧ exp i₀ j₀ ≤ 2 := by fin_cases i₀ <;> fin_cases j₀ <;> decide
    rw [hw_eq, hcount_pair (sgn i₀ j₀) (exp i₀ j₀) hsb.1 hsb.2 hkb.1 hkb.2] at hcard4
    have hfin : ∀ i₀ j₀ : Fin 6,
        (Finset.univ.filter fun p : Fin 6 × Fin 6 =>
          sgn p.1 p.2 = sgn i₀ j₀ ∧ exp p.1 p.2 = exp i₀ j₀).card = 4 →
        (sgn i₀ j₀ = 0 ∧ exp i₀ j₀ = 1) ∨ (sgn i₀ j₀ = 0 ∧ exp i₀ j₀ = -1) := by decide
    rcases hfin i₀ j₀ hcard4 with ⟨hs0, hk1⟩ | ⟨hs0, hkm1⟩
    · left; rw [hw_eq, hs0, hk1]; simp
    · right; rw [hw_eq, hs0, hkm1]; simp
  · rintro (hw | hw)
    · rw [hw]
      have h1 : z = (a / b) ^ (0 : ℤ) * z ^ (1 : ℤ) := by simp
      have h2 := hcount_pair 0 1 (by omega) (by omega) (by omega) (by omega)
      rw [← h1] at h2
      rw [h2]
      decide
    · rw [hw]
      have h1 : z⁻¹ = (a / b) ^ (0 : ℤ) * z ^ (-1 : ℤ) := by simp
      have h2 := hcount_pair 0 (-1) (by omega) (by omega) (by omega) (by omega)
      rw [← h1] at h2
      rw [h2]
      decide

/-! ### 6. Section 10.3: Explicit Pair-Sum Cubic (10.1) and Adjoint-Trace Cubic (10.2) -/

/-- The pair-sum cubic `C(Y) = ∏_{i=1}^3 (Y - s_i)` extracted directly from the coefficients of
a monic sextic `P(X) = X^3 C(X + d/X)` and `d` (Paper eq. (10.1)). -/
def pairSumCubic {K : Type*} [Field K] (P : Polynomial K) (d : K) : Polynomial K :=
  let p₁ := -P.coeff 5
  let p₂ := P.coeff 4 - 3 * d
  let p₃ := -P.coeff 3 - 2 * d * p₁
  X ^ 3 - C p₁ * X ^ 2 + C p₂ * X - C p₃

/-- The adjoint-trace cubic `Q(Y) = ∏_{i=1}^3 (Y - (s_i^2 / d - 1))` extracted directly from
the coefficients of `P(X)` and `d` (Paper eq. (10.2)). -/
def adjointTraceCubic {K : Type*} [Field K] (P : Polynomial K) (d : K) : Polynomial K :=
  let p₁ := -P.coeff 5
  let p₂ := P.coeff 4 - 3 * d
  let p₃ := -P.coeff 3 - 2 * d * p₁
  let sq1 := (p₁ ^ 2 - 2 * p₂) / d
  let sq2 := (p₂ ^ 2 - 2 * p₁ * p₃) / d ^ 2
  let sq3 := p₃ ^ 2 / d ^ 3
  let q₁ := sq1 - 3
  let q₂ := sq2 - 2 * sq1 + 3
  let q₃ := sq3 - sq2 + sq1 - 1
  X ^ 3 - C q₁ * X ^ 2 + C q₂ * X - C q₃

/-- Compatibility of `adjointTraceCubic` with ANY field embedding `f : M →+* K` (§10.3). -/
theorem adjointTraceCubic_map {M K : Type*} [Field M] [Field K] (f : M →+* K)
    (P : Polynomial M) (d : M) :
    (adjointTraceCubic P d).map f = adjointTraceCubic (P.map f) (f d) := by
  have hgen : ∀ (a b c a' b' c' : K), a = a' → b = b' → c = c' →
      X ^ 3 - C a * X ^ 2 + C b * X - C c = X ^ 3 - C a' * X ^ 2 + C b' * X - C c' := by
    rintro a b c _ _ _ rfl rfl rfl; rfl
  have hmap : ∀ (a b c : M),
      (X ^ 3 - C a * X ^ 2 + C b * X - C c).map f =
      X ^ 3 - C (f a) * X ^ 2 + C (f b) * X - C (f c) := fun a b c => by
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C]
  unfold adjointTraceCubic
  dsimp only
  rw [hmap]
  refine hgen _ _ _ _ _ _ ?_ ?_ ?_ <;>
    simp [Polynomial.coeff_map, map_ofNat]

/-- Helper: algebraic expansion of `(X^2 - u₁ X + d)(X^2 - u₂ X + d)(X^2 - u₃ X + d)`. -/
theorem sextic_pair_expand {K : Type*} [CommRing K] (u₁ u₂ u₃ d : K) :
    (X ^ 2 - C u₁ * X + C d) * (X ^ 2 - C u₂ * X + C d) * (X ^ 2 - C u₃ * X + C d) =
    X ^ 6 - C (u₁ + u₂ + u₃) * X ^ 5 +
      C (3 * d + u₁ * u₂ + u₁ * u₃ + u₂ * u₃) * X ^ 4 -
      C (2 * d * (u₁ + u₂ + u₃) + u₁ * u₂ * u₃) * X ^ 3 +
      C (3 * d ^ 2 + d * (u₁ * u₂ + u₁ * u₃ + u₂ * u₃)) * X ^ 2 -
      C (d ^ 2 * (u₁ + u₂ + u₃)) * X + C (d ^ 3) := by
  simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_ofNat]
  ring

/-- Helper: algebraic expansion of `(X - t₁)(X - t₂)(X - t₃)`. -/
theorem cubic_expand {K : Type*} [CommRing K] (t₁ t₂ t₃ : K) :
    (X - C t₁) * (X - C t₂) * (X - C t₃) =
    X ^ 3 - C (t₁ + t₂ + t₃) * X ^ 2 + C (t₁ * t₂ + t₁ * t₃ + t₂ * t₃) * X - C (t₁ * t₂ * t₃) := by
  simp only [Polynomial.C_add, Polynomial.C_mul]
  ring

/-- The paper, Section 10.3, equations (10.1) & (10.2). -/
theorem adjoint_cubic_from_sextic_10_1 {K : Type*} [Field K]
    (r₁ r₂ r₃ d : K) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hr₃ : r₃ ≠ 0) (hd : d ≠ 0) :
    let P : Polynomial K :=
      ((X - C r₁) * (X - C (d / r₁))) *
      ((X - C r₂) * (X - C (d / r₂))) *
      ((X - C r₃) * (X - C (d / r₃)))
    let s₁ := r₁ + d / r₁
    let s₂ := r₂ + d / r₂
    let s₃ := r₃ + d / r₃
    pairSumCubic P d = (X - C s₁) * (X - C s₂) * (X - C s₃) ∧
    adjointTraceCubic P d =
      (X - C (s₁ ^ 2 / d - 1)) * (X - C (s₂ ^ 2 / d - 1)) * (X - C (s₃ ^ 2 / d - 1)) := by
  intro P s₁ s₂ s₃
  have hquad : ∀ r : K, r ≠ 0 → (X - C r) * (X - C (d / r)) = X ^ 2 - C (r + d / r) * X + C d := by
    intro r hr
    have hm : r * (d / r) = d := mul_div_cancel₀ d hr
    calc (X - C r) * (X - C (d / r))
        = X ^ 2 - (C r + C (d / r)) * X + C r * C (d / r) := by ring
      _ = X ^ 2 - C (r + d / r) * X + C (r * (d / r)) := by simp [map_mul]
      _ = X ^ 2 - C (r + d / r) * X + C d := by rw [hm]
  have hP_exp : P = X ^ 6 - C (s₁ + s₂ + s₃) * X ^ 5 +
      C (3 * d + s₁ * s₂ + s₁ * s₃ + s₂ * s₃) * X ^ 4 -
      C (2 * d * (s₁ + s₂ + s₃) + s₁ * s₂ * s₃) * X ^ 3 +
      C (3 * d ^ 2 + d * (s₁ * s₂ + s₁ * s₃ + s₂ * s₃)) * X ^ 2 -
      C (d ^ 2 * (s₁ + s₂ + s₃)) * X + C (d ^ 3) := by
    have hP_fact : P = (X ^ 2 - C s₁ * X + C d) * (X ^ 2 - C s₂ * X + C d) *
        (X ^ 2 - C s₃ * X + C d) := by
      dsimp only [P, s₁, s₂, s₃]
      rw [hquad r₁ hr₁, hquad r₂ hr₂, hquad r₃ hr₃]
    rw [hP_fact]
    exact sextic_pair_expand s₁ s₂ s₃ d
  have hc5 : P.coeff 5 = -(s₁ + s₂ + s₃) := by
    rw [hP_exp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    norm_num
  have hc4 : P.coeff 4 = 3 * d + s₁ * s₂ + s₁ * s₃ + s₂ * s₃ := by
    rw [hP_exp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    norm_num
  have hc3 : P.coeff 3 = -(2 * d * (s₁ + s₂ + s₃) + s₁ * s₂ * s₃) := by
    rw [hP_exp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    norm_num
  have hp1 : -P.coeff 5 = s₁ + s₂ + s₃ := by rw [hc5, neg_neg]
  have hp2 : P.coeff 4 - 3 * d = s₁ * s₂ + s₁ * s₃ + s₂ * s₃ := by rw [hc4]; ring
  have hp3 : -P.coeff 3 - 2 * d * (-P.coeff 5) = s₁ * s₂ * s₃ := by rw [hc3, hc5]; ring
  constructor
  · rw [cubic_expand]
    unfold pairSumCubic
    dsimp only
    rw [hp3, hp1, hp2]
  · rw [cubic_expand]
    unfold adjointTraceCubic
    dsimp only
    rw [hp3, hp1, hp2]
    set t₁ := s₁ ^ 2 / d - 1
    set t₂ := s₂ ^ 2 / d - 1
    set t₃ := s₃ ^ 2 / d - 1
    have hq1 : ((s₁ + s₂ + s₃) ^ 2 - 2 * (s₁ * s₂ + s₁ * s₃ + s₂ * s₃)) / d - 3 =
        t₁ + t₂ + t₃ := by
      simp only [t₁, t₂, t₃]; field_simp [hd]; ring
    have hq2 : ((s₁ * s₂ + s₁ * s₃ + s₂ * s₃) ^ 2 - 2 * (s₁ + s₂ + s₃) * (s₁ * s₂ * s₃)) / d ^ 2 -
        2 * (((s₁ + s₂ + s₃) ^ 2 - 2 * (s₁ * s₂ + s₁ * s₃ + s₂ * s₃)) / d) + 3 =
        t₁ * t₂ + t₁ * t₃ + t₂ * t₃ := by
      simp only [t₁, t₂, t₃]; field_simp [hd]; ring
    have hq3 : (s₁ * s₂ * s₃) ^ 2 / d ^ 3 -
        ((s₁ * s₂ + s₁ * s₃ + s₂ * s₃) ^ 2 - 2 * (s₁ + s₂ + s₃) * (s₁ * s₂ * s₃)) / d ^ 2 +
        ((s₁ + s₂ + s₃) ^ 2 - 2 * (s₁ * s₂ + s₁ * s₃ + s₂ * s₃)) / d - 1 =
        t₁ * t₂ * t₃ := by
      simp only [t₁, t₂, t₃]; field_simp [hd]; ring
    rw [hq1, hq2, hq3]

/-- The paper, Section 10.3: if `a₁, a₂` are two roots of `P` with `a₁ * a₂ = d`, then
`(a₁ + a₂)^2 / d - 1` is a root of `adjointTraceCubic P d`! -/
theorem adjoint_cubic_root_of_pair {K : Type*} [Field K]
    (r₁ r₂ r₃ d a₁ a₂ : K) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hr₃ : r₃ ≠ 0) (hd : d ≠ 0)
    (ha₁ : a₁ = r₁ ∨ a₁ = d / r₁ ∨ a₁ = r₂ ∨ a₁ = d / r₂ ∨ a₁ = r₃ ∨ a₁ = d / r₃)
    (hprod : a₁ * a₂ = d) :
    let P : Polynomial K :=
      ((X - C r₁) * (X - C (d / r₁))) *
      ((X - C r₂) * (X - C (d / r₂))) *
      ((X - C r₃) * (X - C (d / r₃)))
    (adjointTraceCubic P d).eval ((a₁ + a₂) ^ 2 / d - 1) = 0 := by
  intro P
  have hQ := (adjoint_cubic_from_sextic_10_1 r₁ r₂ r₃ d hr₁ hr₂ hr₃ hd).2
  dsimp only [P]
  rw [hQ]
  have hsum : a₁ + a₂ = r₁ + d / r₁ ∨ a₁ + a₂ = r₂ + d / r₂ ∨ a₁ + a₂ = r₃ + d / r₃ := by
    have hmul_eq : ∀ x : K, x ≠ 0 → a₁ = x → a₂ = d / x := fun x hx hax => by
      rw [hax] at hprod
      exact eq_div_of_mul_eq hx (by rw [mul_comm]; exact hprod)
    have hdiv_eq : ∀ x : K, x ≠ 0 → a₁ = d / x → a₂ = x := fun x hx hax => by
      rw [hax] at hprod
      have h1 : d * a₂ = d * x := by
        calc d * a₂ = (d / x * a₂) * x := by field_simp [hx]
          _ = d * x := by rw [hprod]
      exact mul_left_cancel₀ hd h1
    rcases ha₁ with h | h | h | h | h | h
    · left; rw [h, hmul_eq r₁ hr₁ h]
    · left; rw [h, hdiv_eq r₁ hr₁ h, add_comm]
    · right; left; rw [h, hmul_eq r₂ hr₂ h]
    · right; left; rw [h, hdiv_eq r₂ hr₂ h, add_comm]
    · right; right; rw [h, hmul_eq r₃ hr₃ h]
    · right; right; rw [h, hdiv_eq r₃ hr₃ h, add_comm]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rcases hsum with h | h | h <;> rw [h] <;> simp

/-- If `Q ∈ M[X]` maps to an irreducible polynomial over `K` under a field embedding `f : M →+* K`,
then `Q` is irreducible over `M` (§10.3). -/
theorem irreducible_of_map_irreducible {M K : Type*} [Field M] [Field K] (f : M →+* K)
    {Q : Polynomial M} (hmonic : Q.Monic) (hirr : Irreducible (Q.map f)) :
    Irreducible Q := by
  refine ⟨fun hu => hirr.not_isUnit (hu.map (Polynomial.mapRingHom f)), fun a b hab => ?_⟩
  have hmap : Q.map f = a.map f * b.map f := by rw [hab, Polynomial.map_mul]
  rcases hirr.isUnit_or_isUnit hmap with hua | hub
  · left
    have ha0 : a ≠ 0 := fun h => by rw [h, zero_mul] at hab; exact hmonic.ne_zero hab
    have hdeg : (a.map f).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hua
    rw [Polynomial.natDegree_map_eq_of_injective f.injective] at hdeg
    exact Polynomial.isUnit_iff_degree_eq_zero.mpr
      ((Polynomial.degree_eq_iff_natDegree_eq ha0).mpr hdeg)
  · right
    have hb0 : b ≠ 0 := fun h => by rw [h, mul_zero] at hab; exact hmonic.ne_zero hab
    have hdeg : (b.map f).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hub
    rw [Polynomial.natDegree_map_eq_of_injective f.injective] at hdeg
    exact Polynomial.isUnit_iff_degree_eq_zero.mpr
      ((Polynomial.degree_eq_iff_natDegree_eq hb0).mpr hdeg)

/-- `adjointTraceCubic P d` is monic of degree `3`. -/
theorem adjointTraceCubic_monic_deg {K : Type*} [Field K] (P : Polynomial K) (d : K) :
    (adjointTraceCubic P d).Monic ∧ (adjointTraceCubic P d).natDegree = 3 := by
  unfold adjointTraceCubic
  dsimp only
  have hdeg : (X ^ 3 - C (((-P.coeff 5) ^ 2 - 2 * (P.coeff 4 - 3 * d)) / d - 3) * X ^ 2 +
      C (((P.coeff 4 - 3 * d) ^ 2 - 2 * (-P.coeff 5) * (-P.coeff 3 - 2 * d * (-P.coeff 5))) / d ^ 2 -
        2 * (((-P.coeff 5) ^ 2 - 2 * (P.coeff 4 - 3 * d)) / d) + 3) * X -
      C ((-P.coeff 3 - 2 * d * (-P.coeff 5)) ^ 2 / d ^ 3 -
        ((P.coeff 4 - 3 * d) ^ 2 - 2 * (-P.coeff 5) * (-P.coeff 3 - 2 * d * (-P.coeff 5))) / d ^ 2 +
        ((-P.coeff 5) ^ 2 - 2 * (P.coeff 4 - 3 * d)) / d - 1)).natDegree = 3 := by
    compute_degree!
  have hlc : (X ^ 3 - C (((-P.coeff 5) ^ 2 - 2 * (P.coeff 4 - 3 * d)) / d - 3) * X ^ 2 +
      C (((P.coeff 4 - 3 * d) ^ 2 - 2 * (-P.coeff 5) * (-P.coeff 3 - 2 * d * (-P.coeff 5))) / d ^ 2 -
        2 * (((-P.coeff 5) ^ 2 - 2 * (P.coeff 4 - 3 * d)) / d) + 3) * X -
      C ((-P.coeff 3 - 2 * d * (-P.coeff 5)) ^ 2 / d ^ 3 -
        ((P.coeff 4 - 3 * d) ^ 2 - 2 * (-P.coeff 5) * (-P.coeff 3 - 2 * d * (-P.coeff 5))) / d ^ 2 +
        ((-P.coeff 5) ^ 2 - 2 * (P.coeff 4 - 3 * d)) / d - 1)).leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff, hdeg]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    norm_num
  exact ⟨hlc, hdeg⟩

/-! ### 7. Section 10.2: The Explicit `2 × 2` Skew-Adjoint Matrix `Z_b` for Both `Sp` and `SO` -/

/-- The `2 × 2` endomorphism `Z_b = [[0, c b], [b, 0]]` of §10.2 over `U`. -/
def skewMat2 {R : Type*} [CommRing R] (c b : R) : Matrix (Fin 2) (Fin 2) R :=
  ![![0, c * b], ![b, 0]]

/-- The symmetric form `diag(1, -c)` of §10.2. -/
def symForm2 {R : Type*} [CommRing R] (c : R) : Matrix (Fin 2) (Fin 2) R :=
  ![![1, 0], ![0, -c]]

/-- The standard alternating form `[[0, 1], [-1, 0]]` of §10.2. -/
def altForm2 (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  ![![0, 1], ![-1, 0]]

/-- The paper, Section 10.2: `Z_b` is traceless, skew-adjoint for BOTH `symForm2 c` and
`altForm2`, and satisfies `Z_b^2 = (c b^2) I_2`! -/
theorem skewMat2_properties {R : Type*} [CommRing R] (c b : R) :
    (skewMat2 c b).trace = 0 ∧
    (skewMat2 c b).transpose * symForm2 c + symForm2 c * skewMat2 c b = 0 ∧
    (skewMat2 c b).transpose * altForm2 R + altForm2 R * skewMat2 c b = 0 ∧
    skewMat2 c b * skewMat2 c b = (c * b ^ 2) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [skewMat2, Matrix.trace, Matrix.diag]
  · ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.zero_apply]
    simp_rw [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;>
      simp [skewMat2, symForm2, Fin.sum_univ_two]
    all_goals ring
  · ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.zero_apply]
    simp_rw [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;>
      simp [skewMat2, altForm2, Fin.sum_univ_two]
  · ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;>
      simp [skewMat2, Fin.sum_univ_two]
    all_goals ring

/-! ### 8. Sections 9.4, 11.1 & 11.3: Signs, Parity, and Order-2/3 Torsion -/

/-- The paper, Section 11.1, eq. (11.1) & final sign check. -/
theorem real_sign_formula_11_1 (k m₁ m₂ m₃ : ℤ) :
    ((-1 : ℂ) ^ (2 * m₁ - k + 1)) * ((-1 : ℂ) ^ (2 * m₂ - k + 1)) *
      ((-1 : ℂ) ^ (2 * m₃ - k + 1)) = (-1 : ℂ) ^ (k + 1) ∧
    ((-1 : ℂ) ^ (k + 1)) * ((-1 : ℂ) ^ k) = -1 := by
  have hneg1_ne : (-1 : ℂ) ≠ 0 := by norm_num
  constructor
  · rw [← zpow_add₀ hneg1_ne, ← zpow_add₀ hneg1_ne]
    have hdiff : (2 * m₁ - k + 1) + (2 * m₂ - k + 1) + (2 * m₃ - k + 1) =
        (k + 1) + 2 * (m₁ + m₂ + m₃ - 2 * k + 1) := by ring
    rw [hdiff, zpow_add₀ hneg1_ne, zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num,
      one_zpow, mul_one]
  · rw [← zpow_add₀ hneg1_ne]
    have hdiff : (k + 1) + k = 1 + 2 * k := by ring
    rw [hdiff, zpow_add₀ hneg1_ne, zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num,
      one_zpow, mul_one, zpow_one]

/-- The paper, Section 11.3: if `a₁ = 2 m₁ - k` and `a₂ = 2 m₂ - k` (`m₁, m₂, k : ℤ`), then
`-(a₁ + a₂)` is even! -/
theorem imag_quad_eta_parity_11_3 (k m₁ m₂ : ℤ) :
    Even (-((2 * m₁ - k) + (2 * m₂ - k))) :=
  ⟨-(m₁ + m₂ - k), by ring⟩

/-- Cubic + quadratic torsion forces triviality (§9.4, rank-3 quadratic base change cuspidality). -/
theorem eq_one_of_pow_two_three {G : Type*} [Group G] {g : G} (h2 : g ^ 2 = 1) (h3 : g ^ 3 = 1) :
    g = 1 := by
  have : g = g ^ 3 * (g ^ 2)⁻¹ := by group
  rw [this, h3, h2]; simp

end P102_1D.Stage2Algebra
