-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import P102_1D.Section4_TheoremC1
public import P102_1D.Section78_VListIdentities

@[expose] public section

/-!
# Analytic L-Function Tests for Theorem C(2)–(3) (§3.2 in Rank 6, §7.1, and §8.1)

Complete Lean proofs (completely proved, no custom axioms):
1. `prop3_2_rank6_ordinary_multiplier` (Prop 3.2 in rank 6): a `4 + 2` split `W ⊕ B` with
   `W^∨ m ≃ W` forces `e(b / m) = 0` and yields an ordinary multiplier for `R`, via
   `Rank6BigImage.prop3_2_eq3_1`, `sym2Spectrum_eq_sym2L_fin6`, `ext2Spectrum_eq_wedge2_fin6`,
   and `VirtualLCalculus`.
2. `sec7_1_exclude_parallel_triples` (§7.1, eq. (7.1)): parallel triples `R = A + u A` with `u`
   of infinite order and no nontrivial unitary self-twist of `R` are impossible, via
   `Section78_VListIdentities.eq7_1_parallel_triples`, `[GiR, Thm 3.2]`, and `VirtualLCalculus`.
3. `sec7_1_dual_triples_contra` (§7.1, eq. (7.2)): dual triples `R = A + m A^∨` with `a^2 = m^3`
   and `a, m` unitary are impossible, via `Section78_VListIdentities.eq7_2_dual_triples`,
   `[GiR, Thm 3.2]`, `[Sh, Thm 1.1]`, and `VirtualLCalculus`.
4. `sec8_1_coset_trace_forces_multiplier` (§8.1, eq. (8.1)): a nontrivial quadratic `η` (not a
   self-twist of `R`) with `R_v^∨ a_v = R_v` whenever `η_v = -1` forces `e(a) = 0` and
   `IsOrdinaryMultiplier F 6 V_R W_R a₀`.
-/

noncomputable section

open Finset IsDedekindDomain NumberField
open P102_1D.Automorphic P102_1D.LFunctions P102_1D.VirtualL P102_1D.External
  P102_1D.Helpers P102_1D.Transfer P102_1D.AutoHelpers P102_1D.Section3
  P102_1D.TheoremBHelpers P102_1D.Rank6Spectra P102_1D.VListExtra P102_1D.TheoremC
  Rank6BigImage

namespace P102_1D.Section678

/-! ### 1. Proposition 3.2 in Rank 6 (`n = 6`, `e_m = -e / 3`) -/

theorem prop3_2_local_euler_eq_fin6 {α : Fin 6 → ℂ} (h0 : ∀ i, α i ≠ 0)
    {b_v m_v : ℂ} {W_v B_v : Multiset ℂˣ} (hBcard : B_v.card = 2)
    (hBprod : (B_v.prod : ℂ) = b_v)
    {m_u : ℂˣ} (hm_u : (m_u : ℂ) = m_v)
    (hW_sd : vl (dualL W_v) * ch m_u = vl W_v)
    (hspec : stdSpectrum α = (W_v + B_v).map Units.val) (q : ℕ) (s : ℂ) :
    let x_v := b_v * m_v⁻¹
    let α_d := fun i : Fin 6 => (α i)⁻¹
    localEulerFactor (twistSpectrum (x_v * m_v⁻¹) (sym2Spectrum α)) q s *
      localEulerFactor (twistSpectrum (x_v * m_v) (ext2Spectrum α_d)) q s *
      localEulerFactor (twistSpectrum (x_v ^ 2 * m_v) (sym2Spectrum α_d)) q s *
      localEulerFactor (twistSpectrum (x_v ^ 2 * m_v⁻¹) (ext2Spectrum α)) q s *
      localEulerFactor {x_v} q s *
      localEulerFactor {x_v ^ 2} q s =
    localEulerFactor {1} q s *
      localEulerFactor {x_v ^ 3} q s *
      localEulerFactor (twistSpectrum x_v (rankinSpectrum α α_d)) q s *
      localEulerFactor (twistSpectrum (x_v ^ 2) (rankinSpectrum α α_d)) q s := by
  dsimp only
  let αu : Fin 6 → ℂˣ := fun i => Units.mk0 (α i) (h0 i)
  have hUeq : W_v + B_v = Multiset.ofList (List.ofFn αu) :=
    units_multiset_spectra_fin6 h0 hspec
  let x_u : ℂˣ := B_v.prod / m_u
  have hx_val : (x_u : ℂ) = b_v * m_v⁻¹ := by simp [x_u, div_eq_mul_inv, hBprod, hm_u]
  have hid := Rank6BigImage.prop3_2_eq3_1 W_v B_v m_u hBcard hW_sd
  dsimp only at hid
  have hvl_mul : ∀ A B : Multiset ℂˣ, vl A * vl B = vl (A.bind fun a => B.map (a * ·)) := by
    intro A B
    induction A using Multiset.induction_on with
    | empty => simp [Rank6BigImage.SpectraAux.vl_zero]
    | cons a s ih =>
      rw [Rank6BigImage.SpectraAux.vl_cons, add_mul, ih, Multiset.cons_bind,
        Rank6BigImage.SpectraAux.vl_add, Rank6BigImage.SpectraAux.vl_map_mul]
  let R := W_v + B_v
  let D_m : Multiset ℂˣ := R.bind fun a => (dualL R).map (a * ·)
  have hsum :
      vl ((sym2L R).map ((x_u * m_u⁻¹) * ·)) +
      vl ((wedge 2 (dualL R)).map ((x_u * m_u) * ·)) +
      vl ((sym2L (dualL R)).map ((x_u ^ 2 * m_u) * ·)) +
      vl ((wedge 2 R).map ((x_u ^ 2 * m_u⁻¹) * ·)) +
      vl ({x_u} : Multiset ℂˣ) +
      vl ({x_u ^ 2} : Multiset ℂˣ) =
      vl ({(1 : ℂˣ)} : Multiset ℂˣ) +
      vl ({x_u ^ 3} : Multiset ℂˣ) +
      vl (D_m.map (x_u * ·)) +
      vl (D_m.map ((x_u ^ 2) * ·)) := by
    have hch_vl : ∀ u : ℂˣ, ch u = vl ({u} : Multiset ℂˣ) := fun u => by simp [vl]
    simp only [Rank6BigImage.SpectraAux.vl_map_mul, ← hch_vl, Rank6BigImage.SpectraAux.ch_mul,
      Rank6BigImage.SpectraAux.ch_one, Rank6BigImage.SpectraAux.ch_pow]
    have hD : vl D_m = vl R * vl (dualL R) := (hvl_mul R (dualL R)).symm
    rw [hD]
    change ch x_u * ch m_u⁻¹ * vl (sym2L R) + ch x_u * ch m_u * vl (wedge 2 (dualL R)) +
        ch x_u ^ 2 * ch m_u * vl (sym2L (dualL R)) + ch x_u ^ 2 * ch m_u⁻¹ * vl (wedge 2 R) +
        ch x_u + ch x_u ^ 2 =
      1 + ch x_u ^ 3 + ch x_u * (vl R * vl (dualL R)) + ch x_u ^ 2 * (vl R * vl (dualL R))
    have hid' : ch x_u * (ch m_u⁻¹ * vl (sym2L R)) + ch x_u * (ch m_u * vl (wedge 2 (dualL R))) +
        ch x_u ^ 2 * (ch m_u * vl (sym2L (dualL R))) + ch x_u ^ 2 * (ch m_u⁻¹ * vl (wedge 2 R)) -
        (ch x_u + ch x_u ^ 2) * (vl R * vl (dualL R)) = (1 - ch x_u) * (1 - ch x_u ^ 2) := by
      simpa only [Rank6BigImage.SpectraAux.ch_pow] using hid
    linear_combination hid'
  have hprod := localEulerFactor_prod_eq_of_vlist_sum_eq
    (Finset.univ : Finset (Fin 6)) (Finset.univ : Finset (Fin 4))
    (fun i => match i with
      | 0 => (sym2L R).map ((x_u * m_u⁻¹) * ·)
      | 1 => (wedge 2 (dualL R)).map ((x_u * m_u) * ·)
      | 2 => (sym2L (dualL R)).map ((x_u ^ 2 * m_u) * ·)
      | 3 => (wedge 2 R).map ((x_u ^ 2 * m_u⁻¹) * ·)
      | 4 => {x_u}
      | 5 => {x_u ^ 2})
    (fun j => match j with
      | 0 => {(1 : ℂˣ)}
      | 1 => {x_u ^ 3}
      | 2 => D_m.map (x_u * ·)
      | 3 => D_m.map ((x_u ^ 2) * ·))
    (by simpa only [Fin.sum_univ_six, Fin.sum_univ_four, add_assoc] using hsum) q s
  simp only [Fin.prod_univ_six, Fin.prod_univ_four] at hprod
  have hmap_tw : ∀ (u : ℂˣ) (M : Multiset ℂˣ),
      (M.map (u * ·)).map Units.val = twistSpectrum (u : ℂ) (M.map Units.val) := fun u M => by
    unfold twistSpectrum; rw [Multiset.map_map, Multiset.map_map]; rfl
  have hR_dual : dualL R = Multiset.ofList (List.ofFn fun i => (αu i)⁻¹) := by
    change dualL (W_v + B_v) = _; rw [hUeq]; unfold dualL; rw [Multiset.map_coe, List.map_ofFn]; rfl
  have hα_val : (fun i => (αu i : ℂ)) = α := funext fun _ => rfl
  have hαd_val : (fun i => (((αu i)⁻¹ : ℂˣ) : ℂ)) = fun i => (α i)⁻¹ :=
    funext fun i => Units.val_inv_eq_inv_val (αu i)
  have hsymR : (sym2L R).map Units.val = sym2Spectrum α := by
    change (sym2L (W_v + B_v)).map Units.val = _; rw [hUeq, ← sym2Spectrum_eq_sym2L_fin6 αu, hα_val]
  have hsymRd : (sym2L (dualL R)).map Units.val = sym2Spectrum (fun i => (α i)⁻¹) := by
    rw [hR_dual, ← sym2Spectrum_eq_sym2L_fin6 (fun i => (αu i)⁻¹), hαd_val]
  have hextR : (wedge 2 R).map Units.val = ext2Spectrum α := by
    change (wedge 2 (W_v + B_v)).map Units.val = _; rw [hUeq, ← ext2Spectrum_eq_wedge2_fin6 αu, hα_val]
  have hextRd : (wedge 2 (dualL R)).map Units.val = ext2Spectrum (fun i => (α i)⁻¹) := by
    rw [hR_dual, ← ext2Spectrum_eq_wedge2_fin6 (fun i => (αu i)⁻¹), hαd_val]
  have hDm : D_m.map Units.val = rankinSpectrum α (fun i => (α i)⁻¹) := by
    change ((W_v + B_v).bind fun a => (dualL (W_v + B_v)).map (a * ·)).map Units.val = _
    rw [hUeq, ← rankinSpectrum_eq_vlist_end αu, hα_val]; rfl
  simp only [hmap_tw, hsymR, hsymRd, hextR, hextRd, hDm, Multiset.map_singleton,
    Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_one,
    hx_val, hm_u] at hprod
  simpa only [mul_assoc] using hprod

theorem prop3_2_rank6_nonneg
    (hL : AutomorphicLInputs)
    {F : Type} [Field F] [NumberField F]
    {V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)} {ω_R b m x₀ m₀ : HeckeChar F} {e e_m : ℝ}
    {S : Finset (HeightOneSpectrum (𝓞 F))} {α : SatakeFamily F 6}
    (hcusp : IsCuspidalAutomorphicRep F 6 V_R W_R)
    (hunit : IsUnitaryAutomorphicRep F 6 V_R W_R)
    (hcc : HasCentralCharacter F 6 V_R W_R ω_R)
    (hα : IsSatakeFamilyOf F 6 V_R W_R S α)
    (hx₀_u : IsUnitaryHeckeChar x₀) (hm₀_u : IsUnitaryHeckeChar m₀)
    (hx_unr : ∀ v, IsHeckeCharUnramifiedAt (b.mul m.inv) v ↔ IsHeckeCharUnramifiedAt x₀ v)
    (hm_unr : ∀ v, IsHeckeCharUnramifiedAt m v ↔ IsHeckeCharUnramifiedAt m₀ v)
    (hx_val : ∀ v, IsHeckeCharUnramifiedAt x₀ v →
      heckeLocalVal F (b.mul m.inv) v = heckeLocalVal F x₀ v * (placeNorm F v : ℂ) ^ (-e : ℂ))
    (hm_val : ∀ v, IsHeckeCharUnramifiedAt m₀ v →
      heckeLocalVal F m v = heckeLocalVal F m₀ v * (placeNorm F v : ℂ) ^ (-e_m : ℂ))
    (hem_eq : e_m = -e / 3) (he_nonneg : 0 ≤ e)
    (hsplit : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      IsHeckeCharUnramifiedAt b v ∧ IsHeckeCharUnramifiedAt m v ∧
      ∃ (W_v B_v : Multiset ℂˣ) (m_u : ℂˣ),
        B_v.card = 2 ∧ (B_v.prod : ℂ) = heckeLocalVal F b v ∧
        (m_u : ℂ) = heckeLocalVal F m v ∧
        vl (dualL W_v) * ch m_u = vl W_v ∧
        stdSpectrum (α v) = (W_v + B_v).map Units.val) :
    ∃ d : HeckeChar F, IsUnitaryHeckeChar d ∧ IsOrdinaryMultiplier F 6 V_R W_R d := by
  let x := b.mul m.inv
  let α_d : SatakeFamily F 6 := fun v i => (α v i)⁻¹
  have hRd := hL.twist_dual_compat.2.2.1 F 6 V_R W_R hcusp hunit
  have hcc_d : HasCentralCharacter F 6 (contragredientSubmodule V_R) (contragredientSubmodule W_R) ω_R.inv :=
    (hL.twist_dual_compat.2.1 F 6 V_R W_R ω_R m hcc).1
  have hα_d : IsSatakeFamilyOf F 6 (contragredientSubmodule V_R) (contragredientSubmodule W_R) S α_d :=
    fun v hv => hRd.2.2.1 v (α v) (hα v hv)
  have hq_pos : ∀ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}, 0 < placeNorm F v.1 := fun ⟨v, hv⟩ => by
    have h1 := (hL.ramanujan_fin F 6 V_R W_R hcusp hunit v (α v) (hα v hv)).1
    exact_mod_cast (by linarith : (0 : ℝ) < (placeNorm F v : ℝ))
  have hx₀_unr : ∀ v, v ∉ S → IsHeckeCharUnramifiedAt x₀ v := fun v hv =>
    (hx_unr v).mp (heckeChar_mul_unramified (hsplit v hv).1 (heckeChar_inv_unramified (hsplit v hv).2.1))
  have hm₀_unr : ∀ v, v ∉ S → IsHeckeCharUnramifiedAt m₀ v := fun v hv =>
    (hm_unr v).mp (hsplit v hv).2.1
  let c1 := x₀.mul m₀.inv
  let c2 := x₀.mul m₀
  let c3 := (x₀.mul x₀).mul m₀
  let c4 := (x₀.mul x₀).mul m₀.inv
  let c5 := x₀
  let c6 := x₀.mul x₀
  let c8 := (x₀.mul x₀).mul x₀
  have hc1_u : IsUnitaryHeckeChar c1 := heckeChar_mul_unitary hx₀_u (heckeChar_inv_unitary hm₀_u)
  have hc2_u : IsUnitaryHeckeChar c2 := heckeChar_mul_unitary hx₀_u hm₀_u
  have hc3_u : IsUnitaryHeckeChar c3 := heckeChar_mul_unitary (heckeChar_mul_unitary hx₀_u hx₀_u) hm₀_u
  have hc4_u : IsUnitaryHeckeChar c4 :=
    heckeChar_mul_unitary (heckeChar_mul_unitary hx₀_u hx₀_u) (heckeChar_inv_unitary hm₀_u)
  have hc6_u : IsUnitaryHeckeChar c6 := heckeChar_mul_unitary hx₀_u hx₀_u
  have hc8_u : IsUnitaryHeckeChar c8 := heckeChar_mul_unitary hc6_u hx₀_u
  have hc1_unr : ∀ v, v ∉ S → IsHeckeCharUnramifiedAt c1 v := fun v hv =>
    heckeChar_mul_unramified (hx₀_unr v hv) (heckeChar_inv_unramified (hm₀_unr v hv))
  have hc2_unr : ∀ v, v ∉ S → IsHeckeCharUnramifiedAt c2 v := fun v hv =>
    heckeChar_mul_unramified (hx₀_unr v hv) (hm₀_unr v hv)
  have hc3_unr : ∀ v, v ∉ S → IsHeckeCharUnramifiedAt c3 v := fun v hv =>
    heckeChar_mul_unramified (heckeChar_mul_unramified (hx₀_unr v hv) (hx₀_unr v hv)) (hm₀_unr v hv)
  have hc4_unr : ∀ v, v ∉ S → IsHeckeCharUnramifiedAt c4 v := fun v hv =>
    heckeChar_mul_unramified (heckeChar_mul_unramified (hx₀_unr v hv) (hx₀_unr v hv))
      (heckeChar_inv_unramified (hm₀_unr v hv))
  have hc6_unr : ∀ v, v ∉ S → IsHeckeCharUnramifiedAt c6 v := fun v hv =>
    heckeChar_mul_unramified (hx₀_unr v hv) (hx₀_unr v hv)
  have hc8_unr : ∀ v, v ∉ S → IsHeckeCharUnramifiedAt c8 v := fun v hv =>
    heckeChar_mul_unramified (hc6_unr v hv) (hx₀_unr v hv)
  obtain ⟨L1, _, hL1_c, _, hL1_le, _, hL1_gt, _⟩ :=
    hL.sym2_ext2_analytic F 6 V_R W_R ω_R S α c1 hcusp hunit hcc hα hc1_u hc1_unr
  obtain ⟨_, L2, _, hL2_c, _, hL2_le, hL2_gt, _⟩ :=
    hL.sym2_ext2_analytic F 6 (contragredientSubmodule V_R) (contragredientSubmodule W_R) ω_R.inv
      S α_d c2 hRd.1 hRd.2.1 hcc_d hα_d hc2_u hc2_unr
  obtain ⟨L3, _, hL3_c, _, hL3_le, _, hL3_gt, _⟩ :=
    hL.sym2_ext2_analytic F 6 (contragredientSubmodule V_R) (contragredientSubmodule W_R) ω_R.inv
      S α_d c3 hRd.1 hRd.2.1 hcc_d hα_d hc3_u hc3_unr
  obtain ⟨_, L4, _, hL4_c, _, hL4_le, hL4_gt, _⟩ :=
    hL.sym2_ext2_analytic F 6 V_R W_R ω_R S α c4 hcusp hunit hcc hα hc4_u hc4_unr
  obtain ⟨L5, hL5_c, hL5_gt, _, hL5_nt⟩ := hL.heckeL_order F S c5 hx₀_u hx₀_unr
  obtain ⟨L6, hL6_c, hL6_gt, hL6_t, hL6_nt⟩ := hL.heckeL_order F S c6 hc6_u hc6_unr
  obtain ⟨L7, hL7_c, _, hL7_t, _⟩ :=
    hL.heckeL_order F S (trivialHeckeChar F) (trivialHeckeChar_isUnitary F)
      (fun v _ => trivialHeckeChar_unramified F v)
  obtain ⟨L8, hL8_c, hL8_gt, hL8_t, hL8_nt⟩ := hL.heckeL_order F S c8 hc8_u hc8_unr
  obtain ⟨L9, hL9_c, hL9_gt, hL9_iso, hL9_niso⟩ :=
    hL.rankinSelbergL_order F 6 (by omega) V_R W_R (contragredientSubmodule V_R) (contragredientSubmodule W_R)
      S α α_d c5 hcusp hunit hRd.1 hRd.2.1 hα hα_d hx₀_u hx₀_unr
  obtain ⟨L10, hL10_c, hL10_gt, hL10_iso, hL10_niso⟩ :=
    hL.rankinSelbergL_order F 6 (by omega) V_R W_R (contragredientSubmodule V_R) (contragredientSubmodule W_R)
      S α α_d c6 hcusp hunit hRd.1 hRd.2.1 hα hα_d hc6_u hc6_unr
  have hloc_all : ∀ (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}) (s : ℂ),
      sym2LocalFactors F S α c1 v (s + ((4 * e / 3 : ℝ) : ℂ)) *
      ext2LocalFactors F S α_d c2 v (s + ((2 * e / 3 : ℝ) : ℂ)) *
      sym2LocalFactors F S α_d c3 v (s + ((5 * e / 3 : ℝ) : ℂ)) *
      ext2LocalFactors F S α c4 v (s + ((7 * e / 3 : ℝ) : ℂ)) *
      heckeLocalFactors F S c5 v (s + (e : ℂ)) *
      heckeLocalFactors F S c6 v (s + ((2 * e : ℝ) : ℂ)) =
      heckeLocalFactors F S (trivialHeckeChar F) v s *
      heckeLocalFactors F S c8 v (s + ((3 * e : ℝ) : ℂ)) *
      twistedRankinLocalFactors F S α α_d c5 v (s + (e : ℂ)) *
      twistedRankinLocalFactors F S α α_d c6 v (s + ((2 * e : ℝ) : ℂ)) := by
    intro ⟨v, hv⟩ s
    obtain ⟨hbv, hmv, W_v, B_v, m_u, hBc, hBp, hm_u, hWsd, hsp⟩ := hsplit v hv
    have hram := hL.ramanujan_fin F 6 V_R W_R hcusp hunit v (α v) (hα v hv)
    have h0 : ∀ i : Fin 6, α v i ≠ 0 := fun i hi => by
      have hpos : 0 < (placeNorm F v : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_pos_of_pos (by linarith [hram.1]) _
      have hlt := (hram.2 i).1; rw [hi, norm_zero] at hlt; linarith
    have hq0 : (placeNorm F v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hq_pos ⟨v, hv⟩))
    have hxv : heckeLocalVal F b v * (heckeLocalVal F m v)⁻¹ =
        heckeLocalVal F x₀ v * (placeNorm F v : ℂ) ^ (-e : ℂ) := by
      have h1 := hx_val v (hx₀_unr v hv)
      rw [heckeLocalVal_mul hbv (heckeChar_inv_unramified hmv), heckeLocalVal_inv hmv] at h1
      exact h1
    have hmv' : heckeLocalVal F m v = heckeLocalVal F m₀ v * (placeNorm F v : ℂ) ^ (-e_m : ℂ) :=
      hm_val v (hm₀_unr v hv)
    have hbase := prop3_2_local_euler_eq_fin6 h0 hBc hBp hm_u hWsd hsp (placeNorm F v) s
    dsimp only at hbase
    have hsing : ∀ (c : ℂ) (r : ℝ),
        localEulerFactor {c * (placeNorm F v : ℂ) ^ (-r : ℂ)} (placeNorm F v) s =
        localEulerFactor {c} (placeNorm F v) (s + (r : ℂ)) := fun c r => by
      simpa [twistSpectrum] using localEulerFactor_shift {(1 : ℂ)} c (placeNorm F v) (hq_pos ⟨v, hv⟩) r s
    have hcp : ∀ r₁ r₂ : ℝ,
        (placeNorm F v : ℂ) ^ (-r₁ : ℂ) * (placeNorm F v : ℂ) ^ (-r₂ : ℂ) =
        (placeNorm F v : ℂ) ^ (-(r₁ + r₂ : ℝ) : ℂ) := fun r₁ r₂ => by
      rw [← Complex.cpow_add _ _ hq0]; congr 1; push_cast; ring
    have hcp_inv : ∀ r : ℝ, ((placeNorm F v : ℂ) ^ (-r : ℂ))⁻¹ = (placeNorm F v : ℂ) ^ (r : ℂ) := fun r => by
      rw [← Complex.cpow_neg]; simp
    have h1 : (heckeLocalVal F b v * (heckeLocalVal F m v)⁻¹) * (heckeLocalVal F m v)⁻¹ =
        heckeLocalVal F c1 v * (placeNorm F v : ℂ) ^ (-(4 * e / 3 : ℝ) : ℂ) := by
      rw [hxv, hmv', mul_inv, hcp_inv, heckeLocalVal_mul (hx₀_unr v hv) (heckeChar_inv_unramified (hm₀_unr v hv)),
        heckeLocalVal_inv (hm₀_unr v hv)]
      have he1 : (placeNorm F v : ℂ) ^ (-e : ℂ) * (placeNorm F v : ℂ) ^ (e_m : ℂ) =
          (placeNorm F v : ℂ) ^ (-(4 * e / 3 : ℝ) : ℂ) := by
        rw [← Complex.cpow_add _ _ hq0, hem_eq]; congr 1; push_cast; ring
      calc _ = (heckeLocalVal F x₀ v * (heckeLocalVal F m₀ v)⁻¹) *
              ((placeNorm F v : ℂ) ^ (-e : ℂ) * (placeNorm F v : ℂ) ^ (e_m : ℂ)) := by ring
        _ = _ := by rw [he1]
    have h2 : (heckeLocalVal F b v * (heckeLocalVal F m v)⁻¹) * heckeLocalVal F m v =
        heckeLocalVal F c2 v * (placeNorm F v : ℂ) ^ (-(2 * e / 3 : ℝ) : ℂ) := by
      rw [hxv, hmv', heckeLocalVal_mul (hx₀_unr v hv) (hm₀_unr v hv)]
      have he2 : (placeNorm F v : ℂ) ^ (-e : ℂ) * (placeNorm F v : ℂ) ^ (-e_m : ℂ) =
          (placeNorm F v : ℂ) ^ (-(2 * e / 3 : ℝ) : ℂ) := by
        rw [← Complex.cpow_add _ _ hq0, hem_eq]; congr 1; push_cast; ring
      calc _ = (heckeLocalVal F x₀ v * heckeLocalVal F m₀ v) *
              ((placeNorm F v : ℂ) ^ (-e : ℂ) * (placeNorm F v : ℂ) ^ (-e_m : ℂ)) := by ring
        _ = _ := by rw [he2]
    have h3 : (heckeLocalVal F b v * (heckeLocalVal F m v)⁻¹) ^ 2 * heckeLocalVal F m v =
        heckeLocalVal F c3 v * (placeNorm F v : ℂ) ^ (-(5 * e / 3 : ℝ) : ℂ) := by
      rw [hxv, hmv', mul_pow, sq ((placeNorm F v : ℂ) ^ (-e : ℂ)), hcp,
        heckeLocalVal_mul (hc6_unr v hv) (hm₀_unr v hv),
        heckeLocalVal_mul (hx₀_unr v hv) (hx₀_unr v hv)]
      have he3 : (placeNorm F v : ℂ) ^ (-(e + e : ℝ) : ℂ) * (placeNorm F v : ℂ) ^ (-e_m : ℂ) =
          (placeNorm F v : ℂ) ^ (-(5 * e / 3 : ℝ) : ℂ) := by
        rw [← Complex.cpow_add _ _ hq0, hem_eq]; congr 1; push_cast; ring
      calc _ = (heckeLocalVal F x₀ v * heckeLocalVal F x₀ v * heckeLocalVal F m₀ v) *
              ((placeNorm F v : ℂ) ^ (-(e + e : ℝ) : ℂ) * (placeNorm F v : ℂ) ^ (-e_m : ℂ)) := by ring
        _ = _ := by rw [he3]
    have h4 : (heckeLocalVal F b v * (heckeLocalVal F m v)⁻¹) ^ 2 * (heckeLocalVal F m v)⁻¹ =
        heckeLocalVal F c4 v * (placeNorm F v : ℂ) ^ (-(7 * e / 3 : ℝ) : ℂ) := by
      rw [hxv, hmv', mul_pow, sq ((placeNorm F v : ℂ) ^ (-e : ℂ)), hcp, mul_inv, hcp_inv,
        heckeLocalVal_mul (hc6_unr v hv) (heckeChar_inv_unramified (hm₀_unr v hv)),
        heckeLocalVal_mul (hx₀_unr v hv) (hx₀_unr v hv), heckeLocalVal_inv (hm₀_unr v hv)]
      have he4 : (placeNorm F v : ℂ) ^ (-(e + e : ℝ) : ℂ) * (placeNorm F v : ℂ) ^ (e_m : ℂ) =
          (placeNorm F v : ℂ) ^ (-(7 * e / 3 : ℝ) : ℂ) := by
        rw [← Complex.cpow_add _ _ hq0, hem_eq]; congr 1; push_cast; ring
      calc _ = (heckeLocalVal F x₀ v * heckeLocalVal F x₀ v * (heckeLocalVal F m₀ v)⁻¹) *
              ((placeNorm F v : ℂ) ^ (-(e + e : ℝ) : ℂ) * (placeNorm F v : ℂ) ^ (e_m : ℂ)) := by ring
        _ = _ := by rw [he4]
    have h6 : (heckeLocalVal F b v * (heckeLocalVal F m v)⁻¹) ^ 2 =
        heckeLocalVal F c6 v * (placeNorm F v : ℂ) ^ (-(2 * e : ℝ) : ℂ) := by
      rw [hxv, mul_pow, sq ((placeNorm F v : ℂ) ^ (-e : ℂ)), hcp,
        heckeLocalVal_mul (hx₀_unr v hv) (hx₀_unr v hv)]
      have he6 : (-(e + e : ℝ) : ℂ) = (-(2 * e : ℝ) : ℂ) := by push_cast; ring
      rw [he6]; ring
    have h8 : (heckeLocalVal F b v * (heckeLocalVal F m v)⁻¹) ^ 3 =
        heckeLocalVal F c8 v * (placeNorm F v : ℂ) ^ (-(3 * e : ℝ) : ℂ) := by
      rw [pow_succ, h6, hxv, heckeLocalVal_mul (hc6_unr v hv) (hx₀_unr v hv)]
      have he8 : (placeNorm F v : ℂ) ^ (-(2 * e : ℝ) : ℂ) * (placeNorm F v : ℂ) ^ (-e : ℂ) =
          (placeNorm F v : ℂ) ^ (-(3 * e : ℝ) : ℂ) := by
        rw [← Complex.cpow_add _ _ hq0]; congr 1; push_cast; ring
      calc _ = (heckeLocalVal F c6 v * heckeLocalVal F x₀ v) *
              ((placeNorm F v : ℂ) ^ (-(2 * e : ℝ) : ℂ) * (placeNorm F v : ℂ) ^ (-e : ℂ)) := by ring
        _ = _ := by rw [he8]
    rw [h1, h2, h3, h4, h6, h8, hxv] at hbase
    rw [localEulerFactor_shift _ _ _ (hq_pos ⟨v, hv⟩),
        localEulerFactor_shift _ _ _ (hq_pos ⟨v, hv⟩),
        localEulerFactor_shift _ _ _ (hq_pos ⟨v, hv⟩),
        localEulerFactor_shift _ _ _ (hq_pos ⟨v, hv⟩),
        hsing, hsing, hsing,
        localEulerFactor_shift _ _ _ (hq_pos ⟨v, hv⟩),
        localEulerFactor_shift _ _ _ (hq_pos ⟨v, hv⟩)] at hbase
    simpa only [sym2LocalFactors, ext2LocalFactors, heckeLocalFactors, twistedRankinLocalFactors,
      heckeLocalVal_trivial, α_d] using hbase
  have hshift_ord :
      meromorphicOrderAt L1 (1 + ((4 * e / 3 : ℝ) : ℂ)) +
      meromorphicOrderAt L2 (1 + ((2 * e / 3 : ℝ) : ℂ)) +
      meromorphicOrderAt L3 (1 + ((5 * e / 3 : ℝ) : ℂ)) +
      meromorphicOrderAt L4 (1 + ((7 * e / 3 : ℝ) : ℂ)) +
      meromorphicOrderAt L5 (1 + (e : ℂ)) +
      meromorphicOrderAt L6 (1 + ((2 * e : ℝ) : ℂ)) =
      meromorphicOrderAt L7 1 +
      meromorphicOrderAt L8 (1 + ((3 * e : ℝ) : ℂ)) +
      meromorphicOrderAt L9 (1 + (e : ℂ)) +
      meromorphicOrderAt L10 (1 + ((2 * e : ℝ) : ℂ)) := by
    rcases hL1_c with ⟨hm1, σ1, he1⟩
    rcases hL2_c with ⟨hm2, σ2, he2⟩
    rcases hL3_c with ⟨hm3, σ3, he3⟩
    rcases hL4_c with ⟨hm4, σ4, he4⟩
    rcases hL5_c with ⟨hm5, σ5, he5⟩
    rcases hL6_c with ⟨hm6, σ6, he6⟩
    rcases hL7_c with ⟨hm7, σ7, he7⟩
    rcases hL8_c with ⟨hm8, σ8, he8⟩
    rcases hL9_c with ⟨hm9, σ9, he9⟩
    rcases hL10_c with ⟨hm10, σ10, he10⟩
    let σ : ℝ := max (max (max σ1 σ2) (max σ3 σ4))
                     (max (max (max σ5 σ6) (max σ7 σ8)) (max σ9 σ10))
    have hre : ∀ (s : ℂ) (r : ℝ), (s + (r : ℂ)).re = s.re + r := fun s r => by simp
    have hord := meromorphicOrderAt_sum_eq_of_local_prod_eq (σ₀ := σ)
      (Finset.univ : Finset (Fin 6)) (Finset.univ : Finset (Fin 4))
      (fun i v s => match i with
        | 0 => sym2LocalFactors F S α c1 v (s + ((4 * e / 3 : ℝ) : ℂ))
        | 1 => ext2LocalFactors F S α_d c2 v (s + ((2 * e / 3 : ℝ) : ℂ))
        | 2 => sym2LocalFactors F S α_d c3 v (s + ((5 * e / 3 : ℝ) : ℂ))
        | 3 => ext2LocalFactors F S α c4 v (s + ((7 * e / 3 : ℝ) : ℂ))
        | 4 => heckeLocalFactors F S c5 v (s + (e : ℂ))
        | 5 => heckeLocalFactors F S c6 v (s + ((2 * e : ℝ) : ℂ)))
      (fun j v s => match j with
        | 0 => heckeLocalFactors F S (trivialHeckeChar F) v s
        | 1 => heckeLocalFactors F S c8 v (s + ((3 * e : ℝ) : ℂ))
        | 2 => twistedRankinLocalFactors F S α α_d c5 v (s + (e : ℂ))
        | 3 => twistedRankinLocalFactors F S α α_d c6 v (s + ((2 * e : ℝ) : ℂ)))
      (fun i s => match i with
        | 0 => L1 (s + ((4 * e / 3 : ℝ) : ℂ))
        | 1 => L2 (s + ((2 * e / 3 : ℝ) : ℂ))
        | 2 => L3 (s + ((5 * e / 3 : ℝ) : ℂ))
        | 3 => L4 (s + ((7 * e / 3 : ℝ) : ℂ))
        | 4 => L5 (s + (e : ℂ))
        | 5 => L6 (s + ((2 * e : ℝ) : ℂ)))
      (fun j s => match j with
        | 0 => L7 s
        | 1 => L8 (s + ((3 * e : ℝ) : ℂ))
        | 2 => L9 (s + (e : ℂ))
        | 3 => L10 (s + ((2 * e : ℝ) : ℂ)))
      isPreconnected_univ (Set.mem_univ (1 : ℂ)) (Set.subset_univ _)
      (fun i _ s _ => by fin_cases i <;> exact meromorphicAt_shift (by apply_assumption; trivial))
      (fun j _ s _ => by
        fin_cases j
        · exact hm7 s trivial
        · exact meromorphicAt_shift (hm8 _ trivial)
        · exact meromorphicAt_shift (hm9 _ trivial)
        · exact meromorphicAt_shift (hm10 _ trivial))
      (fun i _ s hs => by
        fin_cases i
        · exact he1 _ (by rw [hre]; linarith [le_max_left σ1 σ2, le_max_left (max σ1 σ2) (max σ3 σ4), le_max_left (max (max σ1 σ2) (max σ3 σ4)) (max (max (max σ5 σ6) (max σ7 σ8)) (max σ9 σ10))])
        · exact he2 _ (by rw [hre]; linarith [le_max_right σ1 σ2, le_max_left (max σ1 σ2) (max σ3 σ4), le_max_left (max (max σ1 σ2) (max σ3 σ4)) (max (max (max σ5 σ6) (max σ7 σ8)) (max σ9 σ10))])
        · exact he3 _ (by rw [hre]; linarith [le_max_left σ3 σ4, le_max_right (max σ1 σ2) (max σ3 σ4), le_max_left (max (max σ1 σ2) (max σ3 σ4)) (max (max (max σ5 σ6) (max σ7 σ8)) (max σ9 σ10))])
        · exact he4 _ (by rw [hre]; linarith [le_max_right σ3 σ4, le_max_right (max σ1 σ2) (max σ3 σ4), le_max_left (max (max σ1 σ2) (max σ3 σ4)) (max (max (max σ5 σ6) (max σ7 σ8)) (max σ9 σ10))])
        · exact he5 _ (by rw [hre]; linarith [le_max_left σ5 σ6, le_max_left (max σ5 σ6) (max σ7 σ8), le_max_left (max (max σ5 σ6) (max σ7 σ8)) (max σ9 σ10), le_max_right (max (max σ1 σ2) (max σ3 σ4)) (max (max (max σ5 σ6) (max σ7 σ8)) (max σ9 σ10))])
        · exact he6 _ (by rw [hre]; linarith [le_max_right σ5 σ6, le_max_left (max σ5 σ6) (max σ7 σ8), le_max_left (max (max σ5 σ6) (max σ7 σ8)) (max σ9 σ10), le_max_right (max (max σ1 σ2) (max σ3 σ4)) (max (max (max σ5 σ6) (max σ7 σ8)) (max σ9 σ10))]))
      (fun j _ s hs => by
        fin_cases j
        · exact he7 _ (by linarith [le_max_left σ7 σ8, le_max_right (max σ5 σ6) (max σ7 σ8), le_max_left (max (max σ5 σ6) (max σ7 σ8)) (max σ9 σ10), le_max_right (max (max σ1 σ2) (max σ3 σ4)) (max (max (max σ5 σ6) (max σ7 σ8)) (max σ9 σ10))])
        · exact he8 _ (by rw [hre]; linarith [le_max_right σ7 σ8, le_max_right (max σ5 σ6) (max σ7 σ8), le_max_left (max (max σ5 σ6) (max σ7 σ8)) (max σ9 σ10), le_max_right (max (max σ1 σ2) (max σ3 σ4)) (max (max (max σ5 σ6) (max σ7 σ8)) (max σ9 σ10))])
        · exact he9 _ (by rw [hre]; linarith [le_max_left σ9 σ10, le_max_right (max (max σ5 σ6) (max σ7 σ8)) (max σ9 σ10), le_max_right (max (max σ1 σ2) (max σ3 σ4)) (max (max (max σ5 σ6) (max σ7 σ8)) (max σ9 σ10))])
        · exact he10 _ (by rw [hre]; linarith [le_max_right σ9 σ10, le_max_right (max (max σ5 σ6) (max σ7 σ8)) (max σ9 σ10), le_max_right (max (max σ1 σ2) (max σ3 σ4)) (max (max (max σ5 σ6) (max σ7 σ8)) (max σ9 σ10))]))
      (fun v s _ => by simpa only [Fin.prod_univ_six, Fin.prod_univ_four, mul_assoc] using hloc_all v s)
    simp only [Fin.sum_univ_six, Fin.sum_univ_four,
      meromorphicOrderAt_shift (hm1 _ trivial), meromorphicOrderAt_shift (hm2 _ trivial),
      meromorphicOrderAt_shift (hm3 _ trivial), meromorphicOrderAt_shift (hm4 _ trivial),
      meromorphicOrderAt_shift (hm5 _ trivial), meromorphicOrderAt_shift (hm6 _ trivial),
      meromorphicOrderAt_shift (hm8 _ trivial), meromorphicOrderAt_shift (hm9 _ trivial),
      meromorphicOrderAt_shift (hm10 _ trivial)] at hord
    simpa only [add_assoc] using hord
  have he0 : e = 0 := by
    by_contra hne
    have hpos : 0 < e := lt_of_le_of_ne he_nonneg (Ne.symm hne)
    have hcast : ∀ r : ℝ, (1 : ℂ) + (r : ℂ) = ((1 + r : ℝ) : ℂ) := fun r => by push_cast; rfl
    simp only [hcast] at hshift_ord
    rw [(hL1_gt _ (by linarith)).1, (hL2_gt _ (by linarith)).2,
      (hL3_gt _ (by linarith)).1, (hL4_gt _ (by linarith)).2,
      hL5_gt _ (by linarith), hL6_gt _ (by linarith),
      hL7_t (fun _ => rfl), hL8_gt _ (by linarith),
      hL9_gt _ (by linarith), hL10_gt _ (by linarith)] at hshift_ord
    simp only [← WithTop.coe_add, WithTop.coe_eq_coe] at hshift_ord
    omega
  subst he0
  simp only [mul_zero, zero_div, Complex.ofReal_zero, add_zero] at hshift_ord
  have hx_eq_x0 : ∀ v, v ∉ S → heckeLocalVal F x v = heckeLocalVal F x₀ v := fun v hv => by
    simpa using hx_val v (hx₀_unr v hv)
  have hm_eq_m0 : ∀ v, v ∉ S → heckeLocalVal F m v = heckeLocalVal F m₀ v := fun v hv => by
    simpa [hem_eq] using hm_val v (hm₀_unr v hv)
  by_cases hx0_triv : x₀.IsTrivial
  · refine ⟨m₀, hm₀_u, ?_⟩
    have hRm := (hL.twist_dual_compat.2.2.1 F 6 (contragredientSubmodule V_R) (contragredientSubmodule W_R)
      hRd.1 hRd.2.1).2.2.2 m₀ hm₀_u
    refine hL.isobaric_uniqueness.1 F 6
      (twistSubmodule m₀ (contragredientSubmodule V_R)) (twistSubmodule m₀ (contragredientSubmodule W_R))
      V_R W_R S (fun v i => heckeLocalVal F m₀ v * α_d v i) α
      hRm.1 hRm.2.1 hcusp hunit
      (fun v hv => hRm.2.2 v (α_d v) (hm₀_unr v hv) (hα_d v hv)) hα ?_
    intro v hv
    obtain ⟨hbv, hmv, W_v, B_v, m_u, hBc, hBp, hm_u, hWsd, hsp⟩ := hsplit v hv
    have hx0_1 : heckeLocalVal F x₀ v = 1 :=
      heckeLocalVal_eq_of_atPlace ⟨hx₀_unr v hv, fun _ _ => congrArg Units.val (hx0_triv _)⟩
    have hbm : heckeLocalVal F b v = heckeLocalVal F m v := by
      have h1 := hx_eq_x0 v hv
      rw [heckeLocalVal_mul hbv (heckeChar_inv_unramified hmv), heckeLocalVal_inv hmv, hx0_1] at h1
      have hm_ne := heckeLocalVal_ne_zero hmv
      calc heckeLocalVal F b v = (heckeLocalVal F b v * (heckeLocalVal F m v)⁻¹) * heckeLocalVal F m v := by
            rw [mul_assoc, inv_mul_cancel₀ hm_ne, mul_one]
        _ = 1 * heckeLocalVal F m v := by rw [h1]
        _ = heckeLocalVal F m v := one_mul _
    have hB_sd : vl (dualL B_v) * ch m_u = vl B_v := by
      obtain ⟨u₁, t₁, rfl, ht₁⟩ := Rank6BigImage.SpectraAux.exists_cons_of_card_succ hBc
      obtain ⟨u₂, t₂, rfl, ht₂⟩ := Rank6BigImage.SpectraAux.exists_cons_of_card_succ ht₁
      rw [Multiset.card_eq_zero] at ht₂; subst ht₂
      have hm_prod : m_u = u₁ * u₂ := Units.ext (by rw [hm_u, ← hbm, ← hBp]; simp)
      rw [hm_prod]
      simp only [Rank6BigImage.SpectraAux.dualL_cons, Rank6BigImage.SpectraAux.dualL_zero,
        Rank6BigImage.SpectraAux.vl_cons, Rank6BigImage.SpectraAux.vl_zero, add_zero,
        Rank6BigImage.SpectraAux.ch_mul]
      linear_combination ch u₂ * Rank6BigImage.SpectraAux.ch_mul_inv u₁ +
        ch u₁ * Rank6BigImage.SpectraAux.ch_mul_inv u₂
    have hR_sd : vl ((dualL (W_v + B_v)).map (m_u * ·)) = vl (W_v + B_v) := by
      rw [Rank6BigImage.SpectraAux.vl_map_mul, show dualL (W_v + B_v) = dualL W_v + dualL B_v by simp [dualL],
        Rank6BigImage.SpectraAux.vl_add, Rank6BigImage.SpectraAux.vl_add, mul_add, mul_comm (ch m_u),
        hWsd, mul_comm (ch m_u), hB_sd]
    have hmeq : (dualL (W_v + B_v)).map (m_u * ·) = W_v + B_v := by
      have := multiset_eq_of_vlist_sum_eq ({()} : Finset Unit) ({()} : Finset Unit)
        (fun _ => (dualL (W_v + B_v)).map (m_u * ·)) (fun _ => W_v + B_v) (by simpa using hR_sd)
      simpa using this
    have h1 : stdSpectrum (fun i => heckeLocalVal F m₀ v * α_d v i) =
        ((dualL (W_v + B_v)).map (m_u * ·)).map Units.val := by
      have hstd_d : stdSpectrum (α_d v) = (dualL (W_v + B_v)).map Units.val := by
        have hd : stdSpectrum (α_d v) = (stdSpectrum (α v)).map Inv.inv := by
          unfold stdSpectrum α_d; rw [Multiset.map_coe, List.map_ofFn]; rfl
        rw [hd, hsp, Multiset.map_map, dualL, Multiset.map_map]; congr 1; ext u; simp
      have htw : stdSpectrum (fun i => heckeLocalVal F m₀ v * α_d v i) =
          twistSpectrum (heckeLocalVal F m₀ v) (stdSpectrum (α_d v)) := by
        unfold stdSpectrum twistSpectrum; rw [Multiset.map_coe, List.map_ofFn]; rfl
      rw [htw, hstd_d, ← hm_eq_m0 v hv, ← hm_u, twistSpectrum, Multiset.map_map, Multiset.map_map]; rfl
    rw [h1, hmeq, ← hsp]
  · have hneg4 : meromorphicOrderAt L1 1 < (0 : ℤ) ∨ meromorphicOrderAt L2 1 < (0 : ℤ) ∨
        meromorphicOrderAt L3 1 < (0 : ℤ) ∨ meromorphicOrderAt L4 1 < (0 : ℤ) := by
      by_contra hall
      push Not at hall
      rcases hall with ⟨h1ge, h2ge, h3ge, h4ge⟩
      have h10 : meromorphicOrderAt L1 1 = (0 : ℤ) := le_antisymm hL1_le h1ge
      have h20 : meromorphicOrderAt L2 1 = (0 : ℤ) := le_antisymm hL2_le h2ge
      have h30 : meromorphicOrderAt L3 1 = (0 : ℤ) := le_antisymm hL3_le h3ge
      have h40 : meromorphicOrderAt L4 1 = (0 : ℤ) := le_antisymm hL4_le h4ge
      have h50 : meromorphicOrderAt L5 1 = (0 : ℤ) := hL5_nt hx0_triv
      have h70 : meromorphicOrderAt L7 1 = (-1 : ℤ) := hL7_t (fun _ => rfl)
      have h9le : meromorphicOrderAt L9 1 ≤ (0 : ℤ) := by
        by_cases hi : IsAutomorphicIso F 6 (twistSubmodule c5.inv (contragredientSubmodule V_R))
            (twistSubmodule c5.inv (contragredientSubmodule W_R))
            (contragredientSubmodule V_R) (contragredientSubmodule W_R)
        · rw [hL9_iso hi]; exact WithTop.coe_le_coe.mpr (by omega)
        · rw [hL9_niso hi]
      have h8le : meromorphicOrderAt L8 1 ≤ (0 : ℤ) := by
        by_cases ht : c8.IsTrivial
        · rw [hL8_t ht]; exact WithTop.coe_le_coe.mpr (by omega)
        · rw [hL8_nt ht]
      by_cases hc6t : c6.IsTrivial
      · have h6m1 : meromorphicOrderAt L6 1 = (-1 : ℤ) := hL6_t hc6t
        have h10m1 : meromorphicOrderAt L10 1 = (-1 : ℤ) := by
          apply hL10_iso
          have hc6i : c6.inv.IsTrivial := fun z => by
            change (c6 z)⁻¹ = 1; rw [hc6t z]; simp
          rw [twistSubmodule_of_trivial hc6i, twistSubmodule_of_trivial hc6i]
          exact (hL.twist_dual_compat.2.2.2 F 6
            (contragredientSubmodule V_R) (contragredientSubmodule W_R)
            (contragredientSubmodule V_R) (contragredientSubmodule W_R)).1 hRd.1.1
        rw [h10, h20, h30, h40, h50, h6m1, h70, h10m1] at hshift_ord
        cases h8 : meromorphicOrderAt L8 1 with
        | top => rw [h8] at h8le; exact absurd h8le (by simp)
        | coe a8 =>
          cases h9 : meromorphicOrderAt L9 1 with
          | top => rw [h9] at h9le; exact absurd h9le (by simp)
          | coe a9 =>
            rw [h8, h9] at hshift_ord
            rw [h8, WithTop.coe_le_coe] at h8le; rw [h9, WithTop.coe_le_coe] at h9le
            simp only [← WithTop.coe_add, WithTop.coe_eq_coe] at hshift_ord; omega
      · have h60 : meromorphicOrderAt L6 1 = (0 : ℤ) := hL6_nt hc6t
        have h10le : meromorphicOrderAt L10 1 ≤ (0 : ℤ) := by
          by_cases hi : IsAutomorphicIso F 6 (twistSubmodule c6.inv (contragredientSubmodule V_R))
              (twistSubmodule c6.inv (contragredientSubmodule W_R))
              (contragredientSubmodule V_R) (contragredientSubmodule W_R)
          · rw [hL10_iso hi]; exact WithTop.coe_le_coe.mpr (by omega)
          · rw [hL10_niso hi]
        rw [h10, h20, h30, h40, h50, h60, h70] at hshift_ord
        cases h8 : meromorphicOrderAt L8 1 with
        | top => rw [h8] at h8le; exact absurd h8le (by simp)
        | coe a8 =>
          cases h9 : meromorphicOrderAt L9 1 with
          | top => rw [h9] at h9le; exact absurd h9le (by simp)
          | coe a9 =>
            cases h10' : meromorphicOrderAt L10 1 with
            | top => rw [h10'] at h10le; exact absurd h10le (by simp)
            | coe a10 =>
              rw [h8, h9, h10'] at hshift_ord
              rw [h8, WithTop.coe_le_coe] at h8le; rw [h9, WithTop.coe_le_coe] at h9le
              rw [h10', WithTop.coe_le_coe] at h10le
              simp only [← WithTop.coe_add, WithTop.coe_eq_coe] at hshift_ord; omega
    rcases hneg4 with h1 | h2 | h3 | h4
    · exact ⟨c1.inv, heckeChar_inv_unitary hc1_u, sym2_or_ext2_pole_gives_multiplier hL (by omega) hcusp hunit hcc hα hc1_u hc1_unr
        (Or.inl ⟨L1, hL1_c.toIsEulerContinuationAt 1, h1⟩)⟩
    · exact ⟨c2, hc2_u, dual_sym2_or_ext2_pole_gives_multiplier hL (by omega) hcusp hunit hcc hα hc2_u hc2_unr
        (Or.inr ⟨L2, hL2_c.toIsEulerContinuationAt 1, h2⟩)⟩
    · exact ⟨c3, hc3_u, dual_sym2_or_ext2_pole_gives_multiplier hL (by omega) hcusp hunit hcc hα hc3_u hc3_unr
        (Or.inl ⟨L3, hL3_c.toIsEulerContinuationAt 1, h3⟩)⟩
    · exact ⟨c4.inv, heckeChar_inv_unitary hc4_u, sym2_or_ext2_pole_gives_multiplier hL (by omega) hcusp hunit hcc hα hc4_u hc4_unr
        (Or.inr ⟨L4, hL4_c.toIsEulerContinuationAt 1, h4⟩)⟩

theorem prop3_2_rank6_unitary_ordinary_multiplier
    (hL : AutomorphicLInputs)
    {F : Type} [Field F] [NumberField F]
    {V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)} {ω_R b m : HeckeChar F}
    {S : Finset (HeightOneSpectrum (𝓞 F))} {α : SatakeFamily F 6}
    (hcusp : IsCuspidalAutomorphicRep F 6 V_R W_R)
    (hunit : IsUnitaryAutomorphicRep F 6 V_R W_R)
    (hcc : HasCentralCharacter F 6 V_R W_R ω_R)
    (hω_unit : IsUnitaryHeckeChar ω_R)
    (hα : IsSatakeFamilyOf F 6 V_R W_R S α)
    (hdet : ∀ x, (ω_R.mul ω_R) x = ((m.npow 6).mul ((b.mul m.inv).npow 2)) x)
    (hsplit : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      IsHeckeCharUnramifiedAt b v ∧ IsHeckeCharUnramifiedAt m v ∧
      ∃ (W_v B_v : Multiset ℂˣ) (m_u : ℂˣ),
        B_v.card = 2 ∧ (B_v.prod : ℂ) = heckeLocalVal F b v ∧
        (m_u : ℂ) = heckeLocalVal F m v ∧
        vl (dualL W_v) * ch m_u = vl W_v ∧
        stdSpectrum (α v) = (W_v + B_v).map Units.val) :
    ∃ d : HeckeChar F, IsUnitaryHeckeChar d ∧ IsOrdinaryMultiplier F 6 V_R W_R d := by
  obtain ⟨x₀, e, hx₀_u, hx_mod, hx_unr, hx_val⟩ := hL.hecke_modulus_decomp F (b.mul m.inv)
  obtain ⟨m₀, e_m, hm₀_u, hm_mod, hm_unr, hm_val⟩ := hL.hecke_modulus_decomp F m
  have hem_eq : e_m = -e / 3 := by
    obtain ⟨z, hz1⟩ := exists_ideleNorm_gt_one F
    have hz_pos : 0 < ideleNorm F z := by linarith
    rcases hx_mod with ⟨x₁, hx₁_u, hx₁_eq⟩
    rcases hm_mod with ⟨m₁, hm₁_u, hm₁_eq⟩
    have hnorm_det := congr_arg (fun u : ℂˣ => ‖(u : ℂ)‖) (hdet z)
    have hlhs : ‖((ω_R.mul ω_R) z : ℂ)‖ = 1 := by
      change ‖(ω_R z : ℂ) * (ω_R z : ℂ)‖ = 1; rw [norm_mul, hω_unit z, mul_one]
    have hnorm_m : ‖(m z : ℂ)‖ = (ideleNorm F z) ^ e_m := by
      rw [hm₁_eq z, norm_mul, hm₁_u z, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hz_pos]; simp
    have hnorm_x : ‖((b.mul m.inv) z : ℂ)‖ = (ideleNorm F z) ^ e := by
      rw [hx₁_eq z, norm_mul, hx₁_u z, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hz_pos]; simp
    have hrhs : ‖(((m.npow 6).mul ((b.mul m.inv).npow 2)) z : ℂ)‖ =
        (ideleNorm F z) ^ (6 * e_m + 2 * e) := by
      have h6 : ‖((m.npow 6) z : ℂ)‖ = ‖(m z : ℂ)‖ ^ 6 := by
        simp [HeckeChar.npow, HeckeChar.mul, trivialHeckeChar, pow_succ]
      have h2 : ‖(((b.mul m.inv).npow 2) z : ℂ)‖ = ‖((b.mul m.inv) z : ℂ)‖ ^ 2 := by
        simp [HeckeChar.npow, HeckeChar.mul, trivialHeckeChar, pow_succ]
      change ‖((m.npow 6) z : ℂ) * (((b.mul m.inv).npow 2) z : ℂ)‖ = _
      rw [norm_mul, h6, h2, hnorm_m, hnorm_x,
        ← Real.rpow_natCast _ 6, ← Real.rpow_mul (le_of_lt hz_pos),
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hz_pos),
        ← Real.rpow_add hz_pos]
      congr 1; ring
    rw [hlhs, hrhs] at hnorm_det
    have hpow0 : (ideleNorm F z) ^ (6 * e_m + 2 * e) = (ideleNorm F z) ^ (0 : ℝ) := by
      rw [Real.rpow_zero]; exact hnorm_det.symm
    have hinj := (Real.strictMono_rpow_of_base_gt_one hz1).injective hpow0
    linarith
  rcases le_or_gt 0 e with he_ge | he_lt
  · exact prop3_2_rank6_nonneg hL hcusp hunit hcc hα hx₀_u hm₀_u hx_unr hm_unr
      hx_val hm_val hem_eq he_ge hsplit
  · have hRd := hL.twist_dual_compat.2.2.1 F 6 V_R W_R hcusp hunit
    have hcc_d : HasCentralCharacter F 6 (contragredientSubmodule V_R) (contragredientSubmodule W_R) ω_R.inv :=
      (hL.twist_dual_compat.2.1 F 6 V_R W_R ω_R m hcc).1
    let α_d : SatakeFamily F 6 := fun v i => (α v i)⁻¹
    have hα_d : IsSatakeFamilyOf F 6 (contragredientSubmodule V_R) (contragredientSubmodule W_R) S α_d :=
      fun v hv => hRd.2.2.1 v (α v) (hα v hv)
    have hx_inv_unr : ∀ v, IsHeckeCharUnramifiedAt (b.inv.mul m.inv.inv) v ↔ IsHeckeCharUnramifiedAt x₀.inv v := by
      intro v
      have hEq : b.inv.mul m.inv.inv = (b.mul m.inv).inv :=
        heckeChar_ext fun g => by change (b g)⁻¹ * ((m g)⁻¹)⁻¹ = (b g * (m g)⁻¹)⁻¹; simp [mul_comm]
      rw [hEq]
      constructor
      · intro h; exact heckeChar_inv_unramified ((hx_unr v).mp (by
          intro u hu hu'; have := h u hu hu'; simpa [HeckeChar.inv] using this))
      · intro h; exact heckeChar_inv_unramified ((hx_unr v).mpr (by
          intro u hu hu'; have := h u hu hu'; simpa [HeckeChar.inv] using this))
    have hm_inv_unr : ∀ v, IsHeckeCharUnramifiedAt m.inv v ↔ IsHeckeCharUnramifiedAt m₀.inv v := by
      intro v; constructor
      · intro h; exact heckeChar_inv_unramified ((hm_unr v).mp (by
          intro u hu hu'; have := h u hu hu'; simpa [HeckeChar.inv] using this))
      · intro h; exact heckeChar_inv_unramified ((hm_unr v).mpr (by
          intro u hu hu'; have := h u hu hu'; simpa [HeckeChar.inv] using this))
    have hx_inv_val : ∀ v, IsHeckeCharUnramifiedAt x₀.inv v →
        heckeLocalVal F (b.inv.mul m.inv.inv) v =
          heckeLocalVal F x₀.inv v * (placeNorm F v : ℂ) ^ (-((-e : ℝ) : ℂ)) := by
      intro v hv
      have hv0 : IsHeckeCharUnramifiedAt x₀ v := by
        intro u hu hu'; have := hv u hu hu'; simpa [HeckeChar.inv] using this
      have hEq : b.inv.mul m.inv.inv = (b.mul m.inv).inv :=
        heckeChar_ext fun g => by change (b g)⁻¹ * ((m g)⁻¹)⁻¹ = (b g * (m g)⁻¹)⁻¹; simp [mul_comm]
      rw [hEq, heckeLocalVal_inv ((hx_unr v).mpr hv0), hx_val v hv0, mul_inv,
        heckeLocalVal_inv hv0, Complex.ofReal_neg, ← Complex.cpow_neg]
    have hm_inv_val : ∀ v, IsHeckeCharUnramifiedAt m₀.inv v →
        heckeLocalVal F m.inv v =
          heckeLocalVal F m₀.inv v * (placeNorm F v : ℂ) ^ (-((-e_m : ℝ) : ℂ)) := by
      intro v hv
      have hv0 : IsHeckeCharUnramifiedAt m₀ v := by
        intro u hu hu'; have := hv u hu hu'; simpa [HeckeChar.inv] using this
      rw [heckeLocalVal_inv ((hm_unr v).mpr hv0), hm_val v hv0, mul_inv,
        heckeLocalVal_inv hv0, Complex.ofReal_neg, ← Complex.cpow_neg]
    have hsplit_d : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
        IsHeckeCharUnramifiedAt b.inv v ∧ IsHeckeCharUnramifiedAt m.inv v ∧
        ∃ (W_v B_v : Multiset ℂˣ) (m_u : ℂˣ),
          B_v.card = 2 ∧ (B_v.prod : ℂ) = heckeLocalVal F b.inv v ∧
          (m_u : ℂ) = heckeLocalVal F m.inv v ∧
          vl (dualL W_v) * ch m_u = vl W_v ∧
          stdSpectrum (α_d v) = (W_v + B_v).map Units.val := by
      intro v hv
      obtain ⟨hbv, hmv, W_v, B_v, m_u, hBc, hBp, hm_u, hWsd, hsp⟩ := hsplit v hv
      refine ⟨heckeChar_inv_unramified hbv, heckeChar_inv_unramified hmv,
        dualL W_v, dualL B_v, m_u⁻¹, by simp [dualL, hBc], ?_, ?_, ?_, ?_⟩
      · have hprodD : (dualL B_v).prod = B_v.prod⁻¹ := by
          clear hBc hBp hWsd hsp
          induction B_v using Multiset.induction_on with
          | empty => simp [dualL]
          | cons a s ih =>
            rw [Rank6BigImage.SpectraAux.dualL_cons, Multiset.prod_cons, ih,
              Multiset.prod_cons, mul_inv, mul_comm]
        rw [hprodD, Units.val_inv_eq_inv_val, hBp, heckeLocalVal_inv hbv]
      · rw [Units.val_inv_eq_inv_val, hm_u, heckeLocalVal_inv hmv]
      · have hdd : dualL (dualL W_v) = W_v := by simp [dualL, Multiset.map_map]
        rw [hdd]
        have h1 := congrArg (· * ch m_u⁻¹) hWsd
        simpa [mul_assoc, Rank6BigImage.SpectraAux.ch_mul_inv] using h1.symm
      · have hd : stdSpectrum (α_d v) = (stdSpectrum (α v)).map Inv.inv := by
          unfold stdSpectrum α_d; rw [Multiset.map_coe, List.map_ofFn]; rfl
        rw [hd, hsp, Multiset.map_map, Multiset.map_add, dualL, dualL,
          Multiset.map_add, Multiset.map_map, Multiset.map_map]
        congr 1 <;> (congr 1; ext u; simp)
    obtain ⟨d', hd'_u, hd'⟩ := prop3_2_rank6_nonneg hL hRd.1 hRd.2.1 hcc_d hα_d
      (heckeChar_inv_unitary hx₀_u) (heckeChar_inv_unitary hm₀_u)
      hx_inv_unr hm_inv_unr hx_inv_val hm_inv_val
      (by linarith) (by linarith) hsplit_d
    refine ⟨d'.inv, heckeChar_inv_unitary hd'_u, ?_⟩
    unfold IsOrdinaryMultiplier at hd' ⊢
    rw [contragredientSubmodule_involutive, contragredientSubmodule_involutive] at hd'
    have hcontr := (hL.twist_dual_compat.2.2.2 F 6 _ _ _ _).2.1
      ((hL.twist_dual_compat.2.2.2 F 6 V_R W_R V_R W_R).2.2.1 d' hcusp.1) hRd.1.1 hd'
    rwa [contragredientSubmodule_twist, contragredientSubmodule_twist,
        contragredientSubmodule_involutive, contragredientSubmodule_involutive] at hcontr

theorem prop3_2_rank6_ordinary_multiplier
    (hL : AutomorphicLInputs)
    {F : Type} [Field F] [NumberField F]
    {V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)} {ω_R b m : HeckeChar F}
    {S : Finset (HeightOneSpectrum (𝓞 F))} {α : SatakeFamily F 6}
    (hcusp : IsCuspidalAutomorphicRep F 6 V_R W_R)
    (hunit : IsUnitaryAutomorphicRep F 6 V_R W_R)
    (hcc : HasCentralCharacter F 6 V_R W_R ω_R)
    (hω_unit : IsUnitaryHeckeChar ω_R)
    (hα : IsSatakeFamilyOf F 6 V_R W_R S α)
    (hdet : ∀ x, (ω_R.mul ω_R) x = ((m.npow 6).mul ((b.mul m.inv).npow 2)) x)
    (hsplit : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      IsHeckeCharUnramifiedAt b v ∧ IsHeckeCharUnramifiedAt m v ∧
      ∃ (W_v B_v : Multiset ℂˣ) (m_u : ℂˣ),
        B_v.card = 2 ∧ (B_v.prod : ℂ) = heckeLocalVal F b v ∧
        (m_u : ℂ) = heckeLocalVal F m v ∧
        vl (dualL W_v) * ch m_u = vl W_v ∧
        stdSpectrum (α v) = (W_v + B_v).map Units.val) :
    ∃ d : HeckeChar F, IsOrdinaryMultiplier F 6 V_R W_R d := by
  obtain ⟨d, _, hd⟩ := prop3_2_rank6_unitary_ordinary_multiplier hL hcusp hunit hcc hω_unit hα hdet hsplit
  exact ⟨d, hd⟩

/-! ### 2. Section 7.1, Eq. (7.1): Exclusion of Parallel Triples `R = A + u A` -/

theorem sec7_1_parallel_nonneg
    (hL : AutomorphicLInputs)
    {F : Type} [Field F] [NumberField F]
    {V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)} {ω_R a u a₀ u₀ : HeckeChar F} {e e_a : ℝ}
    {S : Finset (HeightOneSpectrum (𝓞 F))} {α : SatakeFamily F 6}
    (hcusp : IsCuspidalAutomorphicRep F 6 V_R W_R)
    (hunit : IsUnitaryAutomorphicRep F 6 V_R W_R)
    (hcc : HasCentralCharacter F 6 V_R W_R ω_R)
    (hα : IsSatakeFamilyOf F 6 V_R W_R S α)
    (ha₀_u : IsUnitaryHeckeChar a₀) (hu₀_u : IsUnitaryHeckeChar u₀)
    (ha_unr : ∀ v, IsHeckeCharUnramifiedAt a v ↔ IsHeckeCharUnramifiedAt a₀ v)
    (hu_unr : ∀ v, IsHeckeCharUnramifiedAt u v ↔ IsHeckeCharUnramifiedAt u₀ v)
    (ha_val : ∀ v, IsHeckeCharUnramifiedAt a₀ v →
      heckeLocalVal F a v = heckeLocalVal F a₀ v * (placeNorm F v : ℂ) ^ (-e_a : ℂ))
    (hu_val : ∀ v, IsHeckeCharUnramifiedAt u₀ v →
      heckeLocalVal F u v = heckeLocalVal F u₀ v * (placeNorm F v : ℂ) ^ (-e : ℂ))
    (hea_eq : e_a = -(3 * e / 2)) (he_nonneg : 0 ≤ e)
    (hω₀_eq : e = 0 → ∀ x, ω_R x = ((a₀.mul a₀).mul (u₀.npow 3)) x)
    (hu₀_inf : e = 0 → HasInfiniteOrder u₀)
    (hno_st : ∀ χ : HeckeChar F, IsUnitaryHeckeChar χ → ¬ χ.IsTrivial →
      ¬ IsAutomorphicIso F 6 (twistSubmodule χ V_R) (twistSubmodule χ W_R) V_R W_R)
    (hsplit : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      IsHeckeCharUnramifiedAt a v ∧ IsHeckeCharUnramifiedAt u v ∧
      ∃ (A_v : Multiset ℂˣ) (u_v : ℂˣ),
        A_v.card = 3 ∧ (A_v.prod : ℂ) = heckeLocalVal F a v ∧
        (u_v : ℂ) = heckeLocalVal F u v ∧
        stdSpectrum (α v) = (A_v + A_v.map (u_v * ·)).map Units.val) :
    False := by
  let α_d : SatakeFamily F 6 := fun v i => (α v i)⁻¹
  have hRd := hL.twist_dual_compat.2.2.1 F 6 V_R W_R hcusp hunit
  have hα_d : IsSatakeFamilyOf F 6 (contragredientSubmodule V_R) (contragredientSubmodule W_R) S α_d :=
    fun v hv => hRd.2.2.1 v (α v) (hα v hv)
  have hq_pos : ∀ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}, 0 < placeNorm F v.1 := fun ⟨v, hv⟩ => by
    have h1 := (hL.ramanujan_fin F 6 V_R W_R hcusp hunit v (α v) (hα v hv)).1
    exact_mod_cast (by linarith : (0 : ℝ) < (placeNorm F v : ℝ))
  have ha₀_unr : ∀ v, v ∉ S → IsHeckeCharUnramifiedAt a₀ v := fun v hv => (ha_unr v).mp (hsplit v hv).1
  have hu₀_unr : ∀ v, v ∉ S → IsHeckeCharUnramifiedAt u₀ v := fun v hv => (hu_unr v).mp (hsplit v hv).2.1
  let c1 := a₀.inv
  let c2 := u₀.mul a₀.inv
  let c4 := u₀
  let c5 := u₀.npow 3
  let c6 := u₀.npow 4
  let c7 := u₀.npow 2
  have hc1_u : IsUnitaryHeckeChar c1 := heckeChar_inv_unitary ha₀_u
  have hc2_u : IsUnitaryHeckeChar c2 := heckeChar_mul_unitary hu₀_u (heckeChar_inv_unitary ha₀_u)
  have hc5_u : IsUnitaryHeckeChar c5 := heckeChar_npow_unitary hu₀_u 3
  have hc6_u : IsUnitaryHeckeChar c6 := heckeChar_npow_unitary hu₀_u 4
  have hc7_u : IsUnitaryHeckeChar c7 := heckeChar_npow_unitary hu₀_u 2
  have hc1_unr : ∀ v, v ∉ S → IsHeckeCharUnramifiedAt c1 v := fun v hv => heckeChar_inv_unramified (ha₀_unr v hv)
  have hc2_unr : ∀ v, v ∉ S → IsHeckeCharUnramifiedAt c2 v := fun v hv =>
    heckeChar_mul_unramified (hu₀_unr v hv) (heckeChar_inv_unramified (ha₀_unr v hv))
  have hc5_unr : ∀ v, v ∉ S → IsHeckeCharUnramifiedAt c5 v := fun v hv => heckeChar_npow_unramified (hu₀_unr v hv) 3
  have hc6_unr : ∀ v, v ∉ S → IsHeckeCharUnramifiedAt c6 v := fun v hv => heckeChar_npow_unramified (hu₀_unr v hv) 4
  have hc7_unr : ∀ v, v ∉ S → IsHeckeCharUnramifiedAt c7 v := fun v hv => heckeChar_npow_unramified (hu₀_unr v hv) 2
  obtain ⟨S_exc1, hS1_sub, hL1_all⟩ := hL.ext3_analytic F V_R W_R ω_R S α c1 hcusp hunit hcc hα hc1_u hc1_unr
  obtain ⟨S_exc2, hS2_sub, hL2_all⟩ := hL.ext3_analytic F V_R W_R ω_R S α c2 hcusp hunit hcc hα hc2_u hc2_unr
  classical
  let S' : Finset (HeightOneSpectrum (𝓞 F)) := S_exc1 ∪ S_exc2
  have hS_sub : S ⊆ S' := fun v hv => Finset.mem_union_left _ (hS1_sub hv)
  obtain ⟨L1, hL1_c, hL1_gt, _, hL1_hol⟩ := hL1_all S' Finset.subset_union_left
  obtain ⟨L2, hL2_c, hL2_gt, _, hL2_hol⟩ := hL2_all S' Finset.subset_union_right
  have hα' : IsSatakeFamilyOf F 6 V_R W_R S' α := fun v hv => hα v (fun h => hv (hS_sub h))
  have hα_d' : IsSatakeFamilyOf F 6 (contragredientSubmodule V_R) (contragredientSubmodule W_R) S' α_d :=
    fun v hv => hα_d v (fun h => hv (hS_sub h))
  have hu₀_unr' : ∀ v, v ∉ S' → IsHeckeCharUnramifiedAt u₀ v := fun v hv => hu₀_unr v (fun h => hv (hS_sub h))
  have hc5_unr' : ∀ v, v ∉ S' → IsHeckeCharUnramifiedAt c5 v := fun v hv => hc5_unr v (fun h => hv (hS_sub h))
  have hc6_unr' : ∀ v, v ∉ S' → IsHeckeCharUnramifiedAt c6 v := fun v hv => hc6_unr v (fun h => hv (hS_sub h))
  have hc7_unr' : ∀ v, v ∉ S' → IsHeckeCharUnramifiedAt c7 v := fun v hv => hc7_unr v (fun h => hv (hS_sub h))
  obtain ⟨L3, hL3_c, _, hL3_t, _⟩ :=
    hL.heckeL_order F S' (trivialHeckeChar F) (trivialHeckeChar_isUnitary F) (fun v _ => trivialHeckeChar_unramified F v)
  obtain ⟨L4, hL4_c, hL4_gt, _, hL4_nt⟩ := hL.heckeL_order F S' c4 hu₀_u hu₀_unr'
  obtain ⟨L5, hL5_c, hL5_gt, _, hL5_nt⟩ := hL.heckeL_order F S' c5 hc5_u hc5_unr'
  obtain ⟨L6, hL6_c, hL6_gt, _, hL6_nt⟩ := hL.heckeL_order F S' c6 hc6_u hc6_unr'
  obtain ⟨L7, hL7_c, hL7_gt, _, hL7_niso⟩ :=
    hL.rankinSelbergL_order F 6 (by omega) V_R W_R (contragredientSubmodule V_R) (contragredientSubmodule W_R)
      S' α α_d c7 hcusp hunit hRd.1 hRd.2.1 hα' hα_d' hc7_u hc7_unr'
  -- Local identity at `v ∉ S'` from `Section78_VListIdentities.eq7_1_parallel_triples`!
  have hloc : ∀ (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S'}) (s : ℂ),
      ext3LocalFactors F S' α c1 v (s + ((3 * e / 2 : ℝ) : ℂ)) *
      ext3LocalFactors F S' α c2 v (s + ((5 * e / 2 : ℝ) : ℂ)) =
      heckeLocalFactors F S' (trivialHeckeChar F) v s *
      heckeLocalFactors F S' c4 v (s + (e : ℂ)) *
      heckeLocalFactors F S' c5 v (s + ((3 * e : ℝ) : ℂ)) *
      heckeLocalFactors F S' c6 v (s + ((4 * e : ℝ) : ℂ)) *
      twistedRankinLocalFactors F S' α α_d c7 v (s + ((2 * e : ℝ) : ℂ)) := by
    intro ⟨v, hv'⟩ s
    have hv : v ∉ S := fun h => hv' (hS_sub h)
    obtain ⟨hav, huv, A_v, u_v, hAc, hAp, hu_v, hsp⟩ := hsplit v hv
    have hram := hL.ramanujan_fin F 6 V_R W_R hcusp hunit v (α v) (hα v hv)
    have h0 : ∀ i : Fin 6, α v i ≠ 0 := fun i hi => by
      have hpos : 0 < (placeNorm F v : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_pos_of_pos (by linarith [hram.1]) _
      have hlt := (hram.2 i).1; rw [hi, norm_zero] at hlt; linarith
    let αu : Fin 6 → ℂˣ := fun i => Units.mk0 (α v i) (h0 i)
    have hUeq : A_v + A_v.map (u_v * ·) = Multiset.ofList (List.ofFn αu) :=
      units_multiset_spectra_fin6 h0 hsp
    have hid := eq7_1_parallel_triples A_v u_v hAc
    dsimp only at hid
    have hvl_mul : ∀ A B : Multiset ℂˣ, vl A * vl B = vl (A.bind fun a => B.map (a * ·)) := by
      intro A B; induction A using Multiset.induction_on with
      | empty => simp [Rank6BigImage.SpectraAux.vl_zero]
      | cons x t ih =>
        rw [Rank6BigImage.SpectraAux.vl_cons, add_mul, ih, Multiset.cons_bind,
          Rank6BigImage.SpectraAux.vl_add, Rank6BigImage.SpectraAux.vl_map_mul]
    let R := A_v + A_v.map (u_v * ·)
    let D_m : Multiset ℂˣ := R.bind fun x => (dualL R).map (x * ·)
    have hsum :
        vl ((wedge 3 R).map (A_v.prod⁻¹ * ·)) +
        vl ((wedge 3 R).map ((u_v * A_v.prod⁻¹) * ·)) =
        vl ({(1 : ℂˣ)} : Multiset ℂˣ) + vl ({u_v} : Multiset ℂˣ) +
        vl ({u_v ^ 3} : Multiset ℂˣ) + vl ({u_v ^ 4} : Multiset ℂˣ) +
        vl (D_m.map ((u_v ^ 2) * ·)) := by
      have hch_vl : ∀ z : ℂˣ, ch z = vl ({z} : Multiset ℂˣ) := fun z => by simp [vl]
      simp only [Rank6BigImage.SpectraAux.vl_map_mul, ← hch_vl, Rank6BigImage.SpectraAux.ch_mul,
        Rank6BigImage.SpectraAux.ch_one, Rank6BigImage.SpectraAux.ch_pow]
      rw [(hvl_mul R (dualL R)).symm]
      have hid' : (1 + ch u_v) * (ch A_v.prod⁻¹ * vl (wedge 3 R)) =
          (1 + ch u_v) * (1 + ch u_v ^ 3) + ch u_v ^ 2 * (vl R * vl (dualL R)) := by
        simpa only [Rank6BigImage.SpectraAux.ch_pow] using hid
      linear_combination hid'
    have hprod := localEulerFactor_prod_eq_of_vlist_sum_eq
      (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 5))
      (fun i => if i = 0 then (wedge 3 R).map (A_v.prod⁻¹ * ·)
                else (wedge 3 R).map ((u_v * A_v.prod⁻¹) * ·))
      (fun j => match j with
        | 0 => {(1 : ℂˣ)} | 1 => {u_v} | 2 => {u_v ^ 3}
        | 3 => {u_v ^ 4} | 4 => D_m.map ((u_v ^ 2) * ·))
      (by simpa only [Fin.sum_univ_two, Fin.sum_univ_five, ↓reduceIte,
        Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, add_assoc] using hsum) (placeNorm F v) s
    simp only [Fin.prod_univ_two, Fin.prod_univ_five, ↓reduceIte,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] at hprod
    have hmap_tw : ∀ (z : ℂˣ) (M : Multiset ℂˣ),
        (M.map (z * ·)).map Units.val = twistSpectrum (z : ℂ) (M.map Units.val) := fun z M => by
      unfold twistSpectrum; rw [Multiset.map_map, Multiset.map_map]; rfl
    have hα_val : (fun i => (αu i : ℂ)) = α v := funext fun _ => rfl
    have hw3 : (wedge 3 R).map Units.val = ext3Spectrum (α v) := by
      change (wedge 3 (A_v + A_v.map (u_v * ·))).map Units.val = _
      rw [hUeq, ← ext3Spectrum_eq_wedge3_fin6 αu, hα_val]
    have hDm : D_m.map Units.val = rankinSpectrum (α v) (α_d v) := by
      change ((A_v + A_v.map (u_v * ·)).bind fun x => (dualL (A_v + A_v.map (u_v * ·))).map (x * ·)).map Units.val = _
      rw [hUeq, ← rankinSpectrum_eq_vlist_end αu, hα_val]; rfl
    simp only [hmap_tw, hw3, hDm, Multiset.map_singleton, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val, Units.val_one, hAp, hu_v] at hprod
    -- Rewrite shifts using `ha_val`, `hu_val`, `hea_eq`, and `localEulerFactor_shift`:
    have hq0 : (placeNorm F v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hq_pos ⟨v, hv⟩))
    have hav' := ha_val v (ha₀_unr v hv)
    have huv' := hu_val v (hu₀_unr v hv)
    have hsing : ∀ (c : ℂ) (r : ℝ),
        localEulerFactor {c * (placeNorm F v : ℂ) ^ (-r : ℂ)} (placeNorm F v) s =
        localEulerFactor {c} (placeNorm F v) (s + (r : ℂ)) := fun c r => by
      simpa [twistSpectrum] using localEulerFactor_shift {(1 : ℂ)} c (placeNorm F v) (hq_pos ⟨v, hv⟩) r s
    have hcp_inv : ∀ r : ℝ, ((placeNorm F v : ℂ) ^ (-r : ℂ))⁻¹ = (placeNorm F v : ℂ) ^ (r : ℂ) := fun r => by
      rw [← Complex.cpow_neg]; simp
    have ha_inv : (heckeLocalVal F a v)⁻¹ = heckeLocalVal F c1 v * (placeNorm F v : ℂ) ^ (-(3 * e / 2 : ℝ) : ℂ) := by
      rw [hav', mul_inv, hcp_inv, heckeLocalVal_inv (ha₀_unr v hv), hea_eq]
      congr 1; push_cast; ring
    have hua_inv : heckeLocalVal F u v * (heckeLocalVal F a v)⁻¹ =
        heckeLocalVal F c2 v * (placeNorm F v : ℂ) ^ (-(5 * e / 2 : ℝ) : ℂ) := by
      rw [huv', ha_inv, heckeLocalVal_mul (hu₀_unr v hv) (hc1_unr v hv)]
      have he2 : (placeNorm F v : ℂ) ^ (-e : ℂ) * (placeNorm F v : ℂ) ^ (-(3 * e / 2 : ℝ) : ℂ) =
          (placeNorm F v : ℂ) ^ (-(5 * e / 2 : ℝ) : ℂ) := by
        rw [← Complex.cpow_add _ _ hq0]; congr 1; push_cast; ring
      calc _ = (heckeLocalVal F u₀ v * heckeLocalVal F c1 v) *
              ((placeNorm F v : ℂ) ^ (-e : ℂ) * (placeNorm F v : ℂ) ^ (-(3 * e / 2 : ℝ) : ℂ)) := by ring
        _ = _ := by rw [he2]
    have hupow : ∀ k : ℕ, heckeLocalVal F u v ^ k =
        heckeLocalVal F (u₀.npow k) v * (placeNorm F v : ℂ) ^ (-((k : ℝ) * e : ℝ) : ℂ) := fun k => by
      rw [huv', mul_pow, heckeLocalVal_npow (hu₀_unr v hv) k]
      congr 1
      rw [← Complex.cpow_nat_mul]; congr 1; push_cast; ring
    have hu2 : heckeLocalVal F u v ^ 2 = heckeLocalVal F c7 v * (placeNorm F v : ℂ) ^ (-(2 * e : ℝ) : ℂ) := by
      simpa using hupow 2
    have hu3 : heckeLocalVal F u v ^ 3 = heckeLocalVal F c5 v * (placeNorm F v : ℂ) ^ (-(3 * e : ℝ) : ℂ) := by
      simpa using hupow 3
    have hu4 : heckeLocalVal F u v ^ 4 = heckeLocalVal F c6 v * (placeNorm F v : ℂ) ^ (-(4 * e : ℝ) : ℂ) := by
      simpa using hupow 4
    rw [hua_inv, ha_inv, hu2, hu3, hu4, huv'] at hprod
    rw [localEulerFactor_shift _ _ _ (hq_pos ⟨v, hv⟩),
        localEulerFactor_shift _ _ _ (hq_pos ⟨v, hv⟩),
        hsing, hsing, hsing,
        localEulerFactor_shift _ _ _ (hq_pos ⟨v, hv⟩)] at hprod
    simpa only [ext3LocalFactors, heckeLocalFactors, twistedRankinLocalFactors,
      heckeLocalVal_trivial, mul_assoc] using hprod
  -- Global meromorphic order identity at `s = 1`!
  have hshift_ord :
      meromorphicOrderAt L1 (1 + ((3 * e / 2 : ℝ) : ℂ)) +
      meromorphicOrderAt L2 (1 + ((5 * e / 2 : ℝ) : ℂ)) =
      meromorphicOrderAt L3 1 +
      meromorphicOrderAt L4 (1 + (e : ℂ)) +
      meromorphicOrderAt L5 (1 + ((3 * e : ℝ) : ℂ)) +
      meromorphicOrderAt L6 (1 + ((4 * e : ℝ) : ℂ)) +
      meromorphicOrderAt L7 (1 + ((2 * e : ℝ) : ℂ)) := by
    rcases hL1_c with ⟨hm1, σ1, he1⟩
    rcases hL2_c with ⟨hm2, σ2, he2⟩
    rcases hL3_c with ⟨hm3, σ3, he3⟩
    rcases hL4_c with ⟨hm4, σ4, he4⟩
    rcases hL5_c with ⟨hm5, σ5, he5⟩
    rcases hL6_c with ⟨hm6, σ6, he6⟩
    rcases hL7_c with ⟨hm7, σ7, he7⟩
    let σ : ℝ := max (max σ1 σ2) (max (max σ3 σ4) (max σ5 (max σ6 σ7)))
    have hre : ∀ (s : ℂ) (r : ℝ), (s + (r : ℂ)).re = s.re + r := fun s r => by simp
    have hord := meromorphicOrderAt_sum_eq_of_local_prod_eq (σ₀ := σ)
      (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 5))
      (fun i v s => if i = 0 then ext3LocalFactors F S' α c1 v (s + ((3 * e / 2 : ℝ) : ℂ))
                    else ext3LocalFactors F S' α c2 v (s + ((5 * e / 2 : ℝ) : ℂ)))
      (fun j v s => match j with
        | 0 => heckeLocalFactors F S' (trivialHeckeChar F) v s
        | 1 => heckeLocalFactors F S' c4 v (s + (e : ℂ))
        | 2 => heckeLocalFactors F S' c5 v (s + ((3 * e : ℝ) : ℂ))
        | 3 => heckeLocalFactors F S' c6 v (s + ((4 * e : ℝ) : ℂ))
        | 4 => twistedRankinLocalFactors F S' α α_d c7 v (s + ((2 * e : ℝ) : ℂ)))
      (fun i s => if i = 0 then L1 (s + ((3 * e / 2 : ℝ) : ℂ)) else L2 (s + ((5 * e / 2 : ℝ) : ℂ)))
      (fun j s => match j with
        | 0 => L3 s | 1 => L4 (s + (e : ℂ)) | 2 => L5 (s + ((3 * e : ℝ) : ℂ))
        | 3 => L6 (s + ((4 * e : ℝ) : ℂ)) | 4 => L7 (s + ((2 * e : ℝ) : ℂ)))
      isPreconnected_univ (Set.mem_univ (1 : ℂ)) (Set.subset_univ _)
      (fun i _ s _ => by fin_cases i <;> exact meromorphicAt_shift (by apply_assumption; trivial))
      (fun j _ s _ => by
        fin_cases j
        · exact hm3 s trivial
        · exact meromorphicAt_shift (hm4 _ trivial)
        · exact meromorphicAt_shift (hm5 _ trivial)
        · exact meromorphicAt_shift (hm6 _ trivial)
        · exact meromorphicAt_shift (hm7 _ trivial))
      (fun i _ s hs => by
        fin_cases i
        · exact he1 _ (by rw [hre]; linarith [le_max_left σ1 σ2, le_max_left (max σ1 σ2) (max (max σ3 σ4) (max σ5 (max σ6 σ7)))])
        · exact he2 _ (by rw [hre]; linarith [le_max_right σ1 σ2, le_max_left (max σ1 σ2) (max (max σ3 σ4) (max σ5 (max σ6 σ7)))]) )
      (fun j _ s hs => by
        fin_cases j
        · exact he3 _ (by linarith [le_max_left σ3 σ4, le_max_left (max σ3 σ4) (max σ5 (max σ6 σ7)), le_max_right (max σ1 σ2) (max (max σ3 σ4) (max σ5 (max σ6 σ7)))])
        · exact he4 _ (by rw [hre]; linarith [le_max_right σ3 σ4, le_max_left (max σ3 σ4) (max σ5 (max σ6 σ7)), le_max_right (max σ1 σ2) (max (max σ3 σ4) (max σ5 (max σ6 σ7)))])
        · exact he5 _ (by rw [hre]; linarith [le_max_left σ5 (max σ6 σ7), le_max_right (max σ3 σ4) (max σ5 (max σ6 σ7)), le_max_right (max σ1 σ2) (max (max σ3 σ4) (max σ5 (max σ6 σ7)))])
        · exact he6 _ (by rw [hre]; linarith [le_max_left σ6 σ7, le_max_right σ5 (max σ6 σ7), le_max_right (max σ3 σ4) (max σ5 (max σ6 σ7)), le_max_right (max σ1 σ2) (max (max σ3 σ4) (max σ5 (max σ6 σ7)))])
        · exact he7 _ (by rw [hre]; linarith [le_max_right σ6 σ7, le_max_right σ5 (max σ6 σ7), le_max_right (max σ3 σ4) (max σ5 (max σ6 σ7)), le_max_right (max σ1 σ2) (max (max σ3 σ4) (max σ5 (max σ6 σ7)))]) )
      (fun v s _ => by simpa only [Fin.prod_univ_two, Fin.prod_univ_five, ↓reduceIte,
        Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, mul_assoc] using hloc v s)
    simp only [Fin.sum_univ_two, Fin.sum_univ_five, ↓reduceIte,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      meromorphicOrderAt_shift (hm1 _ trivial), meromorphicOrderAt_shift (hm2 _ trivial),
      meromorphicOrderAt_shift (hm4 _ trivial), meromorphicOrderAt_shift (hm5 _ trivial),
      meromorphicOrderAt_shift (hm6 _ trivial), meromorphicOrderAt_shift (hm7 _ trivial)] at hord
    simpa only [add_assoc] using hord
  -- Case 1: `e > 0`!
  by_cases he0 : e = 0
  · subst he0
    have hu₀_i := hu₀_inf rfl
    have hω₀ := hω₀_eq rfl
    simp only [mul_zero, zero_div, Complex.ofReal_zero, add_zero] at hshift_ord
    have hnotq1 : ¬ (ω_R.mul (c1.mul c1)).IsNontrivialQuadratic := by
      intro hq
      have h6 : (u₀.npow 6).IsTrivial := fun x => by
        have hsq := hq.2 x
        have heq1 : (ω_R.mul (c1.mul c1)) x = (u₀.npow 3) x := by
          change ω_R x * ((a₀ x)⁻¹ * (a₀ x)⁻¹) = (u₀.npow 3) x
          rw [hω₀ x]
          change ((a₀ x * a₀ x) * (u₀.npow 3) x) * ((a₀ x)⁻¹ * (a₀ x)⁻¹) = (u₀.npow 3) x
          apply Units.ext; push_cast; field_simp [(a₀ x).ne_zero]
        have h33 : (u₀.npow 3) x * (u₀.npow 3) x = 1 := by
          change (ω_R.mul (c1.mul c1)) x * (ω_R.mul (c1.mul c1)) x = 1 at hsq
          rwa [heq1] at hsq
        simpa [HeckeChar.npow, HeckeChar.mul, trivialHeckeChar, mul_assoc] using h33
      exact hu₀_i 6 (by omega) h6
    have hnotq2 : ¬ (ω_R.mul (c2.mul c2)).IsNontrivialQuadratic := by
      intro hq
      have h10 : (u₀.npow 10).IsTrivial := fun x => by
        have hsq := hq.2 x
        have heq2 : (ω_R.mul (c2.mul c2)) x = (u₀.npow 5) x := by
          change ω_R x * ((u₀ x * (a₀ x)⁻¹) * (u₀ x * (a₀ x)⁻¹)) = (u₀.npow 5) x
          rw [hω₀ x]
          change ((a₀ x * a₀ x) * (u₀.npow 3) x) * ((u₀ x * (a₀ x)⁻¹) * (u₀ x * (a₀ x)⁻¹)) = (u₀.npow 5) x
          simp only [HeckeChar.npow, HeckeChar.mul, trivialHeckeChar, MonoidHom.mul_apply,
            MonoidHom.one_apply, one_mul]
          apply Units.ext; push_cast; field_simp [(a₀ x).ne_zero]
        have h55 : (u₀.npow 5) x * (u₀.npow 5) x = 1 := by
          change (ω_R.mul (c2.mul c2)) x * (ω_R.mul (c2.mul c2)) x = 1 at hsq
          rwa [heq2] at hsq
        simpa [HeckeChar.npow, HeckeChar.mul, trivialHeckeChar, mul_assoc] using h55
      exact hu₀_i 10 (by omega) h10
    have h1ge := hL1_hol hnotq1
    have h2ge := hL2_hol hnotq2
    have h40 : meromorphicOrderAt L4 1 = (0 : ℤ) :=
      hL4_nt (fun h => hu₀_i 1 le_rfl (by rwa [heckeChar_npow_one]))
    have h50 : meromorphicOrderAt L5 1 = (0 : ℤ) := hL5_nt (hu₀_i 3 (by omega))
    have h60 : meromorphicOrderAt L6 1 = (0 : ℤ) := hL6_nt (hu₀_i 4 (by omega))
    have h70 : meromorphicOrderAt L7 1 = (0 : ℤ) := by
      apply hL7_niso
      intro hiso
      have hcontr := (hL.twist_dual_compat.2.2.2 F 6 _ _ _ _).2.1
        ((hL.twist_dual_compat.2.2.2 F 6 _ _ ⊥ ⊥).2.2.1 c7.inv hRd.1.1) hRd.1.1 hiso
      rw [contragredientSubmodule_twist, contragredientSubmodule_twist,
          contragredientSubmodule_involutive, contragredientSubmodule_involutive,
          heckeChar_inv_inv] at hcontr
      exact hno_st c7 hc7_u (hu₀_i 2 (by omega)) hcontr
    rw [hL3_t (fun _ => rfl), h40, h50, h60, h70] at hshift_ord
    cases h1 : meromorphicOrderAt L1 1 with
    | top =>
      rw [h1] at hshift_ord; simp only [WithTop.top_add, ← WithTop.coe_add] at hshift_ord
      exact WithTop.top_ne_coe hshift_ord
    | coe a1 =>
      cases h2 : meromorphicOrderAt L2 1 with
      | top =>
        rw [h1, h2] at hshift_ord; simp only [WithTop.add_top, ← WithTop.coe_add] at hshift_ord
        exact WithTop.top_ne_coe hshift_ord
      | coe a2 =>
        rw [h1] at h1ge; rw [h2] at h2ge; rw [h1, h2] at hshift_ord
        have ha1 : (0 : ℤ) ≤ a1 := WithTop.coe_le_coe.mp (by simpa using h1ge)
        have ha2 : (0 : ℤ) ≤ a2 := WithTop.coe_le_coe.mp (by simpa using h2ge)
        simp only [← WithTop.coe_add, WithTop.coe_eq_coe] at hshift_ord
        omega
  · have hpos : 0 < e := lt_of_le_of_ne he_nonneg (Ne.symm he0)
    have hcast : ∀ r : ℝ, (1 : ℂ) + (r : ℂ) = ((1 + r : ℝ) : ℂ) := fun r => by push_cast; rfl
    simp only [hcast] at hshift_ord
    have h1ge := hL1_gt (1 + 3 * e / 2) (by linarith)
    have h2ge := hL2_gt (1 + 5 * e / 2) (by linarith)
    rw [hL3_t (fun _ => rfl), hL4_gt _ (by linarith), hL5_gt _ (by linarith),
      hL6_gt _ (by linarith), hL7_gt _ (by linarith)] at hshift_ord
    cases h1 : meromorphicOrderAt L1 ↑(1 + 3 * e / 2) with
    | top =>
      rw [h1] at hshift_ord; simp only [WithTop.top_add, ← WithTop.coe_add] at hshift_ord
      exact WithTop.top_ne_coe hshift_ord
    | coe a1 =>
      cases h2 : meromorphicOrderAt L2 ↑(1 + 5 * e / 2) with
      | top =>
        rw [h1, h2] at hshift_ord; simp only [WithTop.add_top, ← WithTop.coe_add] at hshift_ord
        exact WithTop.top_ne_coe hshift_ord
      | coe a2 =>
        rw [h1] at h1ge; rw [h2] at h2ge; rw [h1, h2] at hshift_ord
        have ha1 : (0 : ℤ) ≤ a1 := WithTop.coe_le_coe.mp (by simpa using h1ge)
        have ha2 : (0 : ℤ) ≤ a2 := WithTop.coe_le_coe.mp (by simpa using h2ge)
        simp only [← WithTop.coe_add, WithTop.coe_eq_coe] at hshift_ord
        omega

/-- Full §7.1 (7.1): exclusion of parallel triples `R = A + u A` for arbitrary sign of `e(u)`. -/
theorem sec7_1_exclude_parallel_triples
    (hL : AutomorphicLInputs)
    {F : Type} [Field F] [NumberField F]
    {V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)} {ω_R a u : HeckeChar F}
    {S : Finset (HeightOneSpectrum (𝓞 F))} {α : SatakeFamily F 6}
    (hcusp : IsCuspidalAutomorphicRep F 6 V_R W_R)
    (hunit : IsUnitaryAutomorphicRep F 6 V_R W_R)
    (hcc : HasCentralCharacter F 6 V_R W_R ω_R)
    (hω_u : IsUnitaryHeckeChar ω_R)
    (hα : IsSatakeFamilyOf F 6 V_R W_R S α)
    (hω_eq : ∀ x, ω_R x = ((a.mul a).mul (u.npow 3)) x)
    (hu_inf : HasInfiniteOrder u)
    (hno_st : ∀ χ : HeckeChar F, IsUnitaryHeckeChar χ → ¬ χ.IsTrivial →
      ¬ IsAutomorphicIso F 6 (twistSubmodule χ V_R) (twistSubmodule χ W_R) V_R W_R)
    (hsplit : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      IsHeckeCharUnramifiedAt a v ∧ IsHeckeCharUnramifiedAt u v ∧
      ∃ (A_v : Multiset ℂˣ) (u_v : ℂˣ),
        A_v.card = 3 ∧ (A_v.prod : ℂ) = heckeLocalVal F a v ∧
        (u_v : ℂ) = heckeLocalVal F u v ∧
        stdSpectrum (α v) = (A_v + A_v.map (u_v * ·)).map Units.val) :
    False := by
  obtain ⟨u₀, e, hu₀_u, hu_mod, hu_unr, hu_val⟩ := hL.hecke_modulus_decomp F u
  obtain ⟨a₀, e_a, ha₀_u, ha_mod, ha_unr, ha_val⟩ := hL.hecke_modulus_decomp F a
  have hea_eq : e_a = -(3 * e / 2) := by
    obtain ⟨z, hz1⟩ := exists_ideleNorm_gt_one F
    have hz_pos : 0 < ideleNorm F z := by linarith
    rcases hu_mod with ⟨u₁, hu₁_u, hu₁_eq⟩
    rcases ha_mod with ⟨a₁, ha₁_u, ha₁_eq⟩
    have hnorm := congrArg (fun x : ℂˣ => ‖(x : ℂ)‖) (hω_eq z)
    rw [hω_u z] at hnorm
    have hna : ‖(a z : ℂ)‖ = (ideleNorm F z) ^ e_a := by
      rw [ha₁_eq z, norm_mul, ha₁_u z, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hz_pos]; simp
    have hnu : ‖(u z : ℂ)‖ = (ideleNorm F z) ^ e := by
      rw [hu₁_eq z, norm_mul, hu₁_u z, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hz_pos]; simp
    have hrhs : ‖(((a.mul a).mul (u.npow 3)) z : ℂ)‖ = (ideleNorm F z) ^ (2 * e_a + 3 * e) := by
      have h3 : ‖((u.npow 3) z : ℂ)‖ = ‖(u z : ℂ)‖ ^ 3 := by
        simp [HeckeChar.npow, HeckeChar.mul, trivialHeckeChar, pow_succ]
      change ‖((a z : ℂ) * (a z : ℂ)) * ((u.npow 3) z : ℂ)‖ = _
      rw [norm_mul, norm_mul, h3, hna, hnu, ← sq,
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hz_pos),
        ← Real.rpow_natCast _ 3, ← Real.rpow_mul (le_of_lt hz_pos),
        ← Real.rpow_add hz_pos]
      congr 1; ring
    rw [hrhs] at hnorm
    have hpow0 : (ideleNorm F z) ^ (2 * e_a + 3 * e) = (ideleNorm F z) ^ (0 : ℝ) := by
      rw [Real.rpow_zero]; exact hnorm.symm
    have hinj := (Real.strictMono_rpow_of_base_gt_one hz1).injective hpow0
    linarith
  rcases lt_trichotomy 0 e with he_pos | he0 | he_neg
  · exact sec7_1_parallel_nonneg hL hcusp hunit hcc hα ha₀_u hu₀_u ha_unr hu_unr ha_val hu_val
      hea_eq (le_of_lt he_pos) (fun h => absurd h (ne_of_gt he_pos))
      (fun h => absurd h (ne_of_gt he_pos)) hno_st hsplit
  · subst he0
    -- `e = 0` and `e_a = 0`: `a` and `u` are ALREADY unitary themselves!
    have ha_u : IsUnitaryHeckeChar a := by
      rcases ha_mod with ⟨a₁, ha₁_u, ha₁_eq⟩
      intro z; rw [ha₁_eq z, hea_eq]; simp [ha₁_u z]
    have hu_u : IsUnitaryHeckeChar u := by
      rcases hu_mod with ⟨u₁, hu₁_u, hu₁_eq⟩
      intro z; rw [hu₁_eq z]; simp [hu₁_u z]
    exact sec7_1_parallel_nonneg hL hcusp hunit hcc hα ha_u hu_u (fun _ => Iff.rfl)
      (fun _ => Iff.rfl) (fun v _ => by simp [hea_eq]) (fun v _ => by simp)
      hea_eq le_rfl (fun _ => hω_eq) (fun _ => hu_inf) hno_st hsplit
  · -- `e < 0`: dualize `R ↦ R^∨`, `a ↦ a⁻¹`, `u ↦ u⁻¹` (`-e > 0`)!
    have hRd := hL.twist_dual_compat.2.2.1 F 6 V_R W_R hcusp hunit
    have hcc_d : HasCentralCharacter F 6 (contragredientSubmodule V_R) (contragredientSubmodule W_R) ω_R.inv :=
      (hL.twist_dual_compat.2.1 F 6 V_R W_R ω_R u hcc).1
    let α_d : SatakeFamily F 6 := fun v i => (α v i)⁻¹
    have hα_d : IsSatakeFamilyOf F 6 (contragredientSubmodule V_R) (contragredientSubmodule W_R) S α_d :=
      fun v hv => hRd.2.2.1 v (α v) (hα v hv)
    have ha_inv_unr : ∀ v, IsHeckeCharUnramifiedAt a.inv v ↔ IsHeckeCharUnramifiedAt a₀.inv v := by
      intro v; constructor
      · intro h; exact heckeChar_inv_unramified ((ha_unr v).mp (by
          intro x hx hx'; have := h x hx hx'; simpa [HeckeChar.inv] using this))
      · intro h; exact heckeChar_inv_unramified ((ha_unr v).mpr (by
          intro x hx hx'; have := h x hx hx'; simpa [HeckeChar.inv] using this))
    have hu_inv_unr : ∀ v, IsHeckeCharUnramifiedAt u.inv v ↔ IsHeckeCharUnramifiedAt u₀.inv v := by
      intro v; constructor
      · intro h; exact heckeChar_inv_unramified ((hu_unr v).mp (by
          intro x hx hx'; have := h x hx hx'; simpa [HeckeChar.inv] using this))
      · intro h; exact heckeChar_inv_unramified ((hu_unr v).mpr (by
          intro x hx hx'; have := h x hx hx'; simpa [HeckeChar.inv] using this))
    have ha_inv_val : ∀ v, IsHeckeCharUnramifiedAt a₀.inv v →
        heckeLocalVal F a.inv v = heckeLocalVal F a₀.inv v * (placeNorm F v : ℂ) ^ (-((-e_a : ℝ) : ℂ)) := by
      intro v hv
      have hv0 : IsHeckeCharUnramifiedAt a₀ v := by
        intro x hx hx'; have := hv x hx hx'; simpa [HeckeChar.inv] using this
      rw [heckeLocalVal_inv ((ha_unr v).mpr hv0), ha_val v hv0, mul_inv,
        heckeLocalVal_inv hv0, Complex.ofReal_neg, ← Complex.cpow_neg]
    have hu_inv_val : ∀ v, IsHeckeCharUnramifiedAt u₀.inv v →
        heckeLocalVal F u.inv v = heckeLocalVal F u₀.inv v * (placeNorm F v : ℂ) ^ (-((-e : ℝ) : ℂ)) := by
      intro v hv
      have hv0 : IsHeckeCharUnramifiedAt u₀ v := by
        intro x hx hx'; have := hv x hx hx'; simpa [HeckeChar.inv] using this
      rw [heckeLocalVal_inv ((hu_unr v).mpr hv0), hu_val v hv0, mul_inv,
        heckeLocalVal_inv hv0, Complex.ofReal_neg, ← Complex.cpow_neg]
    have hno_st_d : ∀ χ : HeckeChar F, IsUnitaryHeckeChar χ → ¬ χ.IsTrivial →
        ¬ IsAutomorphicIso F 6
            (twistSubmodule χ (contragredientSubmodule V_R))
            (twistSubmodule χ (contragredientSubmodule W_R))
            (contragredientSubmodule V_R) (contragredientSubmodule W_R) := by
      intro χ hχu hχnt h
      have hc := (hL.twist_dual_compat.2.2.2 F 6 _ _ _ _).2.1
        ((hL.twist_dual_compat.2.2.2 F 6 _ _ ⊥ ⊥).2.2.1 χ hRd.1.1) hRd.1.1 h
      rw [contragredientSubmodule_twist, contragredientSubmodule_twist,
          contragredientSubmodule_involutive, contragredientSubmodule_involutive] at hc
      exact hno_st χ.inv (heckeChar_inv_unitary hχu)
        (fun ht => hχnt fun z => by have := ht z; change (χ z)⁻¹ = 1 at this; exact inv_eq_one.mp this) hc
    have hsplit_d : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
        IsHeckeCharUnramifiedAt a.inv v ∧ IsHeckeCharUnramifiedAt u.inv v ∧
        ∃ (A_v : Multiset ℂˣ) (u_v : ℂˣ),
          A_v.card = 3 ∧ (A_v.prod : ℂ) = heckeLocalVal F a.inv v ∧
          (u_v : ℂ) = heckeLocalVal F u.inv v ∧
          stdSpectrum (α_d v) = (A_v + A_v.map (u_v * ·)).map Units.val := by
      intro v hv
      obtain ⟨hav, huv, A_v, u_v, hAc, hAp, hu_v, hsp⟩ := hsplit v hv
      refine ⟨heckeChar_inv_unramified hav, heckeChar_inv_unramified huv,
        dualL A_v, u_v⁻¹, by simp [dualL, hAc], ?_, ?_, ?_⟩
      · have hprodD : (dualL A_v).prod = A_v.prod⁻¹ := by
          clear hAc hAp hu_v hsp
          induction A_v using Multiset.induction_on with
          | empty => simp [dualL]
          | cons x s ih =>
            rw [Rank6BigImage.SpectraAux.dualL_cons, Multiset.prod_cons, ih,
              Multiset.prod_cons, mul_inv, mul_comm]
        rw [hprodD, Units.val_inv_eq_inv_val, hAp, heckeLocalVal_inv hav]
      · rw [Units.val_inv_eq_inv_val, hu_v, heckeLocalVal_inv huv]
      · have hd : stdSpectrum (α_d v) = (stdSpectrum (α v)).map Inv.inv := by
          unfold stdSpectrum α_d; rw [Multiset.map_coe, List.map_ofFn]; rfl
        rw [hd, hsp, Multiset.map_map, Multiset.map_add, Multiset.map_add,
          dualL, Multiset.map_map, Multiset.map_map, Multiset.map_map]
        congr 1
        · congr 1; ext x; simp
        · rw [Multiset.map_map]; congr 1; ext x; simp [mul_comm]
    exact sec7_1_parallel_nonneg hL hRd.1 hRd.2.1 hcc_d hα_d
      (heckeChar_inv_unitary ha₀_u) (heckeChar_inv_unitary hu₀_u) ha_inv_unr hu_inv_unr
      ha_inv_val hu_inv_val (by linarith) (by linarith)
      (fun h => absurd h (by linarith)) (fun h => absurd h (by linarith)) hno_st_d hsplit_d

/-! ### 3. Section 7.1, Eq. (7.2): Dual Triples with `a^2 = m^3` Impossible -/

theorem sec7_1_dual_triples_contra
    (hL : AutomorphicLInputs)
    {D : Type} [Field D] [NumberField D]
    {V_R W_R : Submodule ℂ (AdelicGL D 6 → ℂ)} {a m : HeckeChar D}
    {S : Finset (HeightOneSpectrum (𝓞 D))} {α : SatakeFamily D 6}
    (hcusp : IsCuspidalAutomorphicRep D 6 V_R W_R)
    (hunit : IsUnitaryAutomorphicRep D 6 V_R W_R)
    (ha_u : IsUnitaryHeckeChar a) (hm_u : IsUnitaryHeckeChar m)
    (hcc : HasCentralCharacter D 6 V_R W_R (m.npow 3))
    (hdet : ∀ x, (a.mul a) x = (m.npow 3) x)
    (hα : IsSatakeFamilyOf D 6 V_R W_R S α)
    (hsplit : ∀ w : HeightOneSpectrum (𝓞 D), w ∉ S →
      IsHeckeCharUnramifiedAt a w ∧ IsHeckeCharUnramifiedAt m w ∧
      ∃ (A_w : Multiset ℂˣ) (m_w : ℂˣ),
        A_w.card = 3 ∧ (A_w.prod : ℂ) = heckeLocalVal D a w ∧
        (m_w : ℂ) = heckeLocalVal D m w ∧
        stdSpectrum (α w) = (A_w + (dualL A_w).map (m_w * ·)).map Units.val) :
    False := by
  have ha_unr : ∀ w, w ∉ S → IsHeckeCharUnramifiedAt a w := fun w hw => (hsplit w hw).1
  have hm_unr : ∀ w, w ∉ S → IsHeckeCharUnramifiedAt m w := fun w hw => (hsplit w hw).2.1
  let ma := m.mul a.inv
  have hma_u : IsUnitaryHeckeChar ma := heckeChar_mul_unitary hm_u (heckeChar_inv_unitary ha_u)
  have hma_unr : ∀ w, w ∉ S → IsHeckeCharUnramifiedAt ma w := fun w hw =>
    heckeChar_mul_unramified (hm_unr w hw) (heckeChar_inv_unramified (ha_unr w hw))
  obtain ⟨S', hS_sub, hL3_all⟩ :=
    hL.ext3_analytic D V_R W_R (m.npow 3) S α a.inv hcusp hunit hcc hα
      (heckeChar_inv_unitary ha_u) (fun w hw => heckeChar_inv_unramified (ha_unr w hw))
  obtain ⟨L_ext3, hL3_c, _, _, hL3_hol⟩ := hL3_all S' le_rfl
  have hα' : IsSatakeFamilyOf D 6 V_R W_R S' α := fun w hw => hα w (fun h => hw (hS_sub h))
  have hm_unr' : ∀ w, w ∉ S' → IsHeckeCharUnramifiedAt m w := fun w hw => hm_unr w (fun h => hw (hS_sub h))
  have hma_unr' : ∀ w, w ∉ S' → IsHeckeCharUnramifiedAt ma w := fun w hw => hma_unr w (fun h => hw (hS_sub h))
  obtain ⟨L_sym, L_ext2, hLsym_c, hLext2_c, hLsym_le, hLext2_le, _, _⟩ :=
    hL.sym2_ext2_analytic D 6 V_R W_R (m.npow 3) S' α m.inv hcusp hunit hcc hα'
      (heckeChar_inv_unitary hm_u) (fun w hw => heckeChar_inv_unramified (hm_unr' w hw))
  obtain ⟨L_rs, hLrs_c, _, hLrs_iso, hLrs_niso⟩ :=
    hL.rankinSelbergL_order D 6 (by omega) V_R W_R V_R W_R S' α α m.inv hcusp hunit hcusp hunit hα' hα'
      (heckeChar_inv_unitary hm_u) (fun w hw => heckeChar_inv_unramified (hm_unr' w hw))
  obtain ⟨L_std, hLstd_c, hLstd_u⟩ :=
    hL.standardL_unit D 6 (by omega) V_R W_R S' α ma hcusp hunit hα' hma_u hma_unr'
  obtain ⟨L1, hL1_c, _, hL1_t, _⟩ :=
    hL.heckeL_order D S' (trivialHeckeChar D) (trivialHeckeChar_isUnitary D)
      (fun w _ => trivialHeckeChar_unramified D w)
  -- Local identity at `w ∉ S'` from `Section78_VListIdentities.eq7_2_dual_triples`!
  have hloc : ∀ (w : {w : HeightOneSpectrum (𝓞 D) // w ∉ S'}) (s : ℂ),
      ext3LocalFactors D S' α a.inv w s * ext2LocalFactors D S' α m.inv w s =
      heckeLocalFactors D S' (trivialHeckeChar D) w s *
      heckeLocalFactors D S' (trivialHeckeChar D) w s *
      twistedStdLocalFactors D S' α ma w s *
      twistedStdLocalFactors D S' α ma w s *
      sym2LocalFactors D S' α m.inv w s := by
    intro ⟨w, hw'⟩ s
    have hw : w ∉ S := fun h => hw' (hS_sub h)
    obtain ⟨haw, hmw, A_w, m_w, hAc, hAp, hm_w, hsp⟩ := hsplit w hw
    have hram := hL.ramanujan_fin D 6 V_R W_R hcusp hunit w (α w) (hα w hw)
    have h0 : ∀ i : Fin 6, α w i ≠ 0 := fun i hi => by
      have hpos : 0 < (placeNorm D w : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_pos_of_pos (by linarith [hram.1]) _
      have hlt := (hram.2 i).1; rw [hi, norm_zero] at hlt; linarith
    let αu : Fin 6 → ℂˣ := fun i => Units.mk0 (α w i) (h0 i)
    have hUeq : A_w + (dualL A_w).map (m_w * ·) = Multiset.ofList (List.ofFn αu) :=
      units_multiset_spectra_fin6 h0 hsp
    have hdet_u : A_w.prod ^ 2 = m_w ^ 3 := by
      apply Units.ext
      push_cast
      rw [hAp, hm_w]
      have hloc_det : heckeLocalVal D (a.mul a) w = heckeLocalVal D (m.npow 3) w := by
        rw [show a.mul a = m.npow 3 from heckeChar_ext hdet]
      rw [heckeLocalVal_mul haw haw, heckeLocalVal_npow hmw 3] at hloc_det
      simpa [sq] using hloc_det
    have hid := eq7_2_dual_triples A_w m_w hAc hdet_u
    dsimp only at hid
    let R := A_w + (dualL A_w).map (m_w * ·)
    have hsum :
        vl ((wedge 3 R).map (A_w.prod⁻¹ * ·)) + vl ((wedge 2 R).map (m_w⁻¹ * ·)) =
        vl ({(1 : ℂˣ)} : Multiset ℂˣ) + vl ({(1 : ℂˣ)} : Multiset ℂˣ) +
        vl (R.map ((m_w * A_w.prod⁻¹) * ·)) + vl (R.map ((m_w * A_w.prod⁻¹) * ·)) +
        vl ((sym2L R).map (m_w⁻¹ * ·)) := by
      have hch_vl : ∀ z : ℂˣ, ch z = vl ({z} : Multiset ℂˣ) := fun z => by simp [vl]
      simp only [Rank6BigImage.SpectraAux.vl_map_mul, ← hch_vl, Rank6BigImage.SpectraAux.ch_one]
      linear_combination hid
    have hprod := localEulerFactor_prod_eq_of_vlist_sum_eq
      (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 5))
      (fun i => if i = 0 then (wedge 3 R).map (A_w.prod⁻¹ * ·) else (wedge 2 R).map (m_w⁻¹ * ·))
      (fun j => match j with
        | 0 => {(1 : ℂˣ)} | 1 => {(1 : ℂˣ)}
        | 2 => R.map ((m_w * A_w.prod⁻¹) * ·) | 3 => R.map ((m_w * A_w.prod⁻¹) * ·)
        | 4 => (sym2L R).map (m_w⁻¹ * ·))
      (by simpa only [Fin.sum_univ_two, Fin.sum_univ_five, ↓reduceIte,
        Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, add_assoc] using hsum) (placeNorm D w) s
    simp only [Fin.prod_univ_two, Fin.prod_univ_five, ↓reduceIte,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] at hprod
    have hmap_tw : ∀ (z : ℂˣ) (M : Multiset ℂˣ),
        (M.map (z * ·)).map Units.val = twistSpectrum (z : ℂ) (M.map Units.val) := fun z M => by
      unfold twistSpectrum; rw [Multiset.map_map, Multiset.map_map]; rfl
    have hα_val : (fun i => (αu i : ℂ)) = α w := funext fun _ => rfl
    have hw3 : (wedge 3 R).map Units.val = ext3Spectrum (α w) := by
      change (wedge 3 (A_w + (dualL A_w).map (m_w * ·))).map Units.val = _
      rw [hUeq, ← ext3Spectrum_eq_wedge3_fin6 αu, hα_val]
    have hw2 : (wedge 2 R).map Units.val = ext2Spectrum (α w) := by
      change (wedge 2 (A_w + (dualL A_w).map (m_w * ·))).map Units.val = _
      rw [hUeq, ← ext2Spectrum_eq_wedge2_fin6 αu, hα_val]
    have hsym : (sym2L R).map Units.val = sym2Spectrum (α w) := by
      change (sym2L (A_w + (dualL A_w).map (m_w * ·))).map Units.val = _
      rw [hUeq, ← sym2Spectrum_eq_sym2L_fin6 αu, hα_val]
    have hstd : R.map Units.val = stdSpectrum (α w) := hsp.symm
    simp only [hmap_tw, hw3, hw2, hsym, hstd, Multiset.map_singleton, Units.val_mul,
      Units.val_inv_eq_inv_val, Units.val_one, hAp, hm_w] at hprod
    unfold ext3LocalFactors ext2LocalFactors heckeLocalFactors twistedStdLocalFactors sym2LocalFactors
    rw [heckeLocalVal_trivial, heckeLocalVal_inv haw, heckeLocalVal_inv hmw,
        heckeLocalVal_mul hmw (heckeChar_inv_unramified haw), heckeLocalVal_inv haw]
    simpa only [mul_assoc] using hprod
  -- Also `ord(L_sym, 1) + ord(L_ext2, 1) = ord(L_rs, 1) ∈ {-1, 0}`!
  have hsum_sq : meromorphicOrderAt L_sym 1 + meromorphicOrderAt L_ext2 1 = meromorphicOrderAt L_rs 1 := by
    rcases hLsym_c with ⟨hmS, σS, heS⟩
    rcases hLext2_c with ⟨hmE, σE, heE⟩
    rcases hLrs_c with ⟨hmR, σR, heR⟩
    let σ := max σS (max σE σR)
    exact meromorphicOrderAt_add_eq_of_local_mul_eq (σ₀ := σ)
      (sym2LocalFactors D S' α m.inv) (ext2LocalFactors D S' α m.inv)
      (twistedRankinLocalFactors D S' α α m.inv) L_sym L_ext2 L_rs
      isPreconnected_univ (Set.mem_univ (1 : ℂ)) (Set.subset_univ _) hmS hmE hmR
      (fun s hs => heS s (lt_of_le_of_lt (le_max_left _ _) hs))
      (fun s hs => heE s (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hs))
      (fun s hs => heR s (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hs))
      (fun ⟨w, _⟩ s _ => localEulerFactor_sym2_mul_ext2_twisted (α w) (heckeLocalVal D m.inv w) (placeNorm D w) s)
  -- Global order identity from `hloc`!
  rcases hL3_c with ⟨hm3, σ3, he3⟩
  rcases hLext2_c with ⟨hmE, σE, heE⟩
  rcases hL1_c with ⟨hm1, σ1, he1⟩
  rcases hLstd_c with ⟨hmSt, σSt, heSt⟩
  rcases hLsym_c with ⟨hmSy, σSy, heSy⟩
  let σ : ℝ := max (max σ3 σE) (max σ1 (max σSt σSy))
  have hord := meromorphicOrderAt_sum_eq_of_local_prod_eq (σ₀ := σ)
    (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 5))
    (fun i => if i = 0 then ext3LocalFactors D S' α a.inv else ext2LocalFactors D S' α m.inv)
    (fun j => match j with
      | 0 => heckeLocalFactors D S' (trivialHeckeChar D)
      | 1 => heckeLocalFactors D S' (trivialHeckeChar D)
      | 2 => twistedStdLocalFactors D S' α ma
      | 3 => twistedStdLocalFactors D S' α ma
      | 4 => sym2LocalFactors D S' α m.inv)
    (fun i => if i = 0 then L_ext3 else L_ext2)
    (fun j => match j with | 0 => L1 | 1 => L1 | 2 => L_std | 3 => L_std | 4 => L_sym)
    isPreconnected_univ (Set.mem_univ (1 : ℂ)) (Set.subset_univ _)
    (fun i _ => by fin_cases i <;> assumption)
    (fun j _ => by fin_cases j <;> assumption)
    (fun i _ s hs => by
      fin_cases i
      · exact he3 s (by linarith [le_max_left σ3 σE, le_max_left (max σ3 σE) (max σ1 (max σSt σSy))])
      · exact heE s (by linarith [le_max_right σ3 σE, le_max_left (max σ3 σE) (max σ1 (max σSt σSy))]))
    (fun j _ s hs => by
      fin_cases j
      · exact he1 s (by linarith [le_max_left σ1 (max σSt σSy), le_max_right (max σ3 σE) (max σ1 (max σSt σSy))])
      · exact he1 s (by linarith [le_max_left σ1 (max σSt σSy), le_max_right (max σ3 σE) (max σ1 (max σSt σSy))])
      · exact heSt s (by linarith [le_max_left σSt σSy, le_max_right σ1 (max σSt σSy), le_max_right (max σ3 σE) (max σ1 (max σSt σSy))])
      · exact heSt s (by linarith [le_max_left σSt σSy, le_max_right σ1 (max σSt σSy), le_max_right (max σ3 σE) (max σ1 (max σSt σSy))])
      · exact heSy s (by linarith [le_max_right σSt σSy, le_max_right σ1 (max σSt σSy), le_max_right (max σ3 σE) (max σ1 (max σSt σSy))]))
    (fun w s _ => by simpa only [Fin.prod_univ_two, Fin.prod_univ_five, ↓reduceIte,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, mul_assoc] using hloc w s)
  simp only [Fin.sum_univ_two, Fin.sum_univ_five, ↓reduceIte,
    Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] at hord
  -- Check `ord(L_ext3, 1) ≥ 0` since `(m^3) * (a⁻¹)^2 = 1` is trivial (NOT nontrivial quadratic)!
  have htriv_arg : ((m.npow 3).mul (a.inv.mul a.inv)).IsTrivial := fun x => by
    change (m.npow 3) x * ((a x)⁻¹ * (a x)⁻¹) = 1
    rw [← hdet x]
    change (a x * a x) * ((a x)⁻¹ * (a x)⁻¹) = 1
    group
  have h3ge : (0 : WithTop ℤ) ≤ meromorphicOrderAt L_ext3 1 := hL3_hol (fun h => h.1 htriv_arg)
  have h1m1 : meromorphicOrderAt L1 1 = (-1 : ℤ) := hL1_t (fun _ => rfl)
  have hst0 : meromorphicOrderAt L_std 1 = (0 : ℤ) := by simpa using hLstd_u 1 le_rfl
  have hrs_ge : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt L_rs 1 := by
    by_cases hi : IsAutomorphicIso D 6 (twistSubmodule m.inv.inv (contragredientSubmodule V_R))
        (twistSubmodule m.inv.inv (contragredientSubmodule W_R)) V_R W_R
    · rw [hLrs_iso hi]
    · rw [hLrs_niso hi]; exact WithTop.coe_le_coe.mpr (by omega)
  rw [h1m1, hst0] at hord
  cases hsy : meromorphicOrderAt L_sym 1 with
  | top => rw [hsy] at hLsym_le; exact absurd hLsym_le (by simp)
  | coe asy =>
    cases hex : meromorphicOrderAt L_ext2 1 with
    | top => rw [hex] at hLext2_le; exact absurd hLext2_le (by simp)
    | coe aex =>
      rw [hsy, hex] at hsum_sq hord
      rw [hsy, WithTop.coe_le_coe] at hLsym_le
      rw [hex, WithTop.coe_le_coe] at hLext2_le
      rw [← hsum_sq, ← WithTop.coe_add, WithTop.coe_le_coe] at hrs_ge
      cases h3 : meromorphicOrderAt L_ext3 1 with
      | top =>
        rw [h3] at hord; simp only [WithTop.top_add, ← WithTop.coe_add] at hord
        exact WithTop.top_ne_coe hord
      | coe a3 =>
        rw [h3] at hord h3ge
        have ha3 : (0 : ℤ) ≤ a3 := WithTop.coe_le_coe.mp (by simpa using h3ge)
        simp only [← WithTop.coe_add, WithTop.coe_eq_coe] at hord
        omega

/-! ### 4. Section 8.1, Eq. (8.1): Coset Trace Identity Forces an Ordinary Multiplier -/

theorem sec8_1_coset_trace_forces_multiplier
    (hL : AutomorphicLInputs)
    {F : Type} [Field F] [NumberField F]
    {V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)} {η a : HeckeChar F}
    {S : Finset (HeightOneSpectrum (𝓞 F))} {α : SatakeFamily F 6}
    (hcusp : IsCuspidalAutomorphicRep F 6 V_R W_R)
    (hunit : IsUnitaryAutomorphicRep F 6 V_R W_R)
    (hη_u : IsUnitaryHeckeChar η) (_hη_nt : ¬ η.IsTrivial) (hη2 : (η.npow 2).IsTrivial)
    (hno_st : ¬ IsAutomorphicIso F 6 (twistSubmodule η V_R) (twistSubmodule η W_R) V_R W_R)
    (hα : IsSatakeFamilyOf F 6 V_R W_R S α)
    (hcoset : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      IsHeckeCharUnramifiedAt η v ∧ IsHeckeCharUnramifiedAt a v ∧
      (heckeLocalVal F η v = 1 ∨
        (heckeLocalVal F η v = -1 ∧
         ∃ (A_v B_v : Multiset ℂˣ),
           A_v.card = 2 ∧
           (A_v.prod : ℂ) = heckeLocalVal F a v ∧
           B_v.map ((-1 : ℂˣ) * ·) = B_v ∧
           stdSpectrum (α v) = (A_v + B_v).map Units.val))) :
    ∃ d : HeckeChar F, IsOrdinaryMultiplier F 6 V_R W_R d := by
  obtain ⟨a₀, e, ha₀_u, _, ha_unr, ha_val⟩ := hL.hecke_modulus_decomp F a
  -- Helper proving the result under `e ≤ 0` (`-e ≥ 0`)!
  have hnonpos : ∀ (V W : Submodule ℂ (AdelicGL F 6 → ℂ)) (a' a₀' : HeckeChar F) (e' : ℝ)
      (α' : SatakeFamily F 6),
      IsCuspidalAutomorphicRep F 6 V W → IsUnitaryAutomorphicRep F 6 V W →
      ¬ IsAutomorphicIso F 6 (twistSubmodule η V) (twistSubmodule η W) V W →
      IsSatakeFamilyOf F 6 V W S α' →
      IsUnitaryHeckeChar a₀' →
      (∀ v, IsHeckeCharUnramifiedAt a' v ↔ IsHeckeCharUnramifiedAt a₀' v) →
      (∀ v, IsHeckeCharUnramifiedAt a₀' v →
        heckeLocalVal F a' v = heckeLocalVal F a₀' v * (placeNorm F v : ℂ) ^ (-e' : ℂ)) →
      e' ≤ 0 →
      (∀ v, v ∉ S → IsHeckeCharUnramifiedAt η v ∧ IsHeckeCharUnramifiedAt a' v ∧
        (heckeLocalVal F η v = 1 ∨
          (heckeLocalVal F η v = -1 ∧
           ∃ (A_v B_v : Multiset ℂˣ),
             A_v.card = 2 ∧
             (A_v.prod : ℂ) = heckeLocalVal F a' v ∧
             B_v.map ((-1 : ℂˣ) * ·) = B_v ∧
             stdSpectrum (α' v) = (A_v + B_v).map Units.val))) →
      ∃ d : HeckeChar F, IsOrdinaryMultiplier F 6 V W d := by
    intro V W a' a₀' e' α' hc hu hnost hα' ha₀'u ha'unr ha'val he'le hcos'
    let α'd : SatakeFamily F 6 := fun v i => (α' v i)⁻¹
    have hVd := hL.twist_dual_compat.2.2.1 F 6 V W hc hu
    have hα'd : IsSatakeFamilyOf F 6 (contragredientSubmodule V) (contragredientSubmodule W) S α'd :=
      fun v hv => hVd.2.2.1 v (α' v) (hα' v hv)
    have hη_unr : ∀ v, v ∉ S → IsHeckeCharUnramifiedAt η v := fun v hv => (hcos' v hv).1
    have ha₀'_unr : ∀ v, v ∉ S → IsHeckeCharUnramifiedAt a₀' v := fun v hv => (ha'unr v).mp (hcos' v hv).2.1
    have hq_pos : ∀ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}, 0 < placeNorm F v.1 := fun ⟨v, hv⟩ => by
      have h1 := (hL.ramanujan_fin F 6 V W hc hu v (α' v) (hα' v hv)).1
      exact_mod_cast (by linarith : (0 : ℝ) < (placeNorm F v : ℝ))
    let ηa := η.mul a₀'.inv
    have hηa_u : IsUnitaryHeckeChar ηa := heckeChar_mul_unitary hη_u (heckeChar_inv_unitary ha₀'u)
    have hηa_unr : ∀ v, v ∉ S → IsHeckeCharUnramifiedAt ηa v := fun v hv =>
      heckeChar_mul_unramified (hη_unr v hv) (heckeChar_inv_unramified (ha₀'_unr v hv))
    obtain ⟨L1, hL1_c, _, hL1_iso, _⟩ :=
      hL.rankinSelbergL_order F 6 (by omega) V W (contragredientSubmodule V) (contragredientSubmodule W)
        S α' α'd (trivialHeckeChar F) hc hu hVd.1 hVd.2.1 hα' hα'd
        (trivialHeckeChar_isUnitary F) (fun v _ => trivialHeckeChar_unramified F v)
    obtain ⟨L2, hL2_c, hL2_gt, hL2_iso, hL2_niso⟩ :=
      hL.rankinSelbergL_order F 6 (by omega) V W V W S α' α' ηa hc hu hc hu hα' hα' hηa_u hηa_unr
    obtain ⟨L3, hL3_c, _, _, hL3_niso⟩ :=
      hL.rankinSelbergL_order F 6 (by omega) V W (contragredientSubmodule V) (contragredientSubmodule W)
        S α' α'd η hc hu hVd.1 hVd.2.1 hα' hα'd hη_u hη_unr
    obtain ⟨L4, hL4_c, hL4_gt, hL4_iso, hL4_niso⟩ :=
      hL.rankinSelbergL_order F 6 (by omega) V W V W S α' α' a₀'.inv hc hu hc hu hα' hα'
        (heckeChar_inv_unitary ha₀'u) (fun v hv => heckeChar_inv_unramified (ha₀'_unr v hv))
    -- Local product identity: `End(R) · (R × R ⊗ η a⁻¹) = (End(R) ⊗ η) · (R × R ⊗ a⁻¹)`!
    have hloc : ∀ (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}) (s : ℂ),
        twistedRankinLocalFactors F S α' α'd (trivialHeckeChar F) v s *
        twistedRankinLocalFactors F S α' α' ηa v (s + ((-e' : ℝ) : ℂ)) =
        twistedRankinLocalFactors F S α' α'd η v s *
        twistedRankinLocalFactors F S α' α' a₀'.inv v (s + ((-e' : ℝ) : ℂ)) := by
      intro ⟨v, hv⟩ s
      obtain ⟨hηv, ha'v, h1 | ⟨hm1, A_v, B_v, hA2, hAprod, hBneg, hsp⟩⟩ := hcos' v hv
      · -- `η_v = 1`: factors match identically!
        unfold twistedRankinLocalFactors
        rw [heckeLocalVal_trivial, h1, heckeLocalVal_mul hηv (heckeChar_inv_unramified (ha₀'_unr v hv)),
            h1, one_mul]
      · -- `η_v = -1`: exact virtual-list identity (8.1) via `eq8_1_vlist_coset`!
        set R_v : Multiset ℂˣ := A_v + B_v
        set a_v : ℂˣ := A_v.prod
        have hvl_eq : vl (R_v.bind fun x => (dualL R_v).map (x * ·)) +
            vl ((R_v.bind fun x => R_v.map (x * ·)).map (((-1 : ℂˣ) * a_v⁻¹) * ·)) =
            vl ((R_v.bind fun x => (dualL R_v).map (x * ·)).map ((-1 : ℂˣ) * ·)) +
            vl ((R_v.bind fun x => R_v.map (x * ·)).map (a_v⁻¹ * ·)) := by
          have hbind : ∀ s₁ s₂ : Multiset ℂˣ,
              vl (s₁.bind fun x => s₂.map (x * ·)) = vl s₁ * vl s₂ := fun s₁ s₂ => by
            induction s₁ using Multiset.induction_on with
            | empty => simp [Rank6BigImage.SpectraAux.vl_zero]
            | cons x t ih =>
              rw [Multiset.cons_bind, Rank6BigImage.SpectraAux.vl_add,
                Rank6BigImage.SpectraAux.vl_map_mul, ih,
                Rank6BigImage.SpectraAux.vl_cons, add_mul]
          rw [Rank6BigImage.SpectraAux.vl_map_mul, Rank6BigImage.SpectraAux.vl_map_mul,
            Rank6BigImage.SpectraAux.vl_map_mul, hbind, hbind, Rank6BigImage.SpectraAux.ch_mul]
          exact eq8_1_vlist_coset (-1 : ℂˣ) (by norm_num) A_v B_v hA2 hBneg
        have hmset_eq : (R_v.bind fun x => (dualL R_v).map (x * ·)) +
            ((R_v.bind fun x => R_v.map (x * ·)).map (((-1 : ℂˣ) * a_v⁻¹) * ·)) =
            ((R_v.bind fun x => (dualL R_v).map (x * ·)).map ((-1 : ℂˣ) * ·)) +
            ((R_v.bind fun x => R_v.map (x * ·)).map (a_v⁻¹ * ·)) := by
          have h2 := multiset_eq_of_vlist_sum_eq (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 2))
            (fun i => if i = 0 then (R_v.bind fun x => (dualL R_v).map (x * ·))
              else ((R_v.bind fun x => R_v.map (x * ·)).map (((-1 : ℂˣ) * a_v⁻¹) * ·)))
            (fun j => if j = 0 then ((R_v.bind fun x => (dualL R_v).map (x * ·)).map ((-1 : ℂˣ) * ·))
              else ((R_v.bind fun x => R_v.map (x * ·)).map (a_v⁻¹ * ·)))
            (by simpa [Fin.sum_univ_two] using hvl_eq)
          simpa [Fin.sum_univ_two] using h2
        have hpair : ∀ (β₁ β₂ : Fin 6 → ℂ),
            rankinSpectrum β₁ β₂ = (stdSpectrum β₁).bind fun x => (stdSpectrum β₂).map (x * ·) := fun β₁ β₂ => by
          unfold rankinSpectrum stdSpectrum
          have hp : ((Finset.univ : Finset (Fin 6)).product Finset.univ).val =
              (Finset.univ : Finset (Fin 6)).val.bind fun i =>
                (Finset.univ : Finset (Fin 6)).val.map fun j => (i, j) := by
            change ((Finset.univ : Finset (Fin 6)) ×ˢ Finset.univ).val = _
            rw [Finset.product_val]; rfl
          have hf : ∀ β : Fin 6 → ℂ, Multiset.ofList (List.ofFn β) = (Finset.univ : Finset (Fin 6)).val.map β :=
            fun β => by
              have h1'' : (Finset.univ : Finset (Fin 6)).val = Multiset.ofList (List.finRange 6) := rfl
              rw [h1'', Multiset.map_coe, ← List.ofFn_eq_map]
          simp only [hp, hf, Multiset.map_bind, Multiset.bind_map, Multiset.map_map]
          rfl
        have hstd_d : stdSpectrum (α'd v) = (dualL R_v).map Units.val := by
          have hd : stdSpectrum (α'd v) = (stdSpectrum (α' v)).map Inv.inv := by
            unfold stdSpectrum α'd; rw [Multiset.map_coe, List.map_ofFn]; rfl
          rw [hd, hsp, Multiset.map_map, dualL, Multiset.map_map]; congr 1; ext u; simp
        have hbind_val : ∀ s₁ s₂ : Multiset ℂˣ,
            (s₁.bind fun x => s₂.map (x * ·)).map Units.val =
              (s₁.map Units.val).bind fun x => (s₂.map Units.val).map (x * ·) := fun s₁ s₂ => by
          simp only [Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def, Units.val_mul]
        have hr_d : rankinSpectrum (α' v) (α'd v) =
            (R_v.bind fun x => (dualL R_v).map (x * ·)).map Units.val := by
          rw [hpair, hsp, hstd_d, hbind_val]
        have hr_s : rankinSpectrum (α' v) (α' v) =
            (R_v.bind fun x => R_v.map (x * ·)).map Units.val := by
          rw [hpair, hsp, hbind_val]
        have hmap_val := congrArg (Multiset.map Units.val) hmset_eq
        simp only [Multiset.map_add, Multiset.map_map, Function.comp_def, Units.val_mul,
          Units.val_neg, Units.val_one, Units.val_inv_eq_inv_val] at hmap_val
        have ha'_inv : (heckeLocalVal F a' v)⁻¹ =
            heckeLocalVal F a₀'.inv v * (placeNorm F v : ℂ) ^ (-(-e' : ℝ) : ℂ) := by
          rw [ha'val v (ha₀'_unr v hv), mul_inv, heckeLocalVal_inv (ha₀'_unr v hv),
            Complex.ofReal_neg, Complex.cpow_neg, inv_inv]
          simp
        have hspec_eq : rankinSpectrum (α' v) (α'd v) +
            twistSpectrum (((-1 : ℂ) * heckeLocalVal F a₀'.inv v) * (placeNorm F v : ℂ) ^ (-(-e' : ℝ) : ℂ))
              (rankinSpectrum (α' v) (α' v)) =
            twistSpectrum (-1 : ℂ) (rankinSpectrum (α' v) (α'd v)) +
            twistSpectrum (heckeLocalVal F a₀'.inv v * (placeNorm F v : ℂ) ^ (-(-e' : ℝ) : ℂ))
              (rankinSpectrum (α' v) (α' v)) := by
          rw [hr_d, hr_s]
          unfold twistSpectrum
          simp only [Multiset.map_map, Function.comp_def]
          have hfn1 : (fun x : ℂˣ => (-1 : ℂ) * heckeLocalVal F a₀'.inv v * (placeNorm F v : ℂ) ^ (-(-e' : ℝ) : ℂ) * (x : ℂ)) =
              (fun x : ℂˣ => (-1 : ℂ) * (a_v : ℂ)⁻¹ * (x : ℂ)) := by
            funext x; rw [hAprod, ha'_inv]; ring
          have hfn2 : (fun x : ℂˣ => heckeLocalVal F a₀'.inv v * (placeNorm F v : ℂ) ^ (-(-e' : ℝ) : ℂ) * (x : ℂ)) =
              (fun x : ℂˣ => (a_v : ℂ)⁻¹ * (x : ℂ)) := by
            funext x; rw [hAprod, ha'_inv]
          rw [hfn1, hfn2]
          exact hmap_val
        unfold twistedRankinLocalFactors
        rw [heckeLocalVal_trivial, hm1,
            heckeLocalVal_mul hηv (heckeChar_inv_unramified (ha₀'_unr v hv)), hm1]
        have htw1 : twistSpectrum (1 : ℂ) (rankinSpectrum (α' v) (α'd v)) =
            rankinSpectrum (α' v) (α'd v) := by simp [twistSpectrum]
        rw [htw1,
            ← localEulerFactor_shift (rankinSpectrum (α' v) (α' v))
              ((-1 : ℂ) * heckeLocalVal F a₀'.inv v) (placeNorm F v) (hq_pos ⟨v, hv⟩) (-e') s,
            ← localEulerFactor_shift (rankinSpectrum (α' v) (α' v))
              (heckeLocalVal F a₀'.inv v) (placeNorm F v) (hq_pos ⟨v, hv⟩) (-e') s,
            ← localEulerFactor_add, ← localEulerFactor_add, hspec_eq]
    rcases hL1_c with ⟨hm1, σ1, he1⟩
    rcases hL2_c with ⟨hm2, σ2, he2⟩
    rcases hL3_c with ⟨hm3, σ3, he3⟩
    rcases hL4_c with ⟨hm4, σ4, he4⟩
    let σ : ℝ := max (max σ1 σ2) (max σ3 σ4)
    have hre : ∀ (s : ℂ) (r : ℝ), (s + (r : ℂ)).re = s.re + r := fun s r => by simp
    have hord := meromorphicOrderAt_sum_eq_of_local_prod_eq (σ₀ := σ)
      (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 2))
      (fun i v s => if i = 0 then twistedRankinLocalFactors F S α' α'd (trivialHeckeChar F) v s
                    else twistedRankinLocalFactors F S α' α' ηa v (s + ((-e' : ℝ) : ℂ)))
      (fun j v s => if j = 0 then twistedRankinLocalFactors F S α' α'd η v s
                    else twistedRankinLocalFactors F S α' α' a₀'.inv v (s + ((-e' : ℝ) : ℂ)))
      (fun i s => if i = 0 then L1 s else L2 (s + ((-e' : ℝ) : ℂ)))
      (fun j s => if j = 0 then L3 s else L4 (s + ((-e' : ℝ) : ℂ)))
      isPreconnected_univ (Set.mem_univ (1 : ℂ)) (Set.subset_univ _)
      (fun i _ s _ => by fin_cases i; exact hm1 s trivial; exact meromorphicAt_shift (hm2 _ trivial))
      (fun j _ s _ => by fin_cases j; exact hm3 s trivial; exact meromorphicAt_shift (hm4 _ trivial))
      (fun i _ s hs => by
        fin_cases i
        · exact he1 s (by linarith [le_max_left σ1 σ2, le_max_left (max σ1 σ2) (max σ3 σ4)])
        · exact he2 _ (by rw [hre]; linarith [le_max_right σ1 σ2, le_max_left (max σ1 σ2) (max σ3 σ4)]))
      (fun j _ s hs => by
        fin_cases j
        · exact he3 s (by linarith [le_max_left σ3 σ4, le_max_right (max σ1 σ2) (max σ3 σ4)])
        · exact he4 _ (by rw [hre]; linarith [le_max_right σ3 σ4, le_max_right (max σ1 σ2) (max σ3 σ4)]))
      (fun v s _ => by simpa only [Fin.prod_univ_two, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] using hloc v s)
    simp only [Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      meromorphicOrderAt_shift (hm2 _ trivial), meromorphicOrderAt_shift (hm4 _ trivial)] at hord
    -- `ord(L1, 1) = -1` (`V^∨ ≃ V^∨`) and `ord(L3, 1) = 0` (`V ⊗ η ≄ V`)!
    have h1m1 : meromorphicOrderAt L1 1 = (-1 : ℤ) := by
      apply hL1_iso
      rw [twistSubmodule_of_trivial (fun _ => by simp [HeckeChar.inv, trivialHeckeChar]),
          twistSubmodule_of_trivial (fun _ => by simp [HeckeChar.inv, trivialHeckeChar])]
      exact (hL.twist_dual_compat.2.2.2 F 6
        (contragredientSubmodule V) (contragredientSubmodule W)
        (contragredientSubmodule V) (contragredientSubmodule W)).1 hVd.1.1
    have h30 : meromorphicOrderAt L3 1 = (0 : ℤ) := by
      apply hL3_niso
      intro hiso
      have hηinv : η.inv = η := heckeChar_ext fun x => by
        have h2x := hη2 x
        have hsq : η x * η x = 1 := by simpa [HeckeChar.npow, HeckeChar.mul, trivialHeckeChar] using h2x
        exact inv_eq_of_mul_eq_one_left hsq
      rw [hηinv] at hiso
      have hcontr := (hL.twist_dual_compat.2.2.2 F 6 _ _ _ _).2.1
        ((hL.twist_dual_compat.2.2.2 F 6 _ _ ⊥ ⊥).2.2.1 η hVd.1.1) hVd.1.1 hiso
      rw [contragredientSubmodule_twist, contragredientSubmodule_twist,
          contragredientSubmodule_involutive, contragredientSubmodule_involutive, hηinv] at hcontr
      exact hnost hcontr
    rw [h1m1, h30] at hord
    -- Step 1: `e' = 0` (if `e' < 0`, `-e' > 0`, so `ord(L2, 1-e') = 0` and `ord(L4, 1-e') = 0`, giving `-1 = 0`!)
    have he'0 : e' = 0 := by
      by_contra hne
      have hneg : 0 < -e' := lt_of_le_of_ne (neg_nonneg.mpr he'le) (fun h => hne (neg_eq_zero.mp h.symm))
      have hcast : (1 : ℂ) + ((-e' : ℝ) : ℂ) = ((1 + (-e') : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, hL2_gt _ (by linarith), hL4_gt _ (by linarith)] at hord
      simp only [← WithTop.coe_add, WithTop.coe_eq_coe] at hord; omega
    subst he'0
    simp only [neg_zero, Complex.ofReal_zero, add_zero] at hord
    -- Step 2: `ord(L4, 1) = -1` (since `ord(L2, 1) ≤ 0`), so `V^∨ ⊗ a₀' ≃ V`!
    by_contra hnomult
    have h4not : ¬ IsAutomorphicIso F 6 (twistSubmodule a₀'.inv.inv (contragredientSubmodule V))
        (twistSubmodule a₀'.inv.inv (contragredientSubmodule W)) V W := by
      rw [heckeChar_inv_inv]; exact fun h => hnomult ⟨a₀', h⟩
    rw [hL4_niso h4not] at hord
    by_cases h2i : IsAutomorphicIso F 6 (twistSubmodule ηa.inv (contragredientSubmodule V))
        (twistSubmodule ηa.inv (contragredientSubmodule W)) V W
    · rw [hL2_iso h2i] at hord; simp only [← WithTop.coe_add, WithTop.coe_eq_coe] at hord; omega
    · rw [hL2_niso h2i] at hord; simp only [← WithTop.coe_add, WithTop.coe_eq_coe] at hord; omega
  -- Apply `hnonpos` to `R` (if `e ≤ 0`) or `R^∨` (if `0 < e`)!
  rcases le_or_gt e 0 with he_le | he_gt
  · exact hnonpos V_R W_R a a₀ e α hcusp hunit hno_st hα ha₀_u ha_unr ha_val he_le hcoset
  · have hRd := hL.twist_dual_compat.2.2.1 F 6 V_R W_R hcusp hunit
    let α_d : SatakeFamily F 6 := fun v i => (α v i)⁻¹
    have hα_d : IsSatakeFamilyOf F 6 (contragredientSubmodule V_R) (contragredientSubmodule W_R) S α_d :=
      fun v hv => hRd.2.2.1 v (α v) (hα v hv)
    have hηinv : η.inv = η := heckeChar_ext fun x => by
      have hsq : η x * η x = 1 := by simpa [HeckeChar.npow, HeckeChar.mul, trivialHeckeChar] using hη2 x
      exact inv_eq_of_mul_eq_one_left hsq
    have hno_st_d : ¬ IsAutomorphicIso F 6
        (twistSubmodule η (contragredientSubmodule V_R))
        (twistSubmodule η (contragredientSubmodule W_R))
        (contragredientSubmodule V_R) (contragredientSubmodule W_R) := by
      intro h
      have hc := (hL.twist_dual_compat.2.2.2 F 6 _ _ _ _).2.1
        ((hL.twist_dual_compat.2.2.2 F 6 _ _ ⊥ ⊥).2.2.1 η hRd.1.1) hRd.1.1 h
      rw [contragredientSubmodule_twist, contragredientSubmodule_twist,
          contragredientSubmodule_involutive, contragredientSubmodule_involutive, hηinv] at hc
      exact hno_st hc
    have ha_inv_unr : ∀ v, IsHeckeCharUnramifiedAt a.inv v ↔ IsHeckeCharUnramifiedAt a₀.inv v := by
      intro v; constructor
      · intro h; exact heckeChar_inv_unramified ((ha_unr v).mp (by
          intro u hu hu'; have := h u hu hu'; simpa [HeckeChar.inv] using this))
      · intro h; exact heckeChar_inv_unramified ((ha_unr v).mpr (by
          intro u hu hu'; have := h u hu hu'; simpa [HeckeChar.inv] using this))
    have ha_inv_val : ∀ v, IsHeckeCharUnramifiedAt a₀.inv v →
        heckeLocalVal F a.inv v = heckeLocalVal F a₀.inv v * (placeNorm F v : ℂ) ^ (-((-e : ℝ) : ℂ)) := by
      intro v hv
      have hv0 : IsHeckeCharUnramifiedAt a₀ v := by
        intro u hu hu'; have := hv u hu hu'; simpa [HeckeChar.inv] using this
      rw [heckeLocalVal_inv ((ha_unr v).mpr hv0), ha_val v hv0, mul_inv,
        heckeLocalVal_inv hv0, Complex.ofReal_neg, ← Complex.cpow_neg]
    have hcos_d : ∀ v, v ∉ S → IsHeckeCharUnramifiedAt η v ∧ IsHeckeCharUnramifiedAt a.inv v ∧
        (heckeLocalVal F η v = 1 ∨
          (heckeLocalVal F η v = -1 ∧
           ∃ (A_v B_v : Multiset ℂˣ),
             A_v.card = 2 ∧
             (A_v.prod : ℂ) = heckeLocalVal F a.inv v ∧
             B_v.map ((-1 : ℂˣ) * ·) = B_v ∧
             stdSpectrum (α_d v) = (A_v + B_v).map Units.val)) := by
      intro v hv
      obtain ⟨hηv, hav, h1 | ⟨hm1, A_v, B_v, hA2, hAprod, hBneg, hsp⟩⟩ := hcoset v hv
      · exact ⟨hηv, heckeChar_inv_unramified hav, Or.inl h1⟩
      · refine ⟨hηv, heckeChar_inv_unramified hav, Or.inr ⟨hm1, dualL A_v, dualL B_v, ?_, ?_, ?_, ?_⟩⟩
        · simp [dualL, hA2]
        · have hprodD : (dualL A_v).prod = A_v.prod⁻¹ := by
            clear hA2 hAprod hBneg hsp
            induction A_v using Multiset.induction_on with
            | empty => simp [dualL]
            | cons x s ih =>
              rw [Rank6BigImage.SpectraAux.dualL_cons, Multiset.prod_cons, ih, Multiset.prod_cons,
                mul_inv, mul_comm]
          rw [hprodD, Units.val_inv_eq_inv_val, hAprod, heckeLocalVal_inv hav]
        · conv_rhs => rw [← hBneg]
          rw [dualL_map_mul]; simp
        · have hd : stdSpectrum (α_d v) = (stdSpectrum (α v)).map Inv.inv := by
            unfold stdSpectrum α_d; rw [Multiset.map_coe, List.map_ofFn]; rfl
          rw [hd, hsp, ← dualL_add, Multiset.map_map, dualL, Multiset.map_map]; congr 1; ext u; simp
    obtain ⟨d', hd'⟩ := hnonpos (contragredientSubmodule V_R) (contragredientSubmodule W_R)
      a.inv a₀.inv (-e) α_d hRd.1 hRd.2.1 hno_st_d hα_d (heckeChar_inv_unitary ha₀_u)
      ha_inv_unr ha_inv_val (by linarith) hcos_d
    refine ⟨d'.inv, ?_⟩
    unfold IsOrdinaryMultiplier at hd' ⊢
    rw [contragredientSubmodule_involutive, contragredientSubmodule_involutive] at hd'
    have hcontr := (hL.twist_dual_compat.2.2.2 F 6 _ _ _ _).2.1
      ((hL.twist_dual_compat.2.2.2 F 6 V_R W_R V_R W_R).2.2.1 d' hcusp.1) hRd.1.1 hd'
    rwa [contragredientSubmodule_twist, contragredientSubmodule_twist,
        contragredientSubmodule_involutive, contragredientSubmodule_involutive] at hcontr

end P102_1D.Section678
