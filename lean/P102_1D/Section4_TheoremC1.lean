-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import P102_1D.Section3_LowRanks
public import P102_1D.Rank6SpectraHelpers
public import P102_1D.TheoremC_Statements
public import P102_1D.TheoremC_Inputs

@[expose] public section

/-!
# Complete Proof of Theorem C(1) of the paper (Section 4)

Proves `theoremC1_full : TheoremC1_Statement` (completely proved, no custom axioms):
1. `prop4_1_delta_nontrivial_quadratic` & `prop4_1_hecke_root_forces_quad_selftwist` (Prop 4.1):
   a unitary Hecke character root `c` at almost all places of a unitary `GL_6` cusp `R` forces
   `δ = ω_R / c^6` to be nontrivial quadratic and `R ⊗ δ ≃ R`, proved from
   `Rank6BigImage.prop4_1_eq4_1`, `VirtualLCalculus`, `[GiR, Thm 3.2]`, and quadratic CFT base
   change.
2. `corollary4_2_no_line` (Cor 4.2): no attached member of a regular algebraic `GL_6` cusp has
   a 1-dimensional subrepresentation on `G_F`.
3. `sec4_2_no_potential_line` (§4.2): along any prime-cyclic
   tower through totally real / CM fields, a cusp with a reducible member never splits (using
   `binary_cusp_irreducible` and `lemma3_1_ternary_irreducible` for `ℓ = 3, 2`); hence Clifford +
   `[Pat, Lem 2.3.4]` rules out any 1-dimensional subrepresentation on any finite-index subgroup!
4. `theoremC1_full : TheoremC1_Statement` (§4.3): every stage of any `IsPrimeCyclicTower` admits
   no nontrivial unitary self-twist (reducing any `χ^6 = 1` self-twist to prime order `2` or `3`)
   and stays cuspidal under every further prime-cyclic base change.
-/

noncomputable section

open Finset IsDedekindDomain NumberField
open P102_1D.Automorphic P102_1D.LFunctions P102_1D.Galois P102_1D.VirtualL P102_1D.External
  P102_1D.Helpers P102_1D.Transfer P102_1D.AutoHelpers P102_1D.Section3
  P102_1D.TheoremBHelpers P102_1D.Rank6Spectra P102_1D.TheoremC P102_1D.RepAlgebra Rank6BigImage

namespace P102_1D.Section4

/-! ### 1. Section 4.1: Proposition 4.1 via `Rank6BigImage.prop4_1_eq4_1` & `[GiR, Thm 3.2]` -/

/-- First half of Proposition 4.1: a unitary Hecke root `c` at almost all places of a unitary
`GL_6` cusp `R` forces `δ = ω_R · c⁻⁶` to be nontrivial quadratic. -/
theorem prop4_1_delta_nontrivial_quadratic
    (hL : AutomorphicLInputs)
    {F : Type} [Field F] [NumberField F]
    {V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)} {ω_R c : HeckeChar F}
    {S : Finset (HeightOneSpectrum (𝓞 F))} {α : SatakeFamily F 6}
    (hcusp : IsCuspidalAutomorphicRep F 6 V_R W_R)
    (hunit : IsUnitaryAutomorphicRep F 6 V_R W_R)
    (hcc : HasCentralCharacter F 6 V_R W_R ω_R)
    (hω_unit : IsUnitaryHeckeChar ω_R)
    (hc_unit : IsUnitaryHeckeChar c)
    (hα_sat : IsSatakeFamilyOf F 6 V_R W_R S α)
    (hc_root : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      IsHeckeCharUnramifiedAt c v ∧ heckeLocalVal F c v ∈ stdSpectrum (α v)) :
    (ω_R.mul (c.inv.npow 6)).IsNontrivialQuadratic := by
  let V_P := twistSubmodule c.inv V_R
  let W_P := twistSubmodule c.inv W_R
  let δ : HeckeChar F := ω_R.mul (c.inv.npow 6)
  have hP_prop := (hL.twist_dual_compat.2.2.1 F 6 V_R W_R hcusp hunit).2.2.2 c.inv
    (heckeChar_inv_unitary hc_unit)
  have hP_cusp : IsCuspidalAutomorphicRep F 6 V_P W_P := hP_prop.1
  have hP_unit : IsUnitaryAutomorphicRep F 6 V_P W_P := hP_prop.2.1
  have hP_cc : HasCentralCharacter F 6 V_P W_P δ :=
    (hL.twist_dual_compat.2.1 F 6 V_R W_R ω_R c.inv hcc).2
  have hδ_unit : IsUnitaryHeckeChar δ :=
    heckeChar_mul_unitary hω_unit (heckeChar_npow_unitary (heckeChar_inv_unitary hc_unit) 6)
  let α_P : SatakeFamily F 6 := fun v i => heckeLocalVal F c.inv v * α v i
  have hαP_sat : IsSatakeFamilyOf F 6 V_P W_P S α_P := fun v hv =>
    hP_prop.2.2 v (α v) (heckeChar_inv_unramified (hc_root v hv).1) (hα_sat v hv)
  have hPd_prop := hL.twist_dual_compat.2.2.1 F 6 V_P W_P hP_cusp hP_unit
  have hPd_cc : HasCentralCharacter F 6 (contragredientSubmodule V_P) (contragredientSubmodule W_P) δ.inv :=
    (hL.twist_dual_compat.2.1 F 6 V_P W_P δ (trivialHeckeChar F) hP_cc).1
  let α_Pd : SatakeFamily F 6 := fun v i => (α_P v i)⁻¹
  have hαPd_sat : IsSatakeFamilyOf F 6 (contragredientSubmodule V_P) (contragredientSubmodule W_P) S α_Pd :=
    fun v hv => hPd_prop.2.2.1 v (α_P v) (hαP_sat v hv)
  obtain ⟨ω_R', _, _, _, hωR'_cc, _, hωR'_prod⟩ :=
    hL.cuspidal_satake_basics.1 F 6 V_R W_R hcusp hunit
  have hω_eq : ω_R' = ω_R := heckeChar_ext fun x =>
    hL.twist_dual_compat.1 F 6 V_R W_R V_R W_R ω_R' ω_R hcusp.1 hcusp.1
      ((hL.twist_dual_compat.2.2.2 F 6 V_R W_R V_R W_R).1 hcusp.1) hωR'_cc hcc x
  subst hω_eq
  have hδ_unram : ∀ v, v ∉ S → IsHeckeCharUnramifiedAt δ v := fun v hv =>
    heckeChar_mul_unramified (hωR'_prod v (α v) (hα_sat v hv)).1
      (heckeChar_npow_unramified (heckeChar_inv_unramified (hc_root v hv).1) 6)
  -- Obtain the 7 analytic continuations at `s = 1` on a sufficiently large finite set `S' ⊇ S`:
  obtain ⟨S', hS_sub, hL3_all⟩ :=
    hL.ext3_analytic F V_P W_P δ S α_P (trivialHeckeChar F) hP_cusp hP_unit hP_cc hαP_sat
      (trivialHeckeChar_isUnitary F) (fun v _ => trivialHeckeChar_unramified F v)
  obtain ⟨L_ext3, hL3_c, _, _, hL3_hol⟩ := hL3_all S' le_rfl
  have hαP_sat' : IsSatakeFamilyOf F 6 V_P W_P S' α_P := fun v hv =>
    hαP_sat v (fun h => hv (hS_sub h))
  have hαPd_sat' : IsSatakeFamilyOf F 6 (contragredientSubmodule V_P) (contragredientSubmodule W_P) S' α_Pd :=
    fun v hv => hαPd_sat v (fun h => hv (hS_sub h))
  have hδ_unram' : ∀ v, v ∉ S' → IsHeckeCharUnramifiedAt δ v := fun v hv =>
    hδ_unram v (fun h => hv (hS_sub h))
  obtain ⟨LP, hLP_c, hLP_u⟩ :=
    hL.standardL_unit F 6 (by omega) V_P W_P S' α_P (trivialHeckeChar F) hP_cusp hP_unit hαP_sat'
      (trivialHeckeChar_isUnitary F) (fun v _ => trivialHeckeChar_unramified F v)
  obtain ⟨LPd, hLPd_c, hLPd_u⟩ :=
    hL.standardL_unit F 6 (by omega) (contragredientSubmodule V_P) (contragredientSubmodule W_P)
      S' α_Pd δ hPd_prop.1 hPd_prop.2.1 hαPd_sat' hδ_unit hδ_unram'
  obtain ⟨_, L_ext2, _, hL2_c, _, hL2_le, _, _⟩ :=
    hL.sym2_ext2_analytic F 6 V_P W_P δ S' α_P (trivialHeckeChar F) hP_cusp hP_unit hP_cc hαP_sat'
      (trivialHeckeChar_isUnitary F) (fun v _ => trivialHeckeChar_unramified F v)
  obtain ⟨_, L_ext2d, _, hL2d_c, _, hL2d_le, _, _⟩ :=
    hL.sym2_ext2_analytic F 6 (contragredientSubmodule V_P) (contragredientSubmodule W_P) δ.inv
      S' α_Pd δ hPd_prop.1 hPd_prop.2.1 hPd_cc hαPd_sat' hδ_unit hδ_unram'
  obtain ⟨L1, hL1_c, _, hL1_triv, _⟩ :=
    hL.heckeL_order F S' (trivialHeckeChar F) (trivialHeckeChar_isUnitary F)
      (fun v _ => trivialHeckeChar_unramified F v)
  obtain ⟨Lδ, hLδ_c, _, hLδ_triv, hLδ_ntriv⟩ :=
    hL.heckeL_order F S' δ hδ_unit hδ_unram'
  -- Local Euler factor identity from `Rank6BigImage.prop4_1_eq4_1` at every `v ∉ S'`!
  have hloc : ∀ (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S'}) (s : ℂ),
      ext3LocalFactors F S' α_P (trivialHeckeChar F) v s *
        twistedStdLocalFactors F S' α_P (trivialHeckeChar F) v s *
        twistedStdLocalFactors F S' α_Pd δ v s =
      ext2LocalFactors F S' α_P (trivialHeckeChar F) v s *
        ext2LocalFactors F S' α_Pd δ v s *
        heckeLocalFactors F S' (trivialHeckeChar F) v s *
        heckeLocalFactors F S' δ v s := by
    intro ⟨v, hv'⟩ s
    have hv : v ∉ S := fun h => hv' (hS_sub h)
    have hram := hL.ramanujan_fin F 6 V_P W_P hP_cusp hP_unit v (α_P v) (hαP_sat v hv)
    have h0 : ∀ i : Fin 6, α_P v i ≠ 0 := fun i hi => by
      have hpos : 0 < (placeNorm F v : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_pos_of_pos (by linarith [hram.1]) _
      have hlt := (hram.2 i).1; rw [hi, norm_zero] at hlt; linarith
    have h1 : (1 : ℂ) ∈ stdSpectrum (α_P v) := by
      have hmem := (hc_root v hv).2
      unfold stdSpectrum at hmem ⊢
      rw [Multiset.mem_coe, List.mem_ofFn] at hmem ⊢
      rcases hmem with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      change heckeLocalVal F c.inv v * α v i = 1
      rw [heckeLocalVal_inv (hc_root v hv).1, hi,
        inv_mul_cancel₀ (heckeLocalVal_ne_zero (hc_root v hv).1)]
    obtain ⟨B, hBcard, hBspec, hBprod⟩ := split_unit_root_one (α_P v) h0 h1
    have hBprod_eq : (B.prod : ℂ) = heckeLocalVal F δ v := by
      rw [hBprod]
      have hωv := hωR'_prod v (α v) (hα_sat v hv)
      have hcinv := heckeChar_inv_unramified (hc_root v hv).1
      rw [heckeLocalVal_mul hωv.1 (heckeChar_npow_unramified hcinv 6),
          heckeLocalVal_npow hcinv 6, ← hωv.2]
      change (∏ i : Fin 6, heckeLocalVal F c.inv v * α v i) =
        (∏ i : Fin 6, α v i) * heckeLocalVal F c.inv v ^ 6
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
    have hid := Rank6BigImage.prop4_1_eq4_1 B hBcard
    have hsum :
        vl (wedge 3 ((1 : ℂˣ) ::ₘ B)) + vl ((1 : ℂˣ) ::ₘ B) +
          vl ((dualL ((1 : ℂˣ) ::ₘ B)).map (B.prod * ·)) =
        vl (wedge 2 ((1 : ℂˣ) ::ₘ B)) +
          vl ((wedge 2 (dualL ((1 : ℂˣ) ::ₘ B))).map (B.prod * ·)) +
          vl ({(1 : ℂˣ)} : Multiset ℂˣ) + vl ({B.prod} : Multiset ℂˣ) := by
      have hch_vl : ∀ u : ℂˣ, ch u = vl ({u} : Multiset ℂˣ) := fun u => by simp [vl]
      rw [Rank6BigImage.SpectraAux.vl_map_mul, Rank6BigImage.SpectraAux.vl_map_mul,
          ← hch_vl 1, ← hch_vl B.prod]
      linear_combination hid
    have hprod := localEulerFactor_prod_eq_of_vlist_sum_eq
      (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 4))
      (fun i => match i with
        | 0 => wedge 3 ((1 : ℂˣ) ::ₘ B)
        | 1 => (1 : ℂˣ) ::ₘ B
        | 2 => (dualL ((1 : ℂˣ) ::ₘ B)).map (B.prod * ·))
      (fun j => match j with
        | 0 => wedge 2 ((1 : ℂˣ) ::ₘ B)
        | 1 => (wedge 2 (dualL ((1 : ℂˣ) ::ₘ B))).map (B.prod * ·)
        | 2 => {(1 : ℂˣ)}
        | 3 => {B.prod})
      (by simpa only [Fin.sum_univ_three, Fin.sum_univ_four, add_assoc] using hsum) (placeNorm F v) s
    simp only [Fin.prod_univ_three, Fin.prod_univ_four] at hprod
    let αu : Fin 6 → ℂˣ := fun i => Units.mk0 (α_P v i) (h0 i)
    have hUeq : (1 : ℂˣ) ::ₘ B = Multiset.ofList (List.ofFn αu) :=
      units_multiset_spectra_fin6 h0 hBspec
    have hUeq_d : dualL ((1 : ℂˣ) ::ₘ B) = Multiset.ofList (List.ofFn fun i => (αu i)⁻¹) := by
      rw [hUeq]; unfold dualL; rw [Multiset.map_coe, List.map_ofFn]; rfl
    have hα_val : (fun i => (αu i : ℂ)) = α_P v := funext fun _ => rfl
    have hαd_val : (fun i => (((αu i)⁻¹ : ℂˣ) : ℂ)) = α_Pd v :=
      funext fun i => Units.val_inv_eq_inv_val (αu i)
    have hmap_tw : ∀ (u : ℂˣ) (M : Multiset ℂˣ),
        (M.map (u * ·)).map Units.val = twistSpectrum (u : ℂ) (M.map Units.val) := fun u M => by
      unfold twistSpectrum; rw [Multiset.map_map, Multiset.map_map]; rfl
    have hw3 : (wedge 3 ((1 : ℂˣ) ::ₘ B)).map Units.val = ext3Spectrum (α_P v) := by
      rw [hUeq, ← ext3Spectrum_eq_wedge3_fin6 αu, hα_val]
    have hw2 : (wedge 2 ((1 : ℂˣ) ::ₘ B)).map Units.val = ext2Spectrum (α_P v) := by
      rw [hUeq, ← ext2Spectrum_eq_wedge2_fin6 αu, hα_val]
    have hw2d : (wedge 2 (dualL ((1 : ℂˣ) ::ₘ B))).map Units.val = ext2Spectrum (α_Pd v) := by
      rw [hUeq_d, ← ext2Spectrum_eq_wedge2_fin6 (fun i => (αu i)⁻¹), hαd_val]
    have hstd_d : (dualL ((1 : ℂˣ) ::ₘ B)).map Units.val = stdSpectrum (α_Pd v) := by
      rw [hUeq_d]; unfold stdSpectrum; rw [Multiset.map_coe, List.map_ofFn]
      change Multiset.ofList (List.ofFn fun i => (((αu i)⁻¹ : ℂˣ) : ℂ)) = _
      rw [hαd_val]
    unfold ext3LocalFactors twistedStdLocalFactors ext2LocalFactors heckeLocalFactors
    rw [heckeLocalVal_trivial]
    simp only [twistSpectrum, one_mul, Multiset.map_id', ← hBprod_eq]
    simp only [hmap_tw, hw3, hw2, hw2d, hstd_d, ← hBspec, Multiset.map_singleton, Units.val_one] at hprod
    simpa only [twistSpectrum, mul_assoc] using hprod
  -- Global meromorphic order identity at `s = 1`!
  rcases hL3_c with ⟨hm3, σ3, he3⟩
  rcases hLP_c with ⟨hmP, σP, heP⟩
  rcases hLPd_c with ⟨hmPd, σPd, hePd⟩
  rcases hL2_c with ⟨hm2, σ2, he2⟩
  rcases hL2d_c with ⟨hm2d, σ2d, he2d⟩
  rcases hL1_c with ⟨hm1, σ1, he1⟩
  rcases hLδ_c with ⟨hmδ, σδ, heδ⟩
  let σ : ℝ := max (max σ3 (max σP σPd)) (max (max σ2 σ2d) (max σ1 σδ))
  have hord := meromorphicOrderAt_sum_eq_of_local_prod_eq (σ₀ := σ)
    (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 4))
    (fun i => match i with
      | 0 => ext3LocalFactors F S' α_P (trivialHeckeChar F)
      | 1 => twistedStdLocalFactors F S' α_P (trivialHeckeChar F)
      | 2 => twistedStdLocalFactors F S' α_Pd δ)
    (fun j => match j with
      | 0 => ext2LocalFactors F S' α_P (trivialHeckeChar F)
      | 1 => ext2LocalFactors F S' α_Pd δ
      | 2 => heckeLocalFactors F S' (trivialHeckeChar F)
      | 3 => heckeLocalFactors F S' δ)
    (fun i => match i with | 0 => L_ext3 | 1 => LP | 2 => LPd)
    (fun j => match j with | 0 => L_ext2 | 1 => L_ext2d | 2 => L1 | 3 => Lδ)
    isPreconnected_univ (Set.mem_univ (1 : ℂ)) (Set.subset_univ _)
    (fun i _ => by fin_cases i <;> assumption)
    (fun j _ => by fin_cases j <;> assumption)
    (fun i _ s hs => by
      fin_cases i
      · exact he3 s (by linarith [le_max_left σ3 (max σP σPd), le_max_left (max σ3 (max σP σPd)) (max (max σ2 σ2d) (max σ1 σδ))])
      · exact heP s (by linarith [le_max_left σP σPd, le_max_right σ3 (max σP σPd), le_max_left (max σ3 (max σP σPd)) (max (max σ2 σ2d) (max σ1 σδ))])
      · exact hePd s (by linarith [le_max_right σP σPd, le_max_right σ3 (max σP σPd), le_max_left (max σ3 (max σP σPd)) (max (max σ2 σ2d) (max σ1 σδ))]))
    (fun j _ s hs => by
      fin_cases j
      · exact he2 s (by linarith [le_max_left σ2 σ2d, le_max_left (max σ2 σ2d) (max σ1 σδ), le_max_right (max σ3 (max σP σPd)) (max (max σ2 σ2d) (max σ1 σδ))])
      · exact he2d s (by linarith [le_max_right σ2 σ2d, le_max_left (max σ2 σ2d) (max σ1 σδ), le_max_right (max σ3 (max σP σPd)) (max (max σ2 σ2d) (max σ1 σδ))])
      · exact he1 s (by linarith [le_max_left σ1 σδ, le_max_right (max σ2 σ2d) (max σ1 σδ), le_max_right (max σ3 (max σP σPd)) (max (max σ2 σ2d) (max σ1 σδ))])
      · exact heδ s (by linarith [le_max_right σ1 σδ, le_max_right (max σ2 σ2d) (max σ1 σδ), le_max_right (max σ3 (max σP σPd)) (max (max σ2 σ2d) (max σ1 σδ))]))
    (fun v s _ => by simpa only [Fin.prod_univ_three, Fin.prod_univ_four, mul_assoc] using hloc v s)
  simp only [Fin.sum_univ_three, Fin.sum_univ_four] at hord
  by_contra hnotq
  have hδ11 : δ.mul ((trivialHeckeChar F).mul (trivialHeckeChar F)) = δ :=
    heckeChar_ext fun x => by simp [HeckeChar.mul, trivialHeckeChar]
  have h3_ge : (0 : WithTop ℤ) ≤ meromorphicOrderAt L_ext3 1 := hL3_hol (by rwa [hδ11])
  have hP0 : meromorphicOrderAt LP 1 = (0 : ℤ) := by simpa using hLP_u 1 le_rfl
  have hPd0 : meromorphicOrderAt LPd 1 = (0 : ℤ) := by simpa using hLPd_u 1 le_rfl
  have h1m1 : meromorphicOrderAt L1 1 = (-1 : ℤ) := hL1_triv (fun _ => rfl)
  have hδle : meromorphicOrderAt Lδ 1 ≤ (0 : ℤ) := by
    by_cases ht : δ.IsTrivial
    · rw [hLδ_triv ht]; exact WithTop.coe_le_coe.mpr (by omega)
    · rw [hLδ_ntriv ht]
  rw [hP0, hPd0, h1m1] at hord
  cases h2 : meromorphicOrderAt L_ext2 1 with
  | top => rw [h2] at hL2_le; exact absurd hL2_le (by simp)
  | coe a2 =>
    cases h2d : meromorphicOrderAt L_ext2d 1 with
    | top => rw [h2d] at hL2d_le; exact absurd hL2d_le (by simp)
    | coe a2d =>
      cases hδ' : meromorphicOrderAt Lδ 1 with
      | top => rw [hδ'] at hδle; exact absurd hδle (by simp)
      | coe aδ =>
        rw [h2, h2d, hδ'] at hord
        rw [h2, WithTop.coe_le_coe] at hL2_le
        rw [h2d, WithTop.coe_le_coe] at hL2d_le
        rw [hδ', WithTop.coe_le_coe] at hδle
        cases h3 : meromorphicOrderAt L_ext3 1 with
        | top =>
          rw [h3] at hord
          simp only [WithTop.top_add, ← WithTop.coe_add] at hord
          exact WithTop.top_ne_coe hord
        | coe a3 =>
          rw [h3] at hord h3_ge
          have h3_ge' : (0 : ℤ) ≤ a3 := WithTop.coe_le_coe.mp (by simpa using h3_ge)
          simp only [← WithTop.coe_add, WithTop.coe_eq_coe] at hord
          omega

/-- The paper, Proposition 4.1 (full): a unitary Hecke root `c` at almost all places of a
unitary `GL_6` cusp `R` forces `δ = ω_R · c⁻⁶` to be nontrivial quadratic AND `R ⊗ δ ≃ R`! -/
theorem prop4_1_hecke_root_forces_quad_selftwist
    (hL : AutomorphicLInputs) (hBC : BaseChangeInputs) (hC1 : TheoremC1Inputs)
    {F : Type} [Field F] [NumberField F]
    {V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)} {ω_R c : HeckeChar F}
    {S : Finset (HeightOneSpectrum (𝓞 F))} {α : SatakeFamily F 6}
    (hcusp : IsCuspidalAutomorphicRep F 6 V_R W_R)
    (hunit : IsUnitaryAutomorphicRep F 6 V_R W_R)
    (hcc : HasCentralCharacter F 6 V_R W_R ω_R)
    (hω_unit : IsUnitaryHeckeChar ω_R)
    (hc_unit : IsUnitaryHeckeChar c)
    (hα_sat : IsSatakeFamilyOf F 6 V_R W_R S α)
    (hc_root : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      IsHeckeCharUnramifiedAt c v ∧ heckeLocalVal F c v ∈ stdSpectrum (α v)) :
    let δ := ω_R.mul (c.inv.npow 6)
    δ.IsNontrivialQuadratic ∧
    IsAutomorphicIso F 6 (twistSubmodule δ V_R) (twistSubmodule δ W_R) V_R W_R := by
  classical
  dsimp only
  set δ : HeckeChar F := ω_R.mul (c.inv.npow 6)
  have hδq : δ.IsNontrivialQuadratic :=
    prop4_1_delta_nontrivial_quadratic hL hcusp hunit hcc hω_unit hc_unit hα_sat hc_root
  refine ⟨hδq, ?_⟩
  by_contra hno_st
  have hδ2 : (δ.npow 2).IsTrivial := fun x => by
    simpa [HeckeChar.npow, HeckeChar.mul, trivialHeckeChar] using hδq.2 x
  obtain ⟨L, _, _, _, hcyc, hcc_kill⟩ :=
    hC1.cft_prime_cyclic_field F 2 δ Nat.prime_two hδq.1 hδ2
  -- Twist `P = R ⊗ c⁻¹`: has central character `δ` and no `δ` self-twist!
  let V_P := twistSubmodule c.inv V_R
  let W_P := twistSubmodule c.inv W_R
  have hP_prop := (hL.twist_dual_compat.2.2.1 F 6 V_R W_R hcusp hunit).2.2.2 c.inv
    (heckeChar_inv_unitary hc_unit)
  have hP_cc : HasCentralCharacter F 6 V_P W_P δ :=
    (hL.twist_dual_compat.2.1 F 6 V_R W_R ω_R c.inv hcc).2
  have hP_no_st : ∀ k : ℕ, 1 ≤ k → k < 2 →
      ¬ IsAutomorphicIso F 6 (twistSubmodule (δ.npow k) V_P) (twistSubmodule (δ.npow k) W_P) V_P W_P := by
    intro k hk1 hk2 hst
    have hk : k = 1 := by omega
    subst hk
    rw [heckeChar_npow_one] at hst
    have htw := (hL.twist_dual_compat.2.2.2 F 6 _ _ _ _).2.2.2 c
      ((hL.twist_dual_compat.2.2.2 F 6 V_P W_P V_P W_P).2.2.1 δ hP_prop.1.1) hP_prop.1.1 hst
    have hcomm : (c.mul δ).mul c.inv = δ := heckeChar_ext fun x => by
      change (c x * δ x) * (c x)⁻¹ = δ x
      rw [mul_comm (c x) (δ x), mul_assoc, mul_inv_cancel, mul_one]
    dsimp only [V_P, W_P] at htw
    rw [twistSubmodule_mul, twistSubmodule_mul, twistSubmodule_mul, twistSubmodule_mul,
        twistSubmodule_mul, twistSubmodule_mul,
        hcomm, twistSubmodule_of_trivial (heckeChar_mul_inv_self c),
        twistSubmodule_of_trivial (heckeChar_mul_inv_self c)] at htw
    exact hno_st htw
  obtain ⟨V_PL, W_PL, hPL_cusp, hPL_unit, hPL_bc⟩ :=
    hBC.cuspidal_cyclic_base_change F L 2 6 (by omega) δ V_P W_P hcyc hP_prop.1 hP_prop.2.1 hP_no_st
  have hPL_cc : HasCentralCharacter L 6 V_PL W_PL (trivialHeckeChar L) :=
    hcc_kill V_P W_P hP_prop.1 hP_cc V_PL W_PL hPL_bc hPL_cusp
  -- At every good `w` of `L` above `v ∉ S ∪ S_bc`, `1` is a Satake root of `P_L`!
  rcases hPL_bc with ⟨S_bc, hbc⟩
  obtain ⟨S_ab, hS_ab⟩ := exists_finset_above F L (S ∪ S_bc)
  have hch : ∀ w : HeightOneSpectrum (𝓞 L), w ∉ S_ab →
      ∃ α_w : Fin 6 → ℂ, SatakeAt L 6 V_PL W_PL w α_w ∧ (1 : ℂ) ∈ stdSpectrum α_w := by
    intro w hw
    let v := contractPlace F L w
    have hv_all : v ∉ S ∪ S_bc := hS_ab w hw
    have hvS : v ∉ S := fun h => hv_all (Finset.mem_union_left S_bc h)
    have hvbc : v ∉ S_bc := fun h => hv_all (Finset.mem_union_right S h)
    let α_Pv : Fin 6 → ℂ := fun i => heckeLocalVal F c.inv v * α v i
    have hαPv_sat : SatakeAt F 6 V_P W_P v α_Pv :=
      hP_prop.2.2 v (α v) (heckeChar_inv_unramified (hc_root v hvS).1) (hα_sat v hvS)
    obtain ⟨f_deg, _, hf_sat⟩ := (hbc v hvbc w (fun _ => Iff.rfl)).2 α_Pv hαPv_sat
    refine ⟨fun i => (α_Pv i) ^ f_deg, hf_sat, ?_⟩
    have hmem := (hc_root v hvS).2
    unfold stdSpectrum at hmem ⊢
    rw [Multiset.mem_coe, List.mem_ofFn] at hmem ⊢
    rcases hmem with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have h1i : α_Pv i = 1 := by
      change heckeLocalVal F c.inv v * α v i = 1
      rw [heckeLocalVal_inv (hc_root v hvS).1, hi,
        inv_mul_cancel₀ (heckeLocalVal_ne_zero (hc_root v hvS).1)]
    rw [h1i, one_pow]
  let α_PL : SatakeFamily L 6 := fun w =>
    if hw : w ∉ S_ab then Classical.choose (hch w hw) else fun _ => 0
  have hαPL_sat : IsSatakeFamilyOf L 6 V_PL W_PL S_ab α_PL := fun w hw => by
    dsimp only [α_PL]; rw [dite_eq_left hw]; exact (Classical.choose_spec (hch w hw)).1
  have h1_root : ∀ w : HeightOneSpectrum (𝓞 L), w ∉ S_ab →
      IsHeckeCharUnramifiedAt (trivialHeckeChar L) w ∧
      heckeLocalVal L (trivialHeckeChar L) w ∈ stdSpectrum (α_PL w) := fun w hw => by
    refine ⟨trivialHeckeChar_unramified L w, ?_⟩
    rw [heckeLocalVal_trivial]; dsimp only [α_PL]; rw [dite_eq_left hw]
    exact (Classical.choose_spec (hch w hw)).2
  have hcontra := prop4_1_delta_nontrivial_quadratic hL hPL_cusp hPL_unit hPL_cc
    (trivialHeckeChar_isUnitary L) (trivialHeckeChar_isUnitary L) hαPL_sat h1_root
  have htriv : ((trivialHeckeChar L).mul ((trivialHeckeChar L).inv.npow 6)).IsTrivial := fun x => by
    simp [HeckeChar.mul, HeckeChar.inv, HeckeChar.npow, trivialHeckeChar]
  exact hcontra.1 htriv

/-! ### 2. Corollary 4.2: No 1-Dimensional Subrepresentation on `G_F` -/

theorem corollary4_2_no_line
    (hL : AutomorphicLInputs) (hBC : BaseChangeInputs)
    (hG : GaloisAttachmentInputs) (hC1 : TheoremC1Inputs)
    {F : Type} [Field F] [NumberField F]
    {V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)} {t : ℝ}
    (hcusp : IsCuspidalAutomorphicRep F 6 V_pi W_pi)
    (hreg : IsRegularAlgebraic F 6 V_pi W_pi)
    (hunit : IsUnitaryNormalization F 6 V_pi W_pi V_R W_R t)
    {p : ℕ} [Fact p.Prime] {ι : AlgebraicClosure ℚ_[p] ≃+* ℂ} {ρ : AlgClGaloisRep F p 6}
    (hatt : IsAttachedMember F 6 V_R W_R t p ι ρ)
    (hdR : IsDeRham ρ) :
    ¬ HasLineOn ρ ⊤ := by
  intro hline
  have hR_cusp : IsCuspidalAutomorphicRep F 6 V_R W_R :=
    hL.cuspidal_satake_basics.2.1 F 6 V_pi W_pi V_R W_R t hcusp hunit
  obtain ⟨ω_R, _, _, hω_unit, hω_cc, _, _⟩ :=
    hL.cuspidal_satake_basics.1 F 6 V_R W_R hR_cusp hunit.1
  obtain ⟨c, S, α, _, _, _, hc_unit, hα_sat, hc_root, _, _, _, _, _, _⟩ :=
    hG.line_gives_unitary_hecke_root F 6 (by omega) V_pi W_pi V_R W_R t ω_R p ι ρ
      hcusp hreg hunit hω_cc hatt hdR hline
  obtain ⟨hδq, hδst⟩ :=
    prop4_1_hecke_root_forces_quad_selftwist hL hBC hC1 hR_cusp hunit.1 hω_cc hω_unit
      hc_unit hα_sat hc_root
  have hδ2 : ((ω_R.mul (c.inv.npow 6)).npow 2).IsTrivial := fun x => by
    simpa [HeckeChar.npow, HeckeChar.mul, trivialHeckeChar] using hδq.2 x
  -- Derive contradiction in pure Lean from `ht_regular_selftwist` (`ℓ = 2`) + `prime_selftwist_irred_subrep_eigenspace`:
  -- a 1D subrep `W` is irreducible, so `2 * finrank E = finrank W = 1`, impossible!
  obtain ⟨W, hWsub, hW1⟩ := hline
  have hWirr : TheoremC.IsIrreducibleSubrep ρ.toGL ⊤ W := by
    refine ⟨hWsub, fun hbot => by rw [hbot, finrank_bot] at hW1; omega, fun U hUW _ => ?_⟩
    have hUle : Module.finrank (AlgebraicClosure ℚ_[p]) U ≤ 1 :=
      (Submodule.finrank_mono hUW).trans_eq hW1
    by_cases hU0 : Module.finrank (AlgebraicClosure ℚ_[p]) U = 0
    · exact Or.inl (Submodule.finrank_eq_zero.mp hU0)
    · exact Or.inr (Submodule.eq_of_le_of_finrank_eq hUW (by omega))
  obtain ⟨χ_gal, T, _, hχ_nt_g, hχ_ord_g, _, hTint, hT_pres⟩ :=
    hC1.ht_regular_selftwist F V_pi W_pi V_R W_R t 2 (ω_R.mul (c.inv.npow 6)) p ι ρ
      hcusp hreg hunit hatt hdR Nat.prime_two hδq.1 hδ2 hδst
  obtain ⟨E, _, _, hE_dim⟩ :=
    prime_selftwist_irred_subrep_eigenspace Nat.prime_two ρ.toGL W hWirr.1 hWirr.2.1 hWirr.2.2
      χ_gal hχ_nt_g hχ_ord_g T (hT_pres W hWirr) hTint
  omega

/-- Helper: over any totally real or CM field, every attached member of a regular algebraic
`GL_6` cusp is de Rham (via `[AHTW]` + Chebotarev uniqueness). -/
theorem isDeRham_of_attached_trcm
    (hG : GaloisAttachmentInputs)
    {F : Type} [Field F] [NumberField F] (hF : IsTotallyRealOrCM F)
    {V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)} {t : ℝ}
    (hcusp : IsCuspidalAutomorphicRep F 6 V_pi W_pi)
    (hreg : IsRegularAlgebraic F 6 V_pi W_pi)
    (hunit : IsUnitaryNormalization F 6 V_pi W_pi V_R W_R t)
    {p : ℕ} [Fact p.Prime] {ι : AlgebraicClosure ℚ_[p] ≃+* ℂ} {ρ : AlgClGaloisRep F p 6}
    (hatt : IsAttachedMember F 6 V_R W_R t p ι ρ) :
    IsDeRham ρ := by
  obtain ⟨ρ_ref, hρ_ref_att, hρ_ref_dR⟩ :=
    hG.exists_attached_CM F hF 6 V_pi W_pi V_R W_R t hcusp hreg hunit p ι
  exact hG.attached_unique_and_bc.2.2.1 F 6 p ρ_ref ρ
    (hG.attached_unique_and_bc.1 F 6 V_R W_R t p ι ρ_ref ρ hρ_ref_att hatt) hρ_ref_dR

/-! ### 3. Section 4.2: Solvable First-Split Lemma & No Potential Lines -/

/-- Prime-cyclic step over TR/CM fields cannot split a regular algebraic `GL_6` cusp that has a
reducible member (`ℓ = 2` uses Lemma 3.1; `ℓ = 3` uses binary irreducibility!). -/
theorem prime_cyclic_trcm_step_no_split
    (hL : AutomorphicLInputs) (hBC : BaseChangeInputs)
    (hG : GaloisAttachmentInputs) (hB : TheoremBTransferInputs)
    {D D' : Type} [Field D] [NumberField D] [Field D'] [NumberField D'] [Algebra D D']
    (hD'_trcm : IsTotallyRealOrCM D')
    {ℓ : ℕ} {η : HeckeChar D}
    {V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL D 6 → ℂ)} {t : ℝ}
    (hcyc : IsPrimeCyclicExtension D D' ℓ η)
    (hcusp : IsCuspidalAutomorphicRep D 6 V_pi W_pi)
    (hreg : IsRegularAlgebraic D 6 V_pi W_pi)
    (hunit : IsUnitaryNormalization D 6 V_pi W_pi V_R W_R t)
    {p : ℕ} [Fact p.Prime] {ι : AlgebraicClosure ℚ_[p] ≃+* ℂ} {ρ : AlgClGaloisRep D p 6}
    (hatt : IsAttachedMember D 6 V_R W_R t p ι ρ)
    (hred : ¬ IsIrreducible ρ) :
    ∃ V_pi' W_pi' V_R' W_R' : Submodule ℂ (AdelicGL D' 6 → ℂ),
      IsCuspidalAutomorphicRep D' 6 V_pi' W_pi' ∧
      IsRegularAlgebraic D' 6 V_pi' W_pi' ∧
      IsUnitaryNormalization D' 6 V_pi' W_pi' V_R' W_R' t ∧
      IsBaseChange D D' 6 V_R' W_R' V_R W_R := by
  classical
  refine (hBC.cyclic_base_change D D' ℓ 6 (by omega) η V_pi W_pi V_R W_R t hcyc hcusp hreg hunit).1 ?_
  intro k hk1 hkℓ hst
  obtain ⟨hdvd, V_sub, W_sub, V_pi_sub, W_pi_sub, t_sub, ht_sub, hsub_props, hsplit⟩ :=
    (hBC.cyclic_base_change D D' ℓ 6 (by omega) η V_pi W_pi V_R W_R t hcyc hcusp hreg hunit).2 ⟨k, hk1, hkℓ, hst⟩
  have hℓ23 : ℓ = 2 ∨ ℓ = 3 := by
    have hp := hcyc.1
    have hle : ℓ ≤ 6 := Nat.le_of_dvd (by omega) hdvd
    have hge : 2 ≤ ℓ := hp.two_le
    rcases hdvd with ⟨q, hq⟩
    have : ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 4 ∨ ℓ = 5 ∨ ℓ = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · omega
    · omega
    · exact absurd hp (by decide)
  rcases hℓ23 with rfl | rfl
  · -- `ℓ = 2`: `6 / 2 = 3`, each ternary cusp over TR/CM `D'` is irreducible by Lemma 3.1!
    have hex : ∀ i : Fin 2, ∃ ρ_i : AlgClGaloisRep D' p 3,
        IsAttachedMember D' 3 (V_sub i) (W_sub i) t_sub p ι ρ_i ∧ IsDeRham ρ_i := fun i =>
      hG.exists_attached_CM D' hD'_trcm 3 (V_pi_sub i) (W_pi_sub i) (V_sub i) (W_sub i) t_sub
        (hsub_props i).1 (hsub_props i).2.1 (hsub_props i).2.2 p ι
    let ρ_sub : Fin 2 → AlgClGaloisRep D' p 3 := fun i => Classical.choose (hex i)
    have hρ_att : ∀ i : Fin 2, IsAttachedMember D' 3 (V_sub i) (W_sub i) t_sub p ι (ρ_sub i) :=
      fun i => (Classical.choose_spec (hex i)).1
    have hρ_irr : ∀ i : Fin 2, IsIrreducible (ρ_sub i) := fun i =>
      lemma3_1_ternary_irreducible hL hBC hG hB hD'_trcm
        (hsub_props i).1 (hsub_props i).2.1 (hsub_props i).2.2 (hρ_att i)
    exact hred (irreducible_of_split_bc hG (by omega) hdvd hcyc ht_sub hsplit hatt hρ_att hρ_irr)
  · -- `ℓ = 3`: `6 / 3 = 2`, each binary cusp over TR/CM `D'` is irreducible by §3.1!
    have hex : ∀ i : Fin 3, ∃ ρ_i : AlgClGaloisRep D' p 2,
        IsAttachedMember D' 2 (V_sub i) (W_sub i) t_sub p ι ρ_i ∧ IsDeRham ρ_i := fun i =>
      hG.exists_attached_CM D' hD'_trcm 2 (V_pi_sub i) (W_pi_sub i) (V_sub i) (W_sub i) t_sub
        (hsub_props i).1 (hsub_props i).2.1 (hsub_props i).2.2 p ι
    let ρ_sub : Fin 3 → AlgClGaloisRep D' p 2 := fun i => Classical.choose (hex i)
    have hρ_att : ∀ i : Fin 3, IsAttachedMember D' 2 (V_sub i) (W_sub i) t_sub p ι (ρ_sub i) :=
      fun i => (Classical.choose_spec (hex i)).1
    have hρ_dR : ∀ i : Fin 3, IsDeRham (ρ_sub i) :=
      fun i => (Classical.choose_spec (hex i)).2
    have hρ_irr : ∀ i : Fin 3, IsIrreducible (ρ_sub i) := fun i =>
      binary_cusp_irreducible hL hG (hsub_props i).1 (hsub_props i).2.1 (hsub_props i).2.2
        (hρ_att i) (hρ_dR i)
    exact hred (irreducible_of_split_bc hG (by omega) hdvd hcyc ht_sub hsplit hatt hρ_att hρ_irr)

/-- Helper: transporting a `1D` subrepresentation on a subgroup `H` along `IsRepIso`. -/
theorem hasLineOn_subgroup_of_iso {Γ K : Type*} [Group Γ] [Field K] {n : ℕ}
    {ρ₁ ρ₂ : Γ →* GL (Fin n) K} {H : Subgroup Γ} (h : IsRepIso ρ₁ ρ₂)
    (W : Submodule K (Fin n → K)) (hsub : IsSubrep ρ₁ H W) (hdim : Module.finrank K W = 1) :
    ∃ W' : Submodule K (Fin n → K), IsSubrep ρ₂ H W' ∧ Module.finrank K W' = 1 := by
  rcases h with ⟨P, hP⟩
  let f : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    { toFun := fun v => Matrix.mulVec P.val v
      invFun := fun v => Matrix.mulVec P⁻¹.val v
      map_add' := fun u v => Matrix.mulVec_add _ u v
      map_smul' := fun c v => Matrix.mulVec_smul _ c v
      left_inv := fun v => by
        dsimp only; rw [Matrix.mulVec_mulVec]; have h1 : P⁻¹.val * P.val = 1 := Units.inv_mul P
        rw [h1, Matrix.one_mulVec]
      right_inv := fun v => by
        dsimp only; rw [Matrix.mulVec_mulVec]; have h1 : P.val * P⁻¹.val = 1 := Units.mul_inv P
        rw [h1, Matrix.one_mulVec] }
  refine ⟨W.map f.toLinearMap, ?_, ?_⟩
  · rintro g hg _ ⟨v, hv, rfl⟩
    refine ⟨Matrix.mulVec (ρ₁ g).val v, hsub g hg v hv, ?_⟩
    change Matrix.mulVec P.val (Matrix.mulVec (ρ₁ g).val v) =
      Matrix.mulVec (ρ₂ g).val (Matrix.mulVec P.val v)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hPg : P * ρ₁ g = ρ₂ g * P := mul_inv_eq_iff_eq_mul.mp (hP g)
    have hPg' : P.val * (ρ₁ g).val = (ρ₂ g).val * P.val := congrArg Units.val hPg
    rw [hPg']
  · rw [LinearEquiv.finrank_map_eq, hdim]

/-- Helper: transporting a `1D` subrepresentation along `IsRepIso` gives `HasLineOn`. -/
theorem hasLineOn_of_iso {Γ K : Type*} [Group Γ] [Field K] {n : ℕ}
    {ρ₁ ρ₂ : Γ →* GL (Fin n) K} (h : IsRepIso ρ₁ ρ₂)
    (W : Submodule K (Fin n → K)) (hsub : IsSubrep ρ₁ ⊤ W) (hdim : Module.finrank K W = 1) :
    ∃ W' : Submodule K (Fin n → K), IsSubrep ρ₂ ⊤ W' ∧ Module.finrank K W' = 1 :=
  hasLineOn_subgroup_of_iso h W hsub hdim

/-- Pure-Mathlib preservation of reducibility under restriction along `resRep` + `IsRepIso`. -/
theorem not_irreducible_of_resRep_iso {D D' : Type} [Field D] [Field D'] [Algebra D D']
    {p : ℕ} [Fact p.Prime] {n : ℕ} {ρ : AlgClGaloisRep D p n} {ρ' : AlgClGaloisRep D' p n}
    (hiso : IsRepIso (resRep (L := D') ρ.toGL) ρ'.toGL) (hred : ¬ IsIrreducible ρ) :
    ¬ IsIrreducible ρ' := fun hirr' =>
  hred (isIrreducible_of_resRep (isIrreducibleOn_of_iso hiso hirr'))

/-- Pure-Mathlib preservation of no-potential-line under restriction along a finite extension `D' / D`. -/
theorem no_potential_line_of_resRep_iso {D D' : Type} [Field D] [Field D'] [Algebra D D']
    {p : ℕ} [Fact p.Prime] {n : ℕ} {ρ : AlgClGaloisRep D p n} {ρ' : AlgClGaloisRep D' p n}
    (hiso : IsRepIso (resRep (L := D') ρ.toGL) ρ'.toGL)
    (hrange_fin : (Field.absoluteGaloisGroup.map (algebraMap D D')).toMonoidHom.range.FiniteIndex)
    (hno : ∀ H : Subgroup (AbsGal D), H.FiniteIndex → ¬ HasLineOn ρ H) :
    ∀ H' : Subgroup (AbsGal D'), H'.FiniteIndex → ¬ HasLineOn ρ' H' := by
  intro H' hH' hline'
  let φ : AbsGal D' →* AbsGal D := (Field.absoluteGaloisGroup.map (algebraMap D D')).toMonoidHom
  rcases hline' with ⟨W', hW'_sub, hW'_dim⟩
  obtain ⟨W, hW_sub, hW_dim⟩ := hasLineOn_subgroup_of_iso (isRepIso_symm hiso) W' hW'_sub hW'_dim
  -- `H := H'.map φ` has finite index in `AbsGal D` (since `[AbsGal D : φ.range] < ∞` and `[φ.range : H'.map φ] ≤ [AbsGal D' : H'] < ∞`)!
  let H : Subgroup (AbsGal D) := H'.map φ
  have hH_fin : H.FiniteIndex := by
    let ψ : (AbsGal D' ⧸ H') → (φ.range ⧸ H.subgroupOf φ.range) :=
      Quotient.lift (fun g : AbsGal D' => (φ.rangeRestrict g : φ.range ⧸ H.subgroupOf φ.range))
        (fun a b hab => by
          rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
          have hmem : a⁻¹ * b ∈ H' := QuotientGroup.leftRel_apply.mp hab
          refine ⟨a⁻¹ * b, hmem, ?_⟩
          simp)
    have hsurj : Function.Surjective ψ := by
      intro q
      refine Quotient.inductionOn q fun ⟨y, hy⟩ => ?_
      rcases hy with ⟨g, rfl⟩
      exact ⟨Quotient.mk _ g, rfl⟩
    have hfin_q : Finite (AbsGal D' ⧸ H') := Subgroup.finite_quotient_of_finiteIndex
    have : Finite (φ.range ⧸ H.subgroupOf φ.range) := Finite.of_surjective ψ hsurj
    have hrel : H.relIndex φ.range ≠ 0 := by
      change Nat.card (φ.range ⧸ H.subgroupOf φ.range) ≠ 0
      exact Nat.ne_of_gt Nat.card_pos
    have hmul := Subgroup.relIndex_mul_index (H := H) (K := φ.range)
      (Subgroup.map_le_range φ H')
    constructor
    rw [← hmul]
    exact mul_ne_zero hrel hrange_fin.index_ne_zero
  refine hno H hH_fin ⟨W, ?_, hW_dim⟩
  rintro g ⟨g', hg', rfl⟩ v hv
  exact hW_sub g' hg' v hv

/-- Pure-Mathlib transitivity of `IsBaseChange` along a tower of number fields `F ⊆ D₁ ⊆ D₂`. -/
theorem isBaseChange_trans
    (F D₁ D₂ : Type) [Field F] [NumberField F] [Field D₁] [NumberField D₁]
    [Field D₂] [NumberField D₂] [Algebra F D₁] [Algebra D₁ D₂] [Algebra F D₂]
    [IsScalarTower F D₁ D₂] {n : ℕ}
    {V_F W_F : Submodule ℂ (AdelicGL F n → ℂ)}
    {V_1 W_1 : Submodule ℂ (AdelicGL D₁ n → ℂ)}
    {V_2 W_2 : Submodule ℂ (AdelicGL D₂ n → ℂ)}
    (h₁ : IsBaseChange F D₁ n V_1 W_1 V_F W_F)
    (h₂ : IsBaseChange D₁ D₂ n V_2 W_2 V_1 W_1) :
    IsBaseChange F D₂ n V_2 W_2 V_F W_F := by
  classical
  rcases h₁ with ⟨S_F, hSF⟩
  rcases h₂ with ⟨S_1, hS1⟩
  -- For each `w ∈ S_1`, collect its contraction `contractPlace F D₁ w` into `S_bad ⊆ Finset (HeightOneSpectrum (𝓞 F))`!
  let S_bad : Finset (HeightOneSpectrum (𝓞 F)) := S_F ∪ S_1.image (contractPlace F D₁)
  refine ⟨S_bad, fun v hv u huv => ?_⟩
  have hvF : v ∉ S_F := fun h => hv (Finset.mem_union_left _ h)
  let w : HeightOneSpectrum (𝓞 D₁) := contractPlace D₁ D₂ u
  have hwv : ∀ x : 𝓞 F, x ∈ v.asIdeal ↔
      (⟨algebraMap F D₁ x.1, x.2.map ((IsScalarTower.toAlgHom ℚ F D₁).restrictScalars ℤ)⟩ : 𝓞 D₁) ∈ w.asIdeal := by
    intro x
    rw [huv x]
    change _ ↔ (ringOfIntegersMap D₁ D₂
      ⟨algebraMap F D₁ x.1, x.2.map ((IsScalarTower.toAlgHom ℚ F D₁).restrictScalars ℤ)⟩) ∈ u.asIdeal
    have hcomp : ringOfIntegersMap D₁ D₂
        ⟨algebraMap F D₁ x.1, x.2.map ((IsScalarTower.toAlgHom ℚ F D₁).restrictScalars ℤ)⟩ =
        ⟨algebraMap F D₂ x.1, x.2.map ((IsScalarTower.toAlgHom ℚ F D₂).restrictScalars ℤ)⟩ := by
      apply Subtype.ext
      exact (IsScalarTower.algebraMap_apply F D₁ D₂ x.1).symm
    rw [hcomp]
    exact Iff.rfl
  have hcw : contractPlace F D₁ w = v := by
    apply HeightOneSpectrum.ext
    ext x
    exact (hwv x).symm
  have hw1 : w ∉ S_1 := fun hmem =>
    hv (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, hmem, hcw⟩))
  refine ⟨(hSF v hvF w hwv).1, fun α hα => ?_⟩
  obtain ⟨f₁, hf₁_norm, hf₁_sat⟩ := (hSF v hvF w hwv).2 α hα
  obtain ⟨f₂, hf₂_norm, hf₂_sat⟩ := (hS1 w hw1 u (fun _ => Iff.rfl)).2 (fun i => (α i) ^ f₁) hf₁_sat
  refine ⟨f₁ * f₂, ?_, ?_⟩
  · rw [pow_mul, hf₁_norm, hf₂_norm]
  · convert hf₂_sat using 1
    ext i; exact pow_mul (α i) f₁ f₂

/-- Helper: inductively climb any `IsSolvableTRCMTower F D`, preserving cuspidality,
regular algebraicity, `IsBaseChange F D`, and reducible attached member `ρ_D`. -/
theorem solvable_trcm_tower_climb
    (hL : AutomorphicLInputs) (hBC : BaseChangeInputs)
    (hG : GaloisAttachmentInputs) (hB : TheoremBTransferInputs) (hC1 : TheoremC1Inputs)
    {F D : Type} [Field F] [NumberField F] [Field D] [NumberField D] [Algebra F D]
    (htw : IsSolvableTRCMTower F D) :
    ∀ {V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)} {t : ℝ}
      {p : ℕ} [Fact p.Prime] {ι : AlgebraicClosure ℚ_[p] ≃+* ℂ} {ρ : AlgClGaloisRep F p 6},
      IsCuspidalAutomorphicRep F 6 V_pi W_pi →
      IsRegularAlgebraic F 6 V_pi W_pi →
      IsUnitaryNormalization F 6 V_pi W_pi V_R W_R t →
      IsAttachedMember F 6 V_R W_R t p ι ρ →
      IsDeRham ρ →
      ¬ IsIrreducible ρ →
      ∃ (V_piD W_piD V_RD W_RD : Submodule ℂ (AdelicGL D 6 → ℂ)) (ρ_D : AlgClGaloisRep D p 6),
        IsCuspidalAutomorphicRep D 6 V_piD W_piD ∧
        IsRegularAlgebraic D 6 V_piD W_piD ∧
        IsUnitaryNormalization D 6 V_piD W_piD V_RD W_RD t ∧
        IsBaseChange F D 6 V_RD W_RD V_R W_R ∧
        IsAttachedMember D 6 V_RD W_RD t p ι ρ_D ∧
        IsDeRham ρ_D ∧
        ¬ IsIrreducible ρ_D := by
  induction htw with
  | refl =>
    intro V_pi W_pi V_R W_R t p _ ι ρ hcusp hreg hunit hatt hdR hred
    have hR_cusp : IsCuspidalAutomorphicRep F 6 V_R W_R :=
      hL.cuspidal_satake_basics.2.1 F 6 V_pi W_pi V_R W_R t hcusp hunit
    obtain ⟨_, S₀, α₀, _, _, hα₀_sat, _⟩ :=
      hL.cuspidal_satake_basics.1 F 6 V_R W_R hR_cusp hunit.1
    refine ⟨V_pi, W_pi, V_R, W_R, ρ, hcusp, hreg, hunit, ?_, hatt, hdR, hred⟩
    refine ⟨S₀, fun v hv w hvw => ⟨⟨α₀ v, hα₀_sat v hv⟩, fun α hα => ⟨1, ?_, ?_⟩⟩⟩
    · have hveq : v = w := HeightOneSpectrum.ext (by ext x; exact hvw x)
      subst hveq; simp
    · have hveq : v = w := HeightOneSpectrum.ext (by ext x; exact hvw x)
      subst hveq; simpa using hα
  | step D₁ D₂ ℓ η _ hD₂_trcm hcyc ih =>
    intro V_pi W_pi V_R W_R t p _ ι ρ hcusp hreg hunit hatt hdR hred
    obtain ⟨V_pi1, W_pi1, V_R1, W_R1, ρ₁, hc1, hr1, hu1, hbc1, ha1, hdR1, hred1⟩ :=
      ih hcusp hreg hunit hatt hdR hred
    obtain ⟨V_pi2, W_pi2, V_R2, W_R2, hc2, hr2, hu2, hbc12⟩ :=
      prime_cyclic_trcm_step_no_split hL hBC hG hB hD₂_trcm hcyc hc1 hr1 hu1 ha1 hred1
    have hR1_cusp : IsCuspidalAutomorphicRep D₁ 6 V_R1 W_R1 :=
      hL.cuspidal_satake_basics.2.1 D₁ 6 V_pi1 W_pi1 V_R1 W_R1 t hc1 hu1
    have hR2_cusp : IsCuspidalAutomorphicRep D₂ 6 V_R2 W_R2 :=
      hL.cuspidal_satake_basics.2.1 D₂ 6 V_pi2 W_pi2 V_R2 W_R2 t hc2 hu2
    obtain ⟨ρ₂, ha2, hdR2, hiso12, _⟩ :=
      hC1.attached_restriction D₁ D₂ V_R1 W_R1 V_R2 W_R2 t p ι ρ₁ hR1_cusp hR2_cusp hbc12 ha1 hdR1
    exact ⟨V_pi2, W_pi2, V_R2, W_R2, ρ₂, hc2, hr2, hu2,
      isBaseChange_trans F D₁ D₂ hbc1 hbc12, ha2, hdR2,
      not_irreducible_of_resRep_iso hiso12 hred1⟩

/-- Pure-Mathlib linear algebra: if `A ⊕ B = ⊤` are `G_F`-subreps, `A ≤ V`, `U ≤ V`, and `U` is a
1D `H₀`-subrep, then either `U ≤ A` or the projection of `U` onto `B` along `A` is a 1D `H₀`-subrep
contained in `V ⊓ B`. -/
theorem line_projects_to_compl {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] {n : ℕ}
    {ρ : AlgClGaloisRep F p n} {H₀ : Subgroup (AbsGal F)}
    {A B V U : Submodule (AlgebraicClosure ℚ_[p]) (Fin n → AlgebraicClosure ℚ_[p])}
    (hA : IsSubrep ρ.toGL ⊤ A) (hB : IsSubrep ρ.toGL ⊤ B) (hcompl : IsCompl A B)
    (hAV : A ≤ V) (hUV : U ≤ V)
    (hUsub : IsSubrep ρ.toGL H₀ U) (hU1 : Module.finrank (AlgebraicClosure ℚ_[p]) U = 1) :
    (U ≤ A) ∨
    (∃ U' : Submodule (AlgebraicClosure ℚ_[p]) (Fin n → AlgebraicClosure ℚ_[p]),
      U' ≤ V ⊓ B ∧ IsSubrep ρ.toGL H₀ U' ∧ Module.finrank (AlgebraicClosure ℚ_[p]) U' = 1) := by
  let π : (Fin n → AlgebraicClosure ℚ_[p]) →ₗ[AlgebraicClosure ℚ_[p]] B :=
    Submodule.projectionOnto B A hcompl.symm
  let U' : Submodule (AlgebraicClosure ℚ_[p]) (Fin n → AlgebraicClosure ℚ_[p]) :=
    (U.map π).map B.subtype
  have hsplit : ∀ v : Fin n → AlgebraicClosure ℚ_[p],
      ∃ a ∈ A, v = a + (π v).1 := by
    intro v
    have hv : v ∈ A ⊔ B := hcompl.sup_eq_top ▸ trivial
    rcases Submodule.mem_sup.mp hv with ⟨a, ha, b, hb, rfl⟩
    refine ⟨a, ha, ?_⟩
    have hπ : π (a + b) = ⟨b, hb⟩ := by
      rw [map_add, Submodule.projectionOnto_apply_right hcompl.symm ⟨a, ha⟩,
        Submodule.projectionOnto_apply_left hcompl.symm ⟨b, hb⟩, zero_add]
    rw [hπ]
  have hπ_equiv : ∀ (g : AbsGal F) (v : Fin n → AlgebraicClosure ℚ_[p]),
      (π (Matrix.mulVec (ρ.toGL g).val v)).1 = Matrix.mulVec (ρ.toGL g).val (π v).1 := by
    intro g v
    obtain ⟨a, ha, hv_eq⟩ := hsplit v
    have hmul : Matrix.mulVec (ρ.toGL g).val v =
        Matrix.mulVec (ρ.toGL g).val a + Matrix.mulVec (ρ.toGL g).val (π v).1 := by
      conv_lhs => rw [hv_eq]
      exact Matrix.mulVec_add _ _ _
    have ha_mem : Matrix.mulVec (ρ.toGL g).val a ∈ A := hA g trivial a ha
    have hb_mem : Matrix.mulVec (ρ.toGL g).val (π v).1 ∈ B := hB g trivial _ (π v).2
    rw [hmul, map_add,
      Submodule.projectionOnto_apply_right hcompl.symm ⟨_, ha_mem⟩,
      Submodule.projectionOnto_apply_left hcompl.symm ⟨_, hb_mem⟩, zero_add]
  by_cases hU'bot : U' = ⊥
  · left
    intro v hv
    have hv0 : (π v).1 = 0 := by
      have hmem : (π v).1 ∈ U' := ⟨π v, ⟨v, hv, rfl⟩, rfl⟩
      rw [hU'bot] at hmem
      simpa using hmem
    obtain ⟨a, ha, hv_eq⟩ := hsplit v
    rw [hv_eq, hv0, add_zero]
    exact ha
  · right
    refine ⟨U', ?_, ?_, ?_⟩
    · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨?_, (π u).2⟩
      obtain ⟨a, ha, hu_eq⟩ := hsplit u
      have hsub : (π u).1 = u - a := eq_sub_of_add_eq' hu_eq.symm
      change (π u).1 ∈ V
      rw [hsub]
      exact V.sub_mem (hUV hu) (hAV ha)
    · rintro g hg _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨π (Matrix.mulVec (ρ.toGL g).val u),
        ⟨Matrix.mulVec (ρ.toGL g).val u, hUsub g hg u hu, rfl⟩, ?_⟩
      exact hπ_equiv g u
    · have hle : Module.finrank (AlgebraicClosure ℚ_[p]) U' ≤
          Module.finrank (AlgebraicClosure ℚ_[p]) U :=
        (Submodule.finrank_map_le B.subtype (U.map π)).trans (Submodule.finrank_map_le π U)
      have hpos : 0 < Module.finrank (AlgebraicClosure ℚ_[p]) U' := by
        by_contra h0; exact hU'bot (Submodule.finrank_eq_zero.mp (by omega))
      omega

/-- Pure-Mathlib helper for §4.2: every reducible line-free semisimple 6D rep `ρ` with a 1D
`H₀`-subrep contains an irreducible `G_F`-constituent `W` with `2 ≤ dim W ≤ 4` and a 1D
`H₀`-subrep `U ≤ W`. -/
theorem exists_irred_constituent_with_line {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    (ρ : AlgClGaloisRep F p 6) (hss : IsSemisimple ρ)
    (hred : ¬ IsIrreducible ρ) (hno_top : ¬ HasLineOn ρ ⊤)
    {H₀ : Subgroup (AbsGal F)} (hline₀ : HasLineOn ρ H₀) :
    ∃ W : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]),
      TheoremC.IsIrreducibleSubrep ρ.toGL ⊤ W ∧
      2 ≤ Module.finrank (AlgebraicClosure ℚ_[p]) W ∧
      Module.finrank (AlgebraicClosure ℚ_[p]) W ≤ 4 ∧
      ∃ U : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]),
        U ≤ W ∧ IsSubrep ρ.toGL H₀ U ∧ Module.finrank (AlgebraicClosure ℚ_[p]) U = 1 := by
  classical
  have hdim6 : Module.finrank (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]) = 6 := by simp
  have hind : ∀ d : ℕ, ∀ V : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]),
      IsSubrep ρ.toGL ⊤ V → Module.finrank (AlgebraicClosure ℚ_[p]) V = d →
      (∃ U : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]),
        U ≤ V ∧ IsSubrep ρ.toGL H₀ U ∧ Module.finrank (AlgebraicClosure ℚ_[p]) U = 1) →
      ∃ W : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]),
        W ≤ V ∧ TheoremC.IsIrreducibleSubrep ρ.toGL ⊤ W ∧
        ∃ U : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]),
          U ≤ W ∧ IsSubrep ρ.toGL H₀ U ∧ Module.finrank (AlgebraicClosure ℚ_[p]) U = 1 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro V hVsub hVd ⟨U, hUV, hUsub, hU1⟩
      by_cases hVirr : TheoremC.IsIrreducibleSubrep ρ.toGL ⊤ V
      · exact ⟨V, le_rfl, hVirr, U, hUV, hUsub, hU1⟩
      · have hVne : V ≠ ⊥ := fun hbot => by
          rw [hbot] at hUV
          have hU0 : U = ⊥ := le_bot_iff.mp hUV
          rw [hU0, finrank_bot] at hU1; omega
        obtain ⟨A, hAV, hAsub, hAne, hAirr⟩ := exists_irred_subrep_on hVsub hVne
        obtain ⟨A', hA'sub, hAA'_compl⟩ := hss A hAsub
        rcases line_projects_to_compl hAsub hA'sub hAA'_compl hAV hUV hUsub hU1 with
            hUA | ⟨U', hU'B, hU'sub, hU'1⟩
        · exact ⟨A, hAV, ⟨hAsub, hAne, hAirr⟩, U, hUA, hUsub, hU1⟩
        · let B : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]) := V ⊓ A'
          have hBsub : IsSubrep ρ.toGL ⊤ B := fun g hg v hv => ⟨hVsub g hg v hv.1, hA'sub g hg v hv.2⟩
          have hdisjAB : Disjoint A B := hAA'_compl.disjoint.mono_right inf_le_right
          have hsupAB : A ⊔ B = V := by
            rw [show B = A' ⊓ V from inf_comm V A', ← sup_inf_assoc_of_le A' hAV,
              hAA'_compl.sup_eq_top, top_inf_eq]
          have hA_pos : 0 < Module.finrank (AlgebraicClosure ℚ_[p]) A := by
            by_contra h0; exact hAne (Submodule.finrank_eq_zero.mp (by omega))
          have hsum_dim : Module.finrank (AlgebraicClosure ℚ_[p]) A +
              Module.finrank (AlgebraicClosure ℚ_[p]) B = d := by
            have h := Submodule.finrank_sup_add_finrank_inf_eq A B
            rw [hdisjAB.eq_bot, finrank_bot, add_zero, hsupAB, hVd] at h
            exact h.symm
          have hBlt : Module.finrank (AlgebraicClosure ℚ_[p]) B < d := by omega
          obtain ⟨W, hWB, hWirr, U'', hU''W, hU''sub, hU''1⟩ :=
            ih (Module.finrank (AlgebraicClosure ℚ_[p]) B) hBlt B hBsub rfl ⟨U', hU'B, hU'sub, hU'1⟩
          exact ⟨W, hWB.trans inf_le_left, hWirr, U'', hU''W, hU''sub, hU''1⟩
  rcases hline₀ with ⟨U₀, hU₀sub, hU₀1⟩
  obtain ⟨W, _, hWirr, U, hUW, hUsub, hU1⟩ :=
    hind 6 ⊤ (fun _ _ _ _ => trivial) (by simp) ⟨U₀, le_top, hU₀sub, hU₀1⟩
  have hW_pos : 0 < Module.finrank (AlgebraicClosure ℚ_[p]) W := by
    by_contra h0; exact hWirr.2.1 (Submodule.finrank_eq_zero.mp (by omega))
  have hW_ne1 : Module.finrank (AlgebraicClosure ℚ_[p]) W ≠ 1 := fun h1 => hno_top ⟨W, hWirr.1, h1⟩
  have hW_lt6 : Module.finrank (AlgebraicClosure ℚ_[p]) W < 6 := by
    have hle : Module.finrank (AlgebraicClosure ℚ_[p]) W ≤ 6 := (Submodule.finrank_le W).trans_eq hdim6
    by_contra hge
    have hWtop : W = ⊤ := Submodule.eq_top_of_finrank_eq ((by omega : _ = 6).trans hdim6.symm)
    exact hred ⟨by omega, fun X hX => by
      have := hWirr.2.2 X (hWtop ▸ le_top) hX
      simpa [hWtop] using this⟩
  have hW_ne5 : Module.finrank (AlgebraicClosure ℚ_[p]) W ≠ 5 := by
    intro h5
    obtain ⟨C, hCsub, hWC_compl⟩ := hss W hWirr.1
    have hadd : Module.finrank (AlgebraicClosure ℚ_[p]) W +
        Module.finrank (AlgebraicClosure ℚ_[p]) C = 6 := by
      rw [Submodule.finrank_add_eq_of_isCompl hWC_compl, hdim6]
    exact hno_top ⟨C, hCsub, by omega⟩
  exact ⟨W, hWirr, by omega, by omega, U, hUW, hUsub, hU1⟩

/-- Pure-Mathlib pigeonhole for §4.2: if `2 ≤ [D : K]` for number fields `K ⊆ D`, then there
exist two distinct embeddings `τ₁ ≠ τ₂ : D →+* ℂ` agreeing on `K`. -/
theorem exists_two_embeddings_agreeing_on (K D : Type) [Field K] [NumberField K]
    [Field D] [NumberField D] [Algebra K D] (hdeg : 2 ≤ Module.finrank K D) :
    ∃ τ₁ τ₂ : D →+* ℂ, τ₁ ≠ τ₂ ∧
      τ₁.comp (algebraMap K D) = τ₂.comp (algebraMap K D) := by
  have hcardK : Fintype.card (K →+* ℂ) = Module.finrank ℚ K := NumberField.Embeddings.card K ℂ
  have hcardD : Fintype.card (D →+* ℂ) = Module.finrank ℚ D := NumberField.Embeddings.card D ℂ
  have hmul : Module.finrank ℚ K * Module.finrank K D = Module.finrank ℚ D :=
    Module.finrank_mul_finrank ℚ K D
  have hposK : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hlt : Fintype.card (K →+* ℂ) < Fintype.card (D →+* ℂ) := by
    rw [hcardK, hcardD, ← hmul]
    nlinarith
  exact Fintype.exists_ne_map_eq_of_card_lt (fun τ : D →+* ℂ => τ.comp (algebraMap K D)) hlt

/-- The paper, Section 4.2: a reducible attached member of a regular algebraic `GL_6` cusp
over a totally real or CM field has NO 1-dimensional subrepresentation on ANY finite-index
subgroup `H ≤ G_F`.
The §4.2 `S_j`-solvability (`j ≤ 4`) and maximal-CM pigeonhole deduction are proved directly
in Lean! -/
theorem sec4_2_no_potential_line
    (hL : AutomorphicLInputs) (hBC : BaseChangeInputs)
    (hG : GaloisAttachmentInputs) (hB : TheoremBTransferInputs) (hC1 : TheoremC1Inputs)
    {F : Type} [Field F] [NumberField F] (hF : IsTotallyRealOrCM F)
    {V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)} {t : ℝ}
    (hcusp : IsCuspidalAutomorphicRep F 6 V_pi W_pi)
    (hreg : IsRegularAlgebraic F 6 V_pi W_pi)
    (hunit : IsUnitaryNormalization F 6 V_pi W_pi V_R W_R t)
    {p : ℕ} [Fact p.Prime] {ι : AlgebraicClosure ℚ_[p] ≃+* ℂ} {ρ : AlgClGaloisRep F p 6}
    (hatt : IsAttachedMember F 6 V_R W_R t p ι ρ)
    (hred : ¬ IsIrreducible ρ) :
    ∀ H : Subgroup (AbsGal F), H.FiniteIndex → ¬ HasLineOn ρ H := by
  intro H₀ hH₀ hline₀
  have hdR : IsDeRham ρ := isDeRham_of_attached_trcm hG hF hcusp hreg hunit hatt
  have hno_top : ¬ HasLineOn ρ ⊤ := corollary4_2_no_line hL hBC hG hC1 hcusp hreg hunit hatt hdR
  obtain ⟨W, hWirr, hW_ge2, hW_le4, U, hUW, hUsub, hU1⟩ :=
    exists_irred_constituent_with_line ρ hatt.1 hred hno_top hline₀
  obtain ⟨D, L, _, _, _, _, _, _, _, _, φ, exp_D, _, hdegD, hφ_inj, hfiber,
      ⟨W_L, hWL_sub, hWL_dim⟩, hWA⟩ :=
    hC1.clifford_line_extension F V_pi W_pi V_R W_R t p ι ρ W H₀
      hcusp hreg hunit hatt hdR hWirr hH₀ ⟨U, hUW, hUsub, hU1⟩
  -- Paper §4.2 step 1 (proved in Lean): `j = finrank W ≤ 4` ⇒ `Gal(L/F)` embeds in `S_j`, hence solvable!
  have hsolv : Group.IsSolvable (L ≃ₐ[F] L) :=
    Stage2Algebra.isSolvable_of_injective_perm_le_four hW_le4 φ hφ_inj
  -- Paper §4.2 step 2 (proved in Lean): fiber-injectivity over `F` rules out parallel exponents AND
  -- any proper maximal CM subfield `K ⊂neq D` (`[D : K] ≥ 2`)!
  have htower : IsSolvableTRCMTower F L := by
    rcases hWA hF with hconst | ⟨K, _, _, _, _, _, _, hfacK, hcm_tower⟩
    · exfalso
      obtain ⟨τ₁, τ₂, hne, hagreeF⟩ :=
        exists_two_embeddings_agreeing_on F D (by omega)
      exact hne (hfiber τ₁ τ₂ hagreeF (hconst τ₁ τ₂))
    · have hKD1 : Module.finrank K D = 1 := by
        by_contra hne1
        have hpos : 0 < Module.finrank K D := Module.finrank_pos
        obtain ⟨τ₁, τ₂, hne, hagreeK⟩ :=
          exists_two_embeddings_agreeing_on K D (by omega)
        have hagreeF : τ₁.comp (algebraMap F D) = τ₂.comp (algebraMap F D) := by
          ext x
          change τ₁ (algebraMap F D x) = τ₂ (algebraMap F D x)
          rw [IsScalarTower.algebraMap_apply F K D x]
          exact RingHom.congr_fun hagreeK (algebraMap F K x)
        exact hne (hfiber τ₁ τ₂ hagreeF (hfacK τ₁ τ₂ hagreeK))
      exact hcm_tower hKD1 hsolv
  obtain ⟨V_piL, W_piL, V_RL, W_RL, ρ_L, hcL, hrL, huL, hbcFL, haL, hdRL, _⟩ :=
    solvable_trcm_tower_climb hL hBC hG hB hC1 htower hcusp hreg hunit hatt hdR hred
  have hisoL : IsRepIso (resRep (L := L) ρ.toGL) ρ_L.toGL :=
    hG.attached_unique_and_bc.2.1 F L 6 V_R W_R V_RL W_RL t p ι ρ ρ_L hbcFL hatt haL
  have hlineL : HasLineOn ρ_L ⊤ := hasLineOn_of_iso hisoL W_L hWL_sub hWL_dim
  exact corollary4_2_no_line hL hBC hG hC1 hcL hrL huL haL hdRL hlineL

/-! ### 4. Section 4.3: Prime-Order Reduction & Full Theorem C(1) -/

/-- Helper: any nontrivial Hecke character `χ` with `χ^6 = 1` that is a self-twist of a cuspidal
unitary `R` yields a prime `ℓ ∈ {2, 3}` and a prime-order self-twist `ψ` of `R`! -/
theorem prime_order_selftwist_of_order_six
    (hL : AutomorphicLInputs)
    {D : Type} [Field D] [NumberField D]
    {V_R W_R : Submodule ℂ (AdelicGL D 6 → ℂ)} {χ : HeckeChar D}
    (hcusp : IsCuspidalAutomorphicRep D 6 V_R W_R)
    (hunit : IsUnitaryAutomorphicRep D 6 V_R W_R)
    (hχ_nt : ¬ χ.IsTrivial)
    (hχ6 : (χ.npow 6).IsTrivial)
    (hst : IsAutomorphicIso D 6 (twistSubmodule χ V_R) (twistSubmodule χ W_R) V_R W_R) :
    ∃ (ℓ : ℕ) (ψ : HeckeChar D),
      ℓ.Prime ∧ ¬ ψ.IsTrivial ∧ (ψ.npow ℓ).IsTrivial ∧
      IsAutomorphicIso D 6 (twistSubmodule ψ V_R) (twistSubmodule ψ W_R) V_R W_R := by
  by_cases h2 : (χ.npow 2).IsTrivial
  · exact ⟨2, χ, Nat.prime_two, hχ_nt, h2, hst⟩
  · by_cases h3 : (χ.npow 3).IsTrivial
    · exact ⟨3, χ, Nat.prime_three, hχ_nt, h3, hst⟩
    · -- `ψ = χ^2` is nontrivial of prime order `3` and is a self-twist of `R`!
      refine ⟨3, χ.npow 2, Nat.prime_three, h2, ?_, ?_⟩
      · intro x
        have h6x := hχ6 x
        simpa [HeckeChar.npow, HeckeChar.mul, trivialHeckeChar, mul_assoc] using h6x
      · have htw := (hL.twist_dual_compat.2.2.2 D 6 _ _ _ _).2.2.2 χ
          ((hL.twist_dual_compat.2.2.2 D 6 V_R W_R V_R W_R).2.2.1 χ hcusp.1) hcusp.1 hst
        have hχ_stab : IsStable D 6 (twistSubmodule χ V_R) := by
          have hχ_u : IsUnitaryHeckeChar χ := fun x => by
            have h6x := congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) (hχ6 x)
            have hpow : ‖(χ x : ℂ)‖ ^ 6 = 1 := by
              simpa [HeckeChar.npow, HeckeChar.mul, trivialHeckeChar, norm_mul, pow_succ] using h6x
            have hnn : 0 ≤ ‖(χ x : ℂ)‖ := norm_nonneg _
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : ‖(χ x : ℂ)‖ ^ 6 < 1 ^ 6 := pow_lt_pow_left₀ hlt hnn (by decide)
              rw [one_pow] at this; linarith
            · have : 1 ^ 6 < ‖(χ x : ℂ)‖ ^ 6 := pow_lt_pow_left₀ hgt zero_le_one (by decide)
              rw [one_pow] at this; linarith
          exact ((hL.twist_dual_compat.2.2.1 D 6 V_R W_R hcusp hunit).2.2.2 χ hχ_u).1.1.2.1
        have hcomp := isAutomorphicIso_trans hχ_stab htw hst
        have hmul2 : χ.mul χ = χ.npow 2 :=
          heckeChar_ext fun x => by simp [HeckeChar.npow, HeckeChar.mul, trivialHeckeChar]
        rwa [twistSubmodule_mul, twistSubmodule_mul, hmul2] at hcomp

/-- Pure-Mathlib helper for §4.3: any reducible line-free semisimple 6-dimensional Galois
representation has an irreducible `G_F`-subrepresentation of dimension `2` or `3`. -/
theorem exists_irred_dim2_or_3_of_reducible_no_line
    {F : Type} [Field F] {p : ℕ} [Fact p.Prime] (ρ : AlgClGaloisRep F p 6)
    (hss : IsSemisimple ρ) (hred : ¬ IsIrreducible ρ) (hnoline : ¬ HasLineOn ρ ⊤) :
    ∃ W : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]),
      TheoremC.IsIrreducibleSubrep ρ.toGL ⊤ W ∧
      (Module.finrank (AlgebraicClosure ℚ_[p]) W = 2 ∨
       Module.finrank (AlgebraicClosure ℚ_[p]) W = 3) := by
  have hdim6 : Module.finrank (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]) = 6 := by simp
  have hnot : ¬ ∀ W : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]),
      IsSubrep ρ.toGL ⊤ W → W = ⊥ ∨ W = ⊤ := fun hall => hred ⟨by omega, hall⟩
  push Not at hnot
  obtain ⟨W₀, hW₀sub, hW₀bot, hW₀top⟩ := hnot
  obtain ⟨A, hAW₀, hAsub, hAne, hAirr⟩ := exists_irred_subrep_on hW₀sub hW₀bot
  have hA_pos : 0 < Module.finrank (AlgebraicClosure ℚ_[p]) A := by
    by_contra h0; exact hAne (Submodule.finrank_eq_zero.mp (by omega))
  have hA_ne_top : A ≠ ⊤ := fun ht => hW₀top (top_unique (ht ▸ hAW₀))
  have hA_lt6 : Module.finrank (AlgebraicClosure ℚ_[p]) A < 6 := by
    have hle : Module.finrank (AlgebraicClosure ℚ_[p]) A ≤ 6 := (Submodule.finrank_le A).trans_eq hdim6
    by_contra hge
    exact hA_ne_top (Submodule.eq_top_of_finrank_eq ((by omega : _ = 6).trans hdim6.symm))
  have hA_ne1 : Module.finrank (AlgebraicClosure ℚ_[p]) A ≠ 1 := fun h1 => hnoline ⟨A, hAsub, h1⟩
  obtain ⟨B, hBsub, hAB_compl⟩ := hss A hAsub
  have hadd : Module.finrank (AlgebraicClosure ℚ_[p]) A + Module.finrank (AlgebraicClosure ℚ_[p]) B = 6 := by
    rw [Submodule.finrank_add_eq_of_isCompl hAB_compl, hdim6]
  have hB_ne1 : Module.finrank (AlgebraicClosure ℚ_[p]) B ≠ 1 := fun h1 => hnoline ⟨B, hBsub, h1⟩
  have hcases : Module.finrank (AlgebraicClosure ℚ_[p]) A = 2 ∨
      Module.finrank (AlgebraicClosure ℚ_[p]) A = 3 ∨
      Module.finrank (AlgebraicClosure ℚ_[p]) A = 4 := by omega
  rcases hcases with h2 | h3 | h4
  · exact ⟨A, ⟨hAsub, hAne, hAirr⟩, Or.inl h2⟩
  · exact ⟨A, ⟨hAsub, hAne, hAirr⟩, Or.inr h3⟩
  · have hB2 : Module.finrank (AlgebraicClosure ℚ_[p]) B = 2 := by omega
    refine ⟨B, ⟨hBsub, fun h0 => by rw [h0, finrank_bot] at hB2; omega, fun U hUB hUsub => ?_⟩, Or.inl hB2⟩
    by_cases hUb : U = ⊥
    · exact Or.inl hUb
    · right
      have hUp : 0 < Module.finrank (AlgebraicClosure ℚ_[p]) U := by
        by_contra h0; exact hUb (Submodule.finrank_eq_zero.mp (by omega))
      have hUle : Module.finrank (AlgebraicClosure ℚ_[p]) U ≤ 2 := hB2 ▸ Submodule.finrank_mono hUB
      have hUne1 : Module.finrank (AlgebraicClosure ℚ_[p]) U ≠ 1 := fun h1 => hnoline ⟨U, hUsub, h1⟩
      exact Submodule.eq_of_le_of_finrank_eq hUB (by omega)

/-- **The paper, Theorem C(1) (complete).** -/
theorem theoremC1_full
    (hL : AutomorphicLInputs) (hBC : BaseChangeInputs)
    (hG : GaloisAttachmentInputs) (hB : TheoremBTransferInputs) (hC1 : TheoremC1Inputs) :
    TheoremC1_Statement := by
  intro F _ _ hF V_pi W_pi V_R W_R t hcusp hreg hunit
  refine ⟨fun p _ ι ρ hatt =>
    corollary4_2_no_line hL hBC hG hC1 hcusp hreg hunit hatt
      (isDeRham_of_attached_trcm hG hF hcusp hreg hunit hatt), ?_⟩
  intro p₀ _ ι₀ ρ₀ hatt₀ hred₀
  have hdR₀ : IsDeRham ρ₀ := isDeRham_of_attached_trcm hG hF hcusp hreg hunit hatt₀
  have hno_pot : ∀ H : Subgroup (AbsGal F), H.FiniteIndex → ¬ HasLineOn ρ₀ H :=
    sec4_2_no_potential_line hL hBC hG hB hC1 hF hcusp hreg hunit hatt₀ hred₀
  refine ⟨hno_pot, ?_⟩
  -- Induct on `IsPrimeCyclicTower`: maintain `(hD_cusp, hD_reg, hD_unit, ∃ ρ_D, attached ∧ deRham ∧ reducible ∧ no potential line)`!
  have hinv : ∀ (D : Type) [Field D] [NumberField D]
      (V_piD W_piD V_RD W_RD : Submodule ℂ (AdelicGL D 6 → ℂ)),
      IsPrimeCyclicTower F V_pi W_pi V_R W_R t D V_piD W_piD V_RD W_RD →
      IsCuspidalAutomorphicRep D 6 V_piD W_piD ∧
      IsRegularAlgebraic D 6 V_piD W_piD ∧
      IsUnitaryNormalization D 6 V_piD W_piD V_RD W_RD t ∧
      ∃ ρ_D : AlgClGaloisRep D p₀ 6,
        IsAttachedMember D 6 V_RD W_RD t p₀ ι₀ ρ_D ∧
        IsDeRham ρ_D ∧
        ¬ IsIrreducible ρ_D ∧
        ∀ H : Subgroup (AbsGal D), H.FiniteIndex → ¬ HasLineOn ρ_D H := by
    intro D _ _ V_piD W_piD V_RD W_RD htw
    induction htw with
    | refl => exact ⟨hcusp, hreg, hunit, ρ₀, hatt₀, hdR₀, hred₀, hno_pot⟩
    | step D₁ V_pi1 W_pi1 V_R1 W_R1 D₂ ℓ η V_pi2 W_pi2 V_R2 W_R2
        _ _ hc2 hr2 hu2 hbc2 ih =>
      obtain ⟨hc1, _, hu1, ρ₁, hρ₁_att, hρ₁_dR, hρ₁_red, hρ₁_nopot⟩ := ih
      have hR1_cusp : IsCuspidalAutomorphicRep D₁ 6 V_R1 W_R1 :=
        hL.cuspidal_satake_basics.2.1 D₁ 6 V_pi1 W_pi1 V_R1 W_R1 t hc1 hu1
      have hR2_cusp : IsCuspidalAutomorphicRep D₂ 6 V_R2 W_R2 :=
        hL.cuspidal_satake_basics.2.1 D₂ 6 V_pi2 W_pi2 V_R2 W_R2 t hc2 hu2
      obtain ⟨ρ₂, hρ₂_att, hρ₂_dR, hiso12, hrange_fin⟩ :=
        hC1.attached_restriction D₁ D₂ V_R1 W_R1 V_R2 W_R2 t p₀ ι₀ ρ₁ hR1_cusp hR2_cusp hbc2 hρ₁_att hρ₁_dR
      exact ⟨hc2, hr2, hu2, ρ₂, hρ₂_att, hρ₂_dR,
        not_irreducible_of_resRep_iso hiso12 hρ₁_red,
        no_potential_line_of_resRep_iso hiso12 hrange_fin hρ₁_nopot⟩
  intro D _ _ V_piD W_piD V_RD W_RD htw
  obtain ⟨hD_cusp, hD_reg, hD_unit, ρ_D, hρD_att, hρD_dR, hρD_red, hρD_nopot⟩ :=
    hinv D V_piD W_piD V_RD W_RD htw
  have hRD_cusp : IsCuspidalAutomorphicRep D 6 V_RD W_RD :=
    hL.cuspidal_satake_basics.2.1 D 6 V_piD W_piD V_RD W_RD t hD_cusp hD_unit
  have hno_st : ∀ χ : HeckeChar D, ¬ χ.IsTrivial →
      ¬ IsAutomorphicIso D 6 (twistSubmodule χ V_RD) (twistSubmodule χ W_RD) V_RD W_RD := by
    intro χ hχ_nt hst
    -- Central character identity gives `χ^6 = 1` (for ANY Hecke character `χ`, automatically unitary)!
    obtain ⟨ω_D, _, _, _, hωD_cc, _, _⟩ := hL.cuspidal_satake_basics.1 D 6 V_RD W_RD hRD_cusp hD_unit.1
    have hRD_tw_rep : IsAutomorphicRep D 6 (twistSubmodule χ V_RD) (twistSubmodule χ W_RD) :=
      (hL.twist_dual_compat.2.2.2 D 6 V_RD W_RD V_RD W_RD).2.2.1 χ hRD_cusp.1
    have hcc_tw : HasCentralCharacter D 6 (twistSubmodule χ V_RD) (twistSubmodule χ W_RD)
        (ω_D.mul (χ.npow 6)) := (hL.twist_dual_compat.2.1 D 6 V_RD W_RD ω_D χ hωD_cc).2
    have hχ6 : (χ.npow 6).IsTrivial := fun x => by
      have heq := hL.twist_dual_compat.1 D 6 _ _ _ _ _ _ hRD_tw_rep hRD_cusp.1 hst hcc_tw hωD_cc x
      have h1 : ω_D x * (χ.npow 6) x = ω_D x := heq
      exact mul_left_cancel (a := ω_D x) (h1.trans (mul_one _).symm)
    obtain ⟨ℓ, ψ, hℓp, hψnt, hψℓ, hψst⟩ :=
      prime_order_selftwist_of_order_six hL hRD_cusp hD_unit.1 hχ_nt hχ6 hst
    have hno_line_D : ¬ HasLineOn ρ_D ⊤ :=
      corollary4_2_no_line hL hBC hG hC1 hD_cusp hD_reg hD_unit hρD_att hρD_dR
    obtain ⟨χ_gal, T, _, hχ_nt_g, hχ_ord_g, hχ_fin, hTint, hT_pres⟩ :=
      hC1.ht_regular_selftwist D V_piD W_piD V_RD W_RD t ℓ ψ p₀ ι₀ ρ_D
        hD_cusp hD_reg hD_unit hρD_att hρD_dR hℓp hψnt hψℓ hψst
    -- Paper §4.3 eigenspace splitting proved in pure Lean via `prime_selftwist_irred_subrep_eigenspace`!
    obtain ⟨W, hWirr, hWdim⟩ :=
      exists_irred_dim2_or_3_of_reducible_no_line ρ_D hρD_att.1 hρD_red hno_line_D
    obtain ⟨E, _, hE_sub, hE_dim⟩ :=
      prime_selftwist_irred_subrep_eigenspace hℓp ρ_D.toGL W hWirr.1 hWirr.2.1 hWirr.2.2
        χ_gal hχ_nt_g hχ_ord_g T (hT_pres W hWirr) hTint
    have hℓ_ge2 : 2 ≤ ℓ := hℓp.two_le
    have hE1 : Module.finrank (AlgebraicClosure ℚ_[p₀]) E = 1 := by
      rcases hWdim with h2 | h3
      · rw [h2] at hE_dim
        have hE_pos : 1 ≤ Module.finrank (AlgebraicClosure ℚ_[p₀]) E :=
          Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hE_dim; omega
        have hle : ℓ ≤ 2 := by nlinarith
        have hℓ2 : ℓ = 2 := by omega
        subst hℓ2; omega
      · rw [h3] at hE_dim
        have hE_pos : 1 ≤ Module.finrank (AlgebraicClosure ℚ_[p₀]) E :=
          Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hE_dim; omega
        have hle : ℓ ≤ 3 := by nlinarith
        have hℓ23 : ℓ = 2 ∨ ℓ = 3 := by omega
        rcases hℓ23 with rfl | rfl <;> omega
    exact hρD_nopot χ_gal.ker hχ_fin ⟨E, hE_sub, hE1⟩
  refine ⟨hno_st, ?_⟩
  intro D' _ _ _ ℓ η hcyc
  refine (hBC.cyclic_base_change D D' ℓ 6 (by omega) η V_piD W_piD V_RD W_RD t hcyc hD_cusp hD_reg hD_unit).1 ?_
  intro k hk1 hkℓ hst
  -- `η^k` (`1 ≤ k < ℓ`) is unitary and nontrivial (since `η` has prime order `ℓ`)!
  have hη_unit : IsUnitaryHeckeChar η := fun x => by
    have hℓx := congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) (hcyc.2.2.2.2.1 x)
    have hpow : ‖(η x : ℂ)‖ ^ ℓ = 1 := by
      -- Prove `‖(η.npow m x : ℂ)‖ = ‖(η x : ℂ)‖ ^ m` by induction on `m`!
      have hnp : ∀ m : ℕ, ‖((η.npow m) x : ℂ)‖ = ‖(η x : ℂ)‖ ^ m := fun m => by
        induction m with
        | zero => simp [HeckeChar.npow, trivialHeckeChar]
        | succ m ih =>
          change ‖((η.npow m) x : ℂ) * (η x : ℂ)‖ = _
          rw [norm_mul, ih, pow_succ]
      rw [← hnp ℓ]
      simpa using hℓx
    have hpos : 0 ≤ ‖(η x : ℂ)‖ := norm_nonneg _
    have hℓ0 : ℓ ≠ 0 := hcyc.1.ne_zero
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ‖(η x : ℂ)‖ ^ ℓ < 1 ^ ℓ := pow_lt_pow_left₀ hlt hpos hℓ0
      rw [one_pow] at this; linarith
    · have : 1 ^ ℓ < ‖(η x : ℂ)‖ ^ ℓ := pow_lt_pow_left₀ hgt zero_le_one hℓ0
      rw [one_pow] at this; linarith
  have hηk_nt : ¬ (η.npow k).IsTrivial := by
    intro htriv
    have hcop : Nat.Coprime k ℓ :=
      ((hcyc.1.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hk1 hkℓ)).symm
    -- `η^k = 1` and `η^ℓ = 1` with `gcd(k, ℓ) = 1` forces `η = 1`!
    have hη_triv : η.IsTrivial := fun x => by
      have hxk : (η x) ^ k = 1 := by
        have hnp : ∀ m : ℕ, (η.npow m) x = (η x) ^ m := fun m => by
          induction m with
          | zero => rfl
          | succ m ih =>
            change (η.npow m) x * η x = (η x) ^ (m + 1)
            rw [ih, pow_succ]
        rw [← hnp k]; exact htriv x
      have hxℓ : (η x) ^ ℓ = 1 := by
        have hnp : ∀ m : ℕ, (η.npow m) x = (η x) ^ m := fun m => by
          induction m with
          | zero => rfl
          | succ m ih =>
            change (η.npow m) x * η x = (η x) ^ (m + 1)
            rw [ih, pow_succ]
        rw [← hnp ℓ]; exact hcyc.2.2.2.2.1 x
      have hord_dvd_k : orderOf (η x) ∣ k := orderOf_dvd_of_pow_eq_one hxk
      have hord_dvd_ℓ : orderOf (η x) ∣ ℓ := orderOf_dvd_of_pow_eq_one hxℓ
      have hord1 : orderOf (η x) = 1 := Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd hord_dvd_k hord_dvd_ℓ)
      exact orderOf_eq_one_iff.mp hord1
    exact hcyc.2.2.2.1 hη_triv
  exact hno_st (η.npow k) hηk_nt hst

end P102_1D.Section4
