-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import P102_1D.Section3_Rank4
public import P102_1D.TheoremB_Statements
public import P102_1D.TheoremB_Helpers
public import P102_1D.Perm4AndWeights
public import P102_1D.RepAlgebra

@[expose] public section

/-!
# Complete Proof of Theorem B of the paper (Section 5)

Proves `theoremB_full : TheoremB_Statement` (completely proved, no custom axioms, verified on the five real
foundational objects of `P102_1D` from the explicitly named published external inputs in
`P102_1D.External`):
1. `sym2_pole_gives_multiplier_and_delta_sq` (§5 intro): a `Sym² ⊗ d⁻¹` pole at `s = 1` forces
   `IsOrdinaryMultiplier F 6 V_R W_R d` and `(ω_R / d^3)^2 = 1`.
2. `moeglin_waldspurger_forces_cuspidal` (§5.1): any unitary discrete `P` on `GL_4` with
   `R = η ⊗ ∧² P` is cuspidal, by `[MW]` and Ramanujan bound exclusion (`mw_binary_speh_violates_ramanujan`,
   `mw_char_speh_violates_ramanujan`).
3. `no_quad_selftwist_of_twisted_ext2` (§5.3): if `R = η ⊗ ∧² P` is a regular algebraic `GL_6`
   cusp, then `P` admits no quadratic self-twist `P ⊗ η_quad ≃ P`, by `[AC]` quadratic base change,
   Ramakrishnan's binary tensor transfer `[Ra, Thm M]`, and isobaric uniqueness `[Co]`.
4. `theoremB_twisted_wedge2_CM` (§§5.2–5.3): over a CM field, every attached member of a regular
   algebraic `GL_6` cusp `R = η ⊗ ∧² P` (`η` unitary, `P` unitary cuspidal) is irreducible, via
   Kim's transfer `[Ki]`, `pair_sums_distinct_no_reflection`, Chevalley's theorem `[Ch]`,
   Corollary 3.3 (`corollary3_3_rank4_irreducible`), Clifford/Weyl classification,
   `perm4_transitive_dichotomy`, `wedge2_of_four_lines_irreducible`, and
   `no_quad_selftwist_of_twisted_ext2`.
5. `theoremB_sym2_pole_delta_one_CM` (§5.1): over a CM field, a `Sym² ⊗ d⁻¹` pole with `δ = 1`
   descends to `GSpin_6` (`[HS]`/`[GT]`), restricts to `GL_4` (`[GT]`/`[AsC]`), forces cuspidality,
   and concludes irreducibility by `theoremB_twisted_wedge2_CM`.
6. `theoremB_full : TheoremB_Statement` (§5.4): covers both totally real and CM fields, both
   `δ = 1` and nontrivial `δ` with TR/CM quadratic field `L / F` (using Lemma 3.1 when `R` splits
   on `L`), and arbitrary (possibly non-unitary) twisted `∧² GL_4` transfers by eliminating the
   real norm shift via `ext2Spectrum_prod_fin4` / `twistSpectrum_prod`.
-/

noncomputable section

open Finset IsDedekindDomain NumberField
open P102_1D.Automorphic P102_1D.LFunctions P102_1D.Galois P102_1D.Monodromy P102_1D.GSpin6
  P102_1D.External P102_1D.Helpers P102_1D.Transfer P102_1D.AutoHelpers P102_1D.Weights
  P102_1D.RepAlgebra P102_1D.Section3 P102_1D.TheoremB P102_1D.TheoremBHelpers P102_1D.VirtualL

namespace P102_1D.Section5

/-! ### 1. Section 5 Intro: `Sym² ⊗ d⁻¹` Pole Gives Multiplier `d` and `δ^2 = 1` -/

theorem sym2_pole_gives_multiplier_and_delta_sq
    (hL : AutomorphicLInputs)
    {F : Type} [Field F] [NumberField F]
    {V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)} {ω_R d : HeckeChar F}
    {S : Finset (HeightOneSpectrum (𝓞 F))} {α : SatakeFamily F 6}
    (hcusp : IsCuspidalAutomorphicRep F 6 V_R W_R)
    (hunit : IsUnitaryAutomorphicRep F 6 V_R W_R)
    (hcc : HasCentralCharacter F 6 V_R W_R ω_R)
    (hd_unit : IsUnitaryHeckeChar d)
    (hd_unram : ∀ v, v ∉ S → IsHeckeCharUnramifiedAt d v)
    (hα : IsSatakeFamilyOf F 6 V_R W_R S α)
    (hpole : HasEulerPoleAt S (sym2LocalFactors F S α d.inv) 1) :
    IsOrdinaryMultiplier F 6 V_R W_R d ∧
    ∀ x, ((ω_R.mul (d.mul (d.mul d)).inv).mul (ω_R.mul (d.mul (d.mul d)).inv)) x = 1 := by
  have hmult_inv : IsOrdinaryMultiplier F 6 V_R W_R d.inv.inv :=
    sym2_or_ext2_pole_gives_multiplier hL (by omega) hcusp hunit hcc hα
      (heckeChar_inv_unitary hd_unit) (fun v hv => heckeChar_inv_unramified (hd_unram v hv))
      (Or.inl hpole)
  have hmult : IsOrdinaryMultiplier F 6 V_R W_R d := by
    rwa [heckeChar_inv_inv] at hmult_inv
  refine ⟨hmult, fun x => ?_⟩
  have hcc_d : HasCentralCharacter F 6 (contragredientSubmodule V_R) (contragredientSubmodule W_R) ω_R.inv :=
    (hL.twist_dual_compat.2.1 F 6 V_R W_R ω_R d hcc).1
  have hcc_tw : HasCentralCharacter F 6
      (twistSubmodule d (contragredientSubmodule V_R))
      (twistSubmodule d (contragredientSubmodule W_R))
      (ω_R.inv.mul (d.npow 6)) :=
    (hL.twist_dual_compat.2.1 F 6 (contragredientSubmodule V_R) (contragredientSubmodule W_R) ω_R.inv d hcc_d).2
  have hRd_prop := hL.twist_dual_compat.2.2.1 F 6 V_R W_R hcusp hunit
  have hRd_tw_cusp : IsCuspidalAutomorphicRep F 6
      (twistSubmodule d (contragredientSubmodule V_R))
      (twistSubmodule d (contragredientSubmodule W_R)) :=
    ((hL.twist_dual_compat.2.2.1 F 6 _ _ hRd_prop.1 hRd_prop.2.1).2.2.2 d hd_unit).1
  have heq := hL.twist_dual_compat.1 F 6 _ _ _ _ _ _ hRd_tw_cusp.1 hcusp.1 hmult hcc_tw hcc x
  have h1 : (ω_R x)⁻¹ * (d x) ^ 6 = ω_R x := by
    simpa [HeckeChar.mul, HeckeChar.inv, HeckeChar.npow, trivialHeckeChar, pow_succ] using heq
  change (ω_R x * (d x * (d x * d x))⁻¹) * (ω_R x * (d x * (d x * d x))⁻¹) = 1
  have hsq : ω_R x * ω_R x = (d x) ^ 6 := by
    calc ω_R x * ω_R x = ω_R x * ((ω_R x)⁻¹ * (d x) ^ 6) := by rw [h1]
      _ = (d x) ^ 6 := by group
  have h3 : (d x * (d x * d x)) * (d x * (d x * d x)) = (d x) ^ 6 := by
    apply Units.ext; push_cast; ring
  have hinv6 : ((d x * (d x * d x))⁻¹) * ((d x * (d x * d x))⁻¹) = ((d x) ^ 6)⁻¹ := by
    rw [← h3]; exact (mul_inv_rev _ _).symm
  calc (ω_R x * (d x * (d x * d x))⁻¹) * (ω_R x * (d x * (d x * d x))⁻¹)
      = (ω_R x * ω_R x) * ((d x * (d x * d x))⁻¹ * (d x * (d x * d x))⁻¹) := by
          apply Units.ext; push_cast; ring
    _ = (d x) ^ 6 * ((d x) ^ 6)⁻¹ := by rw [hsq, hinv6]
    _ = 1 := mul_inv_cancel _

/-! ### 2. Section 5.1: Mœglin–Waldspurger Residual Exclusion Forces `P` Cuspidal -/

theorem moeglin_waldspurger_forces_cuspidal
    (hL : AutomorphicLInputs) (hB : TheoremBTransferInputs)
    {F : Type} [Field F] [NumberField F]
    {V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)} {η : HeckeChar F}
    {V_P W_P : Submodule ℂ (AdelicGL F 4 → ℂ)}
    (hR_cusp : IsCuspidalAutomorphicRep F 6 V_R W_R)
    (hR_unit : IsUnitaryAutomorphicRep F 6 V_R W_R)
    (hη_unit : IsUnitaryHeckeChar η)
    (hP_disc : IsDiscreteAutomorphicRepGL F 4 V_P W_P)
    (htr : IsTwistedExtSquareTransfer F V_R W_R η V_P W_P) :
    IsCuspidalAutomorphicRep F 4 V_P W_P := by
  classical
  rcases hB.moeglin_waldspurger_gl4 F V_P W_P hP_disc with hcusp | ⟨S₁, hbin | hchr⟩
  · exact hcusp
  · exfalso
    rcases htr with ⟨S₀, hS₀⟩
    obtain ⟨v, hv⟩ := exists_place_not_mem F (S₀ ∪ S₁)
    have hv0 : v ∉ S₀ := fun h => hv (Finset.mem_union_left S₁ h)
    have hv1 : v ∉ S₁ := fun h => hv (Finset.mem_union_right S₀ h)
    obtain ⟨hηv, _, hmatch⟩ := hS₀ v hv0
    obtain ⟨β, b₁, b₂, hβ_sat, hb_norm, hβ0, hβ1⟩ := hbin v hv1
    obtain ⟨α, hα_sat, hspec⟩ := hmatch β hβ_sat
    have hram := hL.ramanujan_fin F 6 V_R W_R hR_cusp hR_unit v α hα_sat
    exact mw_binary_speh_violates_ramanujan hram.1 (heckeLocalVal_norm_one hη_unit hηv)
      (fun i => (hram.2 i).2) hspec hb_norm ⟨hβ0, hβ1⟩
  · exfalso
    rcases htr with ⟨S₀, hS₀⟩
    obtain ⟨v, hv⟩ := exists_place_not_mem F (S₀ ∪ S₁)
    have hv0 : v ∉ S₀ := fun h => hv (Finset.mem_union_left S₁ h)
    have hv1 : v ∉ S₁ := fun h => hv (Finset.mem_union_right S₀ h)
    obtain ⟨hηv, _, hmatch⟩ := hS₀ v hv0
    obtain ⟨β, c, hβ_sat, hc_norm, hβ0, hβ1⟩ := hchr v hv1
    obtain ⟨α, hα_sat, hspec⟩ := hmatch β hβ_sat
    have hram := hL.ramanujan_fin F 6 V_R W_R hR_cusp hR_unit v α hα_sat
    exact mw_char_speh_violates_ramanujan hram.1 (heckeLocalVal_norm_one hη_unit hηv)
      (fun i => (hram.2 i).2) hspec hc_norm ⟨hβ0, hβ1⟩

/-! ### 3. Section 5.3: No Quadratic Self-Twist for `P` When `R = η ∧² P` -/

theorem no_quad_selftwist_of_twisted_ext2
    (hL : AutomorphicLInputs) (hBC : BaseChangeInputs) (hB : TheoremBTransferInputs)
    {F : Type} [Field F] [NumberField F]
    {V_pi6 W_pi6 V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)} {t₆ : ℝ}
    {η : HeckeChar F}
    {V_pi4 W_pi4 V_P W_P : Submodule ℂ (AdelicGL F 4 → ℂ)} {t₄ : ℝ}
    (h6_cusp : IsCuspidalAutomorphicRep F 6 V_pi6 W_pi6)
    (h6_reg : IsRegularAlgebraic F 6 V_pi6 W_pi6)
    (h6_unit : IsUnitaryNormalization F 6 V_pi6 W_pi6 V_R W_R t₆)
    (hη_unit : IsUnitaryHeckeChar η)
    (h4_cusp : IsCuspidalAutomorphicRep F 4 V_pi4 W_pi4)
    (h4_reg : IsRegularAlgebraic F 4 V_pi4 W_pi4)
    (h4_unit : IsUnitaryNormalization F 4 V_pi4 W_pi4 V_P W_P t₄)
    (htr : IsTwistedExtSquareTransfer F V_R W_R η V_P W_P)
    {L : Type} [Field L] [NumberField L] [Algebra F L] {η_quad : HeckeChar F}
    (hcyc : IsPrimeCyclicExtension F L 2 η_quad)
    (hst : IsAutomorphicIso F 4 (twistSubmodule η_quad V_P) (twistSubmodule η_quad W_P) V_P W_P) :
    False := by
  classical
  have hR_cusp : IsCuspidalAutomorphicRep F 6 V_R W_R :=
    hL.cuspidal_satake_basics.2.1 F 6 V_pi6 W_pi6 V_R W_R t₆ h6_cusp h6_unit
  -- 1. Base-change `P` along `L / F`: splits into two unitary cusps `P_0, P_1` on `GL_2(𝔸_L)`!
  have hst_ex : ∃ k : ℕ, 1 ≤ k ∧ k < 2 ∧
      IsAutomorphicIso F 4 (twistSubmodule (η_quad.npow k) V_P) (twistSubmodule (η_quad.npow k) W_P)
        V_P W_P := ⟨1, le_rfl, by omega, by rwa [heckeChar_npow_one]⟩
  obtain ⟨_, V_sub, W_sub, V_pi_sub, W_pi_sub, t_sub, _, hsub_props,
      ⟨_, _, _, _, _, _, S_LP, α_sub, hα_sub_sat, hP_bc_match, _⟩⟩ :=
    (hBC.cyclic_base_change F L 2 4 (by omega) η_quad V_pi4 W_pi4 V_P W_P t₄ hcyc h4_cusp h4_reg h4_unit).2 hst_ex
  have hsub_cusp : ∀ i : Fin 2, IsCuspidalAutomorphicRep L 2 (V_sub i) (W_sub i) := fun i =>
    hL.cuspidal_satake_basics.2.1 L 2 (V_pi_sub i) (W_pi_sub i) (V_sub i) (W_sub i) t_sub
      (hsub_props i).1 (hsub_props i).2.2
  have hsub_unit : ∀ i : Fin 2, IsUnitaryAutomorphicRep L 2 (V_sub i) (W_sub i) := fun i =>
    (hsub_props i).2.2.1
  -- 2. Pull back `η` to `η_L` on `L`.
  rcases htr with ⟨S_tr, hS_tr⟩
  obtain ⟨η_L, S_ηL, hηL_unit, hηL_unr, hηL_val⟩ :=
    hBC.hecke_base_change F L η S_tr hη_unit (fun v hv => (hS_tr v hv).1)
  -- 3. Ramakrishnan's binary tensor transfer gives an isobaric sum containing a `GL_1` summand!
  let S_ram_in : Finset (HeightOneSpectrum (𝓞 L)) := S_LP ∪ S_ηL
  obtain ⟨S_ram, k₂, dims₂, Vs₂, Ws₂, γs₂, hS_ram_sub, hk₂_one, hγ₂_props, hram_match⟩ :=
    hB.ramakrishnan_binary_tensor L (V_sub 0) (W_sub 0) (V_sub 1) (W_sub 1) η_L S_ram_in
      (α_sub 0) (α_sub 1) (hsub_cusp 0) (hsub_unit 0) (hsub_cusp 1) (hsub_unit 1)
      hηL_unit (fun w hw => hηL_unr w (fun h => hw (Finset.mem_union_right S_LP h)))
      (fun w hw => hα_sub_sat 0 w (fun h => hw (Finset.mem_union_left S_ηL h)))
      (fun w hw => hα_sub_sat 1 w (fun h => hw (Finset.mem_union_left S_ηL h)))
  obtain ⟨S_tr_above, hS_tr_above⟩ := exists_finset_above F L S_tr
  -- Helper: given any `S_bad` and rank-`≥ 2` cuspidal family matching `(stdSpectrum α).map (· ^ f)`
  -- at every `w ∉ S_bad` for SOME `(β, α)` from `hS_tr (contractPlace w)`, derive `False` via GSMO!
  have hfinish : ∀ (S_LR : Finset (HeightOneSpectrum (𝓞 L)))
      (k₁ : ℕ) (dims₁ : Fin k₁ → ℕ)
      (Vs₁ Ws₁ : ∀ i : Fin k₁, Submodule ℂ (AdelicGL L (dims₁ i) → ℂ))
      (αs₁ : ∀ i : Fin k₁, SatakeFamily L (dims₁ i)),
      (∀ i, 2 ≤ dims₁ i ∧
        IsCuspidalAutomorphicRep L (dims₁ i) (Vs₁ i) (Ws₁ i) ∧
        IsUnitaryAutomorphicRep L (dims₁ i) (Vs₁ i) (Ws₁ i) ∧
        IsSatakeFamilyOf L (dims₁ i) (Vs₁ i) (Ws₁ i) S_LR (αs₁ i)) →
      (∀ (w : HeightOneSpectrum (𝓞 L)), w ∉ S_LR → w ∉ S_tr_above →
        ∃ (β : Fin 4 → ℂ) (α : Fin 6 → ℂ) (f_deg : ℕ),
          SatakeAt F 4 V_P W_P (contractPlace F L w) β ∧
          SatakeAt F 6 V_R W_R (contractPlace F L w) α ∧
          stdSpectrum α = twistSpectrum (heckeLocalVal F η (contractPlace F L w)) (ext2Spectrum β) ∧
          (placeNorm F (contractPlace F L w)) ^ f_deg = placeNorm L w ∧
          (stdSpectrum α).map (· ^ f_deg) = ∑ i : Fin k₁, stdSpectrum (αs₁ i w)) →
      False := by
    intro S_LR k₁ dims₁ Vs₁ Ws₁ αs₁ hα₁_props hα₁_match
    let S_all : Finset (HeightOneSpectrum (𝓞 L)) := S_LR ∪ S_ram ∪ S_tr_above
    refine hL.isobaric_uniqueness.2 L S_all k₁ k₂ dims₁ dims₂ Vs₁ Ws₁ Vs₂ Ws₂ αs₁ γs₂
      (fun i => ⟨(hα₁_props i).1, (hα₁_props i).2.1, (hα₁_props i).2.2.1,
        fun w hw => (hα₁_props i).2.2.2 w (fun h => hw (Finset.mem_union_left _ (Finset.mem_union_left _ h)))⟩)
      (fun j => ⟨(hγ₂_props j).1, (hγ₂_props j).2.2.1, (hγ₂_props j).2.2.2.1,
        fun w hw => (hγ₂_props j).2.2.2.2 w (fun h => hw (Finset.mem_union_left _ (Finset.mem_union_right _ h)))⟩)
      hk₂_one ?_
    intro w hw
    have hw_LR : w ∉ S_LR := fun h => hw (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hw_ram : w ∉ S_ram := fun h => hw (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hw_tr : w ∉ S_tr_above := fun h => hw (Finset.mem_union_right _ h)
    have hw_LP : w ∉ S_LP := fun h => hw_ram (hS_ram_sub (Finset.mem_union_left _ h))
    have hw_ηL : w ∉ S_ηL := fun h => hw_ram (hS_ram_sub (Finset.mem_union_right _ h))
    let v := contractPlace F L w
    have hv_tr : v ∉ S_tr := hS_tr_above w hw_tr
    obtain ⟨β, α, f₁, hβ_sat, hα_sat, hspec, hf₁_norm, hsum₁⟩ := hα₁_match w hw_LR hw_tr
    obtain ⟨f₂, hf₂_norm, hP_sum⟩ := hP_bc_match v w hw_LP (fun _ => Iff.rfl) β hβ_sat
    have hq_gt : 1 < (placeNorm F v : ℝ) := (hL.ramanujan_fin F 6 V_R W_R hR_cusp h6_unit.1 v α hα_sat).1
    have hq_ge2 : 2 ≤ placeNorm F v := by
      have : 1 < placeNorm F v := by exact_mod_cast hq_gt
      omega
    have hf_eq : f₁ = f₂ :=
      Nat.pow_right_injective hq_ge2 (hf₁_norm.trans hf₂_norm.symm)
    subst hf_eq
    have hη_pow : heckeLocalVal L η_L w = (heckeLocalVal F η v) ^ f₁ :=
      hηL_val v w hv_tr hw_ηL (fun _ => Iff.rfl) f₁ hf₁_norm
    let γ4 : Fin 4 → ℂ := fun j =>
      if h : j.val < 2 then α_sub 0 w ⟨j.val, h⟩ else α_sub 1 w ⟨j.val - 2, by omega⟩
    have hstd_γ4 : stdSpectrum γ4 = stdSpectrum (α_sub 0 w) + stdSpectrum (α_sub 1 w) := by
      unfold stdSpectrum
      simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two, Fin.reduceSucc, γ4, Fin.val_zero, Fin.val_one, Fin.val_two]
      change Multiset.ofList [α_sub 0 w 0, α_sub 0 w 1, α_sub 1 w 0, α_sub 1 w 1] =
        Multiset.ofList [α_sub 0 w 0, α_sub 0 w 1] + Multiset.ofList [α_sub 1 w 0, α_sub 1 w 1]
      rfl
    have hstd_eq : stdSpectrum (fun i => (β i) ^ f₁) = stdSpectrum γ4 := by
      rw [stdSpectrum_pow, hP_sum, Fin.sum_univ_two, hstd_γ4]
    rw [← hsum₁, hspec, ← twistSpectrum_pow, ← hη_pow, ← ext2Spectrum_pow,
      ext2Spectrum_eq_of_stdSpectrum_eq hstd_eq, hram_match w hw_ram]
  -- 4. Split on whether `R` itself has `η_quad` self-twist!
  by_cases hRst : ∃ k : ℕ, 1 ≤ k ∧ k < 2 ∧
      IsAutomorphicIso F 6 (twistSubmodule (η_quad.npow k) V_R) (twistSubmodule (η_quad.npow k) W_R)
        V_R W_R
  · obtain ⟨_, V_r, W_r, V_pir, W_pir, t_r, _, hr_props, ⟨_, _, _, _, _, _, S_Lr, α_r, hαr_sat, hR_match, _⟩⟩ :=
      (hBC.cyclic_base_change F L 2 6 (by omega) η_quad V_pi6 W_pi6 V_R W_R t₆ hcyc h6_cusp h6_reg h6_unit).2 hRst
    refine hfinish S_Lr 2 (fun _ => 3) V_r W_r α_r (fun i => ⟨by omega,
      hL.cuspidal_satake_basics.2.1 L 3 (V_pir i) (W_pir i) (V_r i) (W_r i) t_r
        (hr_props i).1 (hr_props i).2.2,
      (hr_props i).2.2.1, hαr_sat i⟩) ?_
    intro w hw_Lr hw_tr
    have hv_tr : contractPlace F L w ∉ S_tr := hS_tr_above w hw_tr
    obtain ⟨_, ⟨β, hβ_sat⟩, hmatch⟩ := hS_tr (contractPlace F L w) hv_tr
    obtain ⟨α, hα_sat, hspec⟩ := hmatch β hβ_sat
    obtain ⟨f_deg, hf_norm, hsum⟩ := hR_match (contractPlace F L w) w hw_Lr (fun _ => Iff.rfl) α hα_sat
    exact ⟨β, α, f_deg, hβ_sat, hα_sat, hspec, hf_norm, hsum⟩
  · have hno : ∀ k : ℕ, 1 ≤ k → k < 2 →
        ¬ IsAutomorphicIso F 6 (twistSubmodule (η_quad.npow k) V_R)
            (twistSubmodule (η_quad.npow k) W_R) V_R W_R := by
      intro k hk1 hk2 h; exact hRst ⟨k, hk1, hk2, h⟩
    obtain ⟨V_piL, W_piL, V_RL, W_RL, hL_cusp, _, hL_unit, ⟨S_bcF, hbcF⟩⟩ :=
      (hBC.cyclic_base_change F L 2 6 (by omega) η_quad V_pi6 W_pi6 V_R W_R t₆ hcyc h6_cusp h6_reg h6_unit).1 hno
    have hRL_cusp : IsCuspidalAutomorphicRep L 6 V_RL W_RL :=
      hL.cuspidal_satake_basics.2.1 L 6 V_piL W_piL V_RL W_RL t₆ hL_cusp hL_unit
    obtain ⟨S_bc_above, hS_bc_above⟩ := exists_finset_above F L S_bcF
    let S_LR : Finset (HeightOneSpectrum (𝓞 L)) := S_bc_above ∪ S_tr_above
    have hch : ∀ w : HeightOneSpectrum (𝓞 L), w ∉ S_LR →
        ∃ (β : Fin 4 → ℂ) (α : Fin 6 → ℂ) (f_deg : ℕ),
          SatakeAt F 4 V_P W_P (contractPlace F L w) β ∧
          SatakeAt F 6 V_R W_R (contractPlace F L w) α ∧
          stdSpectrum α = twistSpectrum (heckeLocalVal F η (contractPlace F L w)) (ext2Spectrum β) ∧
          (placeNorm F (contractPlace F L w)) ^ f_deg = placeNorm L w ∧
          SatakeAt L 6 V_RL W_RL w (fun i => (α i) ^ f_deg) := by
      intro w hw
      have hw_bc : w ∉ S_bc_above := fun h => hw (Finset.mem_union_left _ h)
      have hw_tr : w ∉ S_tr_above := fun h => hw (Finset.mem_union_right _ h)
      obtain ⟨_, ⟨β, hβ_sat⟩, hmatch⟩ := hS_tr (contractPlace F L w) (hS_tr_above w hw_tr)
      obtain ⟨α, hα_sat, hspec⟩ := hmatch β hβ_sat
      obtain ⟨f_deg, hf_norm, hf_sat⟩ :=
        (hbcF (contractPlace F L w) (hS_bc_above w hw_bc) w (fun _ => Iff.rfl)).2 α hα_sat
      exact ⟨β, α, f_deg, hβ_sat, hα_sat, hspec, hf_norm, hf_sat⟩
    let α_L : SatakeFamily L 6 := fun w =>
      if hw : w ∉ S_LR then
        let α := Classical.choose (Classical.choose_spec (hch w hw))
        let f := Classical.choose (Classical.choose_spec (Classical.choose_spec (hch w hw)))
        fun i => (α i) ^ f
      else fun _ => 0
    refine hfinish S_LR 1 (fun _ => 6) (fun _ => V_RL) (fun _ => W_RL) (fun _ => α_L)
      (fun _ => ⟨by omega, hRL_cusp, hL_unit.1, fun w hw => by
        dsimp only [α_L]; rw [dite_eq_left hw]
        exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hch w hw)))).2.2.2.2⟩) ?_
    intro w hw_LR _
    let β := Classical.choose (hch w hw_LR)
    let α := Classical.choose (Classical.choose_spec (hch w hw_LR))
    let f := Classical.choose (Classical.choose_spec (Classical.choose_spec (hch w hw_LR)))
    have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hch w hw_LR)))
    refine ⟨β, α, f, hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, ?_⟩
    rw [Fin.sum_univ_one]; dsimp only [α_L]; rw [dite_eq_left hw_LR]
    exact (stdSpectrum_pow α f).symm

/-! ### 4. Sections 5.2–5.3: Twisted `∧² GL_4` Over a CM Field Is Irreducible -/

/-- The paper, Section 5.2 (proved in Lean from Kim's archimedean pairwise-sum transfer):
from Kim's match `u_η + u_i + u_j = u_R(τ r)` and `w_η + w_i + w_j = w_R(τ r)` with `R` tempered
regular algebraic (`u_R + w_R = 0`, `u_R` injective, `u_R + t ∈ 5/2 + ℤ`) and `η` unitary
(`(u_η + w_η).re = 0`), deduce:
1. every `ξ_i` is unitary (`(u i + w i).re = 0`);
2. all pairwise differences are pure angular integers (`u i - u j = k`, `w i - w j = -k`);
3. the six pairwise sums `a_i + a_j` (`a_i = (u_i).re`) are pairwise distinct! -/
theorem sec5_2_archimedean_algebra
    {t : ℝ} {u_R w_R : Fin 6 → ℂ} {u_η w_η : ℂ} {u w : Fin 4 → ℂ} {τ : Equiv.Perm (Fin 6)}
    (htemp : ∀ r : Fin 6, u_R r + w_R r = 0)
    (hinj : Function.Injective u_R)
    (halg : ∀ r : Fin 6, ∃ m : ℤ, u_R r + (t : ℂ) = 5 / 2 + (m : ℂ))
    (hη_unit : (u_η + w_η).re = 0)
    (hmatch : ∀ r : Fin 6,
      u_η + u (wedgePair r).1 + u (wedgePair r).2 = u_R (τ r) ∧
      w_η + w (wedgePair r).1 + w (wedgePair r).2 = w_R (τ r)) :
    (∀ i : Fin 4, (u i + w i).re = 0) ∧
    (∀ i j : Fin 4, ∃ k : ℤ, u i - u j = (k : ℂ) ∧ w i - w j = -(k : ℂ)) ∧
    (∀ i₁ j₁ i₂ j₂ : Fin 4, i₁ < j₁ → i₂ < j₂ →
      (u i₁).re + (u j₁).re = (u i₂).re + (u j₂).re → i₁ = i₂ ∧ j₁ = j₂) := by
  -- Helper: any ordered pair `i < j` in `Fin 4` is `wedgePair r` for a unique `r : Fin 6`.
  have hex_pair : ∀ i j : Fin 4, i < j → ∃ r : Fin 6, (wedgePair r).1 = i ∧ (wedgePair r).2 = j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    · exact ⟨0, rfl, rfl⟩
    · exact ⟨1, rfl, rfl⟩
    · exact ⟨2, rfl, rfl⟩
    · exact ⟨3, rfl, rfl⟩
    · exact ⟨4, rfl, rfl⟩
    · exact ⟨5, rfl, rfl⟩
  -- Helper: unordered pair match for any distinct `i ≠ j`.
  have hpair_match : ∀ i j : Fin 4, i ≠ j →
      ∃ r : Fin 6, u_η + u i + u j = u_R r ∧ w_η + w i + w j = w_R r := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · obtain ⟨r, hr1, hr2⟩ := hex_pair i j hlt
      refine ⟨τ r, ?_, ?_⟩
      · have h := (hmatch r).1; rwa [hr1, hr2] at h
      · have h := (hmatch r).2; rwa [hr1, hr2] at h
    · obtain ⟨r, hr1, hr2⟩ := hex_pair j i hgt
      refine ⟨τ r, ?_, ?_⟩
      · have h := (hmatch r).1; rw [hr1, hr2] at h; linear_combination h
      · have h := (hmatch r).2; rw [hr1, hr2] at h; linear_combination h
  -- 1. Unitarity of every `ξ_i`: `(u i + w i).re = 0`.
  have hsum_re0 : ∀ i j : Fin 4, i ≠ j → (u i + w i).re + (u j + w j).re = 0 := by
    intro i j hij
    obtain ⟨r, hu, hw⟩ := hpair_match i j hij
    have h0 : (u_η + u i + u j + (w_η + w i + w j)).re = 0 := by
      rw [hu, hw, htemp r, Complex.zero_re]
    have h1 : (u_η + u i + u j + (w_η + w i + w j)).re =
        (u_η + w_η).re + (u i + w i).re + (u j + w j).re := by
      simp [Complex.add_re]; ring
    linarith
  have hunit_i : ∀ i : Fin 4, (u i + w i).re = 0 := by
    have h01 := hsum_re0 0 1 (by decide)
    have h02 := hsum_re0 0 2 (by decide)
    have h12 := hsum_re0 1 2 (by decide)
    have h03 := hsum_re0 0 3 (by decide)
    intro i; fin_cases i
    · change (u 0 + w 0).re = 0; linarith
    · change (u 1 + w 1).re = 0; linarith
    · change (u 2 + w 2).re = 0; linarith
    · change (u 3 + w 3).re = 0; linarith
  -- 2. Integer angular differences `u i - u j = k` and `w i - w j = -k`.
  have hang : ∀ i j : Fin 4, ∃ k : ℤ, u i - u j = (k : ℂ) ∧ w i - w j = -(k : ℂ) := by
    intro i j
    by_cases hij : i = j
    · subst hij; exact ⟨0, by simp, by simp⟩
    · obtain ⟨k₀, hki, hkj⟩ := exists_third_fin4 i j hij
      obtain ⟨r₁, hu₁, hw₁⟩ := hpair_match i k₀ hki.symm
      obtain ⟨r₂, hu₂, hw₂⟩ := hpair_match j k₀ hkj.symm
      obtain ⟨m₁, hm₁⟩ := halg r₁
      obtain ⟨m₂, hm₂⟩ := halg r₂
      refine ⟨m₁ - m₂, ?_, ?_⟩
      · have h1 : u i - u j = u_R r₁ - u_R r₂ := by linear_combination hu₁ - hu₂
        have h2 : u_R r₁ - u_R r₂ = ((m₁ - m₂ : ℤ) : ℂ) := by
          push_cast; linear_combination hm₁ - hm₂
        exact h1.trans h2
      · have h1 : w i - w j = w_R r₁ - w_R r₂ := by linear_combination hw₁ - hw₂
        have h2 : w_R r₁ - w_R r₂ = -(u_R r₁ - u_R r₂) := by
          linear_combination htemp r₁ - htemp r₂
        have h3 : u_R r₁ - u_R r₂ = ((m₁ - m₂ : ℤ) : ℂ) := by
          push_cast; linear_combination hm₁ - hm₂
        rw [h1, h2, h3]
  -- 3. Distinctness of the 6 pairwise sums of `(u i).re`.
  have hdist : ∀ i₁ j₁ i₂ j₂ : Fin 4, i₁ < j₁ → i₂ < j₂ →
      (u i₁).re + (u j₁).re = (u i₂).re + (u j₂).re → i₁ = i₂ ∧ j₁ = j₂ := by
    intro i₁ j₁ i₂ j₂ h1 h2 hsum
    obtain ⟨r₁, hr₁1, hr₁2⟩ := hex_pair i₁ j₁ h1
    obtain ⟨r₂, hr₂1, hr₂2⟩ := hex_pair i₂ j₂ h2
    have hu1 : u_R (τ r₁) = u_η + u i₁ + u j₁ := by
      have := (hmatch r₁).1; rw [hr₁1, hr₁2] at this; exact this.symm
    have hu2 : u_R (τ r₂) = u_η + u i₂ + u j₂ := by
      have := (hmatch r₂).1; rw [hr₂1, hr₂2] at this; exact this.symm
    obtain ⟨m₁, hm₁⟩ := halg (τ r₁)
    obtain ⟨m₂, hm₂⟩ := halg (τ r₂)
    have him1 : (u_R (τ r₁)).im = 0 := by
      have hEq : u_R (τ r₁) = 5 / 2 + (m₁ : ℂ) - (t : ℂ) := by linear_combination hm₁
      rw [hEq]; simp
    have him2 : (u_R (τ r₂)).im = 0 := by
      have hEq : u_R (τ r₂) = 5 / 2 + (m₂ : ℂ) - (t : ℂ) := by linear_combination hm₂
      rw [hEq]; simp
    have hre_eq : (u_R (τ r₁)).re = (u_R (τ r₂)).re := by
      rw [hu1, hu2]; simp only [Complex.add_re]; linarith
    have hu_eq : u_R (τ r₁) = u_R (τ r₂) := Complex.ext hre_eq (him1.trans him2.symm)
    have hr_eq : r₁ = r₂ := τ.injective (hinj hu_eq)
    subst hr_eq
    exact ⟨hr₁1.symm.trans hr₂1, hr₁2.symm.trans hr₂2⟩
  exact ⟨hunit_i, hang, hdist⟩

theorem theoremB_twisted_wedge2_CM
    (hL : AutomorphicLInputs) (hBC : BaseChangeInputs)
    (hG : GaloisAttachmentInputs) (hB : TheoremBTransferInputs) (hA : AlgebraicGroupInputs)
    {F : Type} [Field F] [NumberField F] (hCM : Automorphic.IsCMField F)
    {V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)} {t : ℝ}
    {η : HeckeChar F} {V_P W_P : Submodule ℂ (AdelicGL F 4 → ℂ)}
    (h6_cusp : IsCuspidalAutomorphicRep F 6 V_pi W_pi)
    (h6_reg : IsRegularAlgebraic F 6 V_pi W_pi)
    (h6_unit : IsUnitaryNormalization F 6 V_pi W_pi V_R W_R t)
    (hη_unit : IsUnitaryHeckeChar η)
    (hP_cusp : IsCuspidalAutomorphicRep F 4 V_P W_P)
    (hP_unit : IsUnitaryAutomorphicRep F 4 V_P W_P)
    (htr : IsTwistedExtSquareTransfer F V_R W_R η V_P W_P)
    {p : ℕ} [Fact p.Prime] {ι : AlgebraicClosure ℚ_[p] ≃+* ℂ} {ρ : AlgClGaloisRep F p 6}
    (hatt : IsAttachedMember F 6 V_R W_R t p ι ρ) :
    IsIrreducible ρ := by
  classical
  obtain ⟨harch_kim, hgal⟩ :=
    hB.kim_ext2_arch_and_galois F hCM V_pi W_pi V_R W_R t η V_P W_P
      h6_cusp h6_reg h6_unit hη_unit hP_cusp hP_unit htr
  -- 1. §5.2: `P` has no ordinary multiplier (proved from `sec5_2_archimedean_algebra` +
  -- `pair_sums_distinct_no_reflection` + `ordinary_multiplier_arch_reflection`!).
  have hP_no_mult : ¬ ∃ d : HeckeChar F, IsOrdinaryMultiplier F 4 V_P W_P d := by
    rintro ⟨d, hd⟩
    obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
    have hv₀_c : v₀.IsComplex := hCM.1.isComplex v₀
    obtain ⟨u_R, w_R, u_η, w_η, u, w, τ, hexp, htemp, hinj, halg, hηu, hmatch⟩ := harch_kim v₀ hv₀_c
    have hdist := (sec5_2_archimedean_algebra htemp hinj halg hηu hmatch).2.2
    have hrefl := hL.ordinary_multiplier_arch_reflection F 4 V_P W_P d v₀ hv₀_c u w
      hP_cusp hP_unit hd hexp
    exact (pair_sums_distinct_no_reflection (fun i => (u i).re) hdist).2 hrefl
  -- 2. §5.2: Twist `P` by Chevalley unitary `θ` so `(P ⊗ θ) |det|^{3/2}` is regular algebraic!
  have harch_ch : ∀ (v : InfinitePlace F) (hv : v.IsComplex),
      ∃ u w : Fin 4 → ℂ, HasComplexExponents F 4 V_P W_P v hv u w ∧
        Function.Injective u ∧
        ∀ i j : Fin 4, ∃ k : ℤ, u i - u j = (k : ℂ) ∧ w i - w j = -(k : ℂ) := by
    intro v hv
    obtain ⟨u_R, w_R, u_η, w_η, u, w, τ, hexp, htemp, hinj, halg, hηu, hmatch⟩ := harch_kim v hv
    obtain ⟨_, hang, hdist⟩ := sec5_2_archimedean_algebra htemp hinj halg hηu hmatch
    have hinj_a := (pair_sums_distinct_no_reflection (fun i => (u i).re) hdist).1
    refine ⟨u, w, hexp, fun i j hij => hinj_a (congrArg Complex.re hij), hang⟩
  obtain ⟨θ, S_θ, V_pi4, W_pi4, hθ_unit, hθ_unr, h4_cusp, h4_reg, h4_unit⟩ :=
    hG.chevalley_cm_twist_integral F hCM 4 V_P W_P (Or.inr rfl) hP_cusp hP_unit harch_ch
  have h32 : (((4 : ℕ) : ℝ) - 1) / 2 = (3 / 2 : ℝ) := by norm_num
  rw [h32] at h4_unit
  let V_Pt := twistSubmodule θ V_P
  let W_Pt := twistSubmodule θ W_P
  -- `P ⊗ θ` also has no ordinary multiplier!
  have hPt_no_mult : ¬ ∃ d : HeckeChar F, IsOrdinaryMultiplier F 4 V_Pt W_Pt d := by
    rintro ⟨d, hd⟩
    unfold IsOrdinaryMultiplier at hd
    rw [contragredientSubmodule_twist, contragredientSubmodule_twist,
        twistSubmodule_mul, twistSubmodule_mul] at hd
    have htw := (hL.twist_dual_compat.2.2.2 F 4 _ _ _ _).2.2.2 θ.inv
      ((hL.twist_dual_compat.2.2.2 F 4 _ _ ⊥ ⊥).2.2.1 (d.mul θ.inv)
        (hL.twist_dual_compat.2.2.1 F 4 V_P W_P hP_cusp hP_unit).1.1)
      ((hL.twist_dual_compat.2.2.2 F 4 V_P W_P ⊥ ⊥).2.2.1 θ hP_cusp.1) hd
    rw [twistSubmodule_mul, twistSubmodule_mul, twistSubmodule_mul, twistSubmodule_mul,
        twistSubmodule_of_trivial (heckeChar_inv_mul_self θ),
        twistSubmodule_of_trivial (heckeChar_inv_mul_self θ)] at htw
    exact hP_no_mult ⟨θ.inv.mul (d.mul θ.inv), htw⟩
  -- Attach de Rham `U` to `(P ⊗ θ) |det|^{3/2}` and deduce `IsIrreducible U` by Corollary 3.3!
  obtain ⟨U, hU_att, hU_dR⟩ :=
    hG.exists_attached_CM F (Or.inr hCM) 4 V_pi4 W_pi4 V_Pt W_Pt (3 / 2) h4_cusp h4_reg h4_unit p ι
  have hU_irr : IsIrreducible U :=
    corollary3_3_rank4_irreducible hL hG h4_cusp h4_reg h4_unit hPt_no_mult hU_att hU_dR
  -- Match `ρ ≃ β ⊗ ∧² U` by Kim's transfer!
  obtain ⟨β, hρ_iso⟩ :=
    hgal θ V_pi4 W_pi4 p ι ρ U hθ_unit h4_cusp h4_reg h4_unit hatt hU_att hU_dR
  -- Note `R = (η · θ⁻²) ⊗ ∧²(P ⊗ θ)`!
  let η' : HeckeChar F := η.mul (θ.inv.mul θ.inv)
  have hη'_unit : IsUnitaryHeckeChar η' :=
    heckeChar_mul_unitary hη_unit
      (heckeChar_mul_unitary (heckeChar_inv_unitary hθ_unit) (heckeChar_inv_unitary hθ_unit))
  have hPt_cusp : IsCuspidalAutomorphicRep F 4 V_Pt W_Pt :=
    hL.cuspidal_satake_basics.2.1 F 4 V_pi4 W_pi4 V_Pt W_Pt (3 / 2) h4_cusp h4_unit
  have htr_Pt : IsTwistedExtSquareTransfer F V_R W_R η' V_Pt W_Pt := by
    rcases htr with ⟨S₀, hS₀⟩
    have hP_tw_prop := (hL.twist_dual_compat.2.2.1 F 4 V_P W_P hP_cusp hP_unit).2.2.2 θ hθ_unit
    have hPt_tw_inv := (hL.twist_dual_compat.2.2.1 F 4 V_Pt W_Pt hPt_cusp h4_unit.1).2.2.2 θ.inv
      (heckeChar_inv_unitary hθ_unit)
    refine ⟨S₀ ∪ S_θ, fun v hv => ?_⟩
    have hv0 : v ∉ S₀ := fun h => hv (Finset.mem_union_left S_θ h)
    have hvθ : v ∉ S_θ := fun h => hv (Finset.mem_union_right S₀ h)
    obtain ⟨hηv, ⟨β₀, hβ₀_sat⟩, hmatch⟩ := hS₀ v hv0
    have hθv : IsHeckeCharUnramifiedAt θ v := hθ_unr v hvθ
    have hθinv : IsHeckeCharUnramifiedAt θ.inv v := heckeChar_inv_unramified hθv
    refine ⟨heckeChar_mul_unramified hηv (heckeChar_mul_unramified hθinv hθinv),
      ⟨fun i => heckeLocalVal F θ v * β₀ i, hP_tw_prop.2.2 v β₀ hθv hβ₀_sat⟩, fun β_t hβt_sat => ?_⟩
    have hback_sat : SatakeAt F 4 V_P W_P v (fun i => heckeLocalVal F θ.inv v * β_t i) := by
      have h1 := hPt_tw_inv.2.2 v β_t hθinv hβt_sat
      rwa [twistSubmodule_mul, twistSubmodule_mul,
           twistSubmodule_of_trivial (heckeChar_inv_mul_self θ),
           twistSubmodule_of_trivial (heckeChar_inv_mul_self θ)] at h1
    obtain ⟨α, hα_sat, hspec⟩ := hmatch _ hback_sat
    refine ⟨α, hα_sat, ?_⟩
    rw [hspec]
    have hη'v : heckeLocalVal F η' v =
        heckeLocalVal F η v * (heckeLocalVal F θ.inv v * heckeLocalVal F θ.inv v) := by
      rw [heckeLocalVal_mul hηv (heckeChar_mul_unramified hθinv hθinv),
          heckeLocalVal_mul hθinv hθinv]
    rw [hη'v]
    unfold twistSpectrum ext2Spectrum
    rw [Multiset.map_map, Multiset.map_map]
    congr 1; ext p; simp only [Function.comp_apply]; ring
  -- 3. §5.3: Apply pure Clifford / Humphreys dim-4 classification `hA.dim4_clifford_and_weyl` to `U`,
  -- and prove every §5.3 step in Lean!
  have h2ne : (2 : AlgebraicClosure ℚ_[p]) ≠ 0 := by
    intro h0; have h1 := congrArg ι h0; simp at h1
  have hcl := hA.dim4_clifford_and_weyl F p ι U hU_irr
    ⟨V_pi, W_pi, V_R, W_R, t, ρ, β, h6_cusp, h6_reg, h6_unit, hatt, hρ_iso⟩
  rcases hcl with (hwedge_irr | ⟨d_gal, hd_iso⟩) |
      ⟨η_gal, W₁, W₂, hcompl, hη_open, hη_fin, hquad, hnt, hplus, hminus⟩ |
      ⟨G, H, U', φ, χ, hUU', hφ_surj, hφ_ker, hH_open, hH_fin, hG_trans, hmono, hU'_diag, hdist6⟩
  · -- Case 1a (`SL_4`): `∧² U` irreducible -> `ρ ≃ β ⊗ ∧² U` irreducible!
    exact isIrreducibleOn_of_iso hρ_iso
      ((isIrreducibleOn_twistRep_iff β (wedge2GL4.comp U.toGL) ⊤).mpr hwedge_irr)
  · -- Case 1b (bilinear form `d_gal ⊗ U^∨ ≃ U`): bridge to `IsOrdinaryMultiplier`, contradicting `hPt_no_mult`!
    have hmult := hG.galois_cft_and_dual_bridge.1 F 4 V_pi4 W_pi4 V_Pt W_Pt (3 / 2) p ι U d_gal
      h4_cusp h4_reg h4_unit hU_att hU_dR hd_iso
    exact absurd hmult hPt_no_mult
  · -- Case 2 (`2 + 2` blocks): `RepAlgebra.two_blocks_exchange_self_twist` + CFT + GSMO -> contradiction!
    obtain ⟨P_mat, hP_int⟩ :=
      two_blocks_exchange_self_twist U.toGL η_gal W₁ W₂ hcompl hplus hminus hquad
    obtain ⟨L, _, _, _, η_quad, hcyc, hst⟩ :=
      quad_selftwist_automorphic_of_galois hL hG hPt_cusp h4_unit.1 hU_att hquad hnt hη_open hη_fin P_mat hP_int
    exact False.elim (no_quad_selftwist_of_twisted_ext2 hL hBC hB h6_cusp h6_reg h6_unit
      hη'_unit h4_cusp h4_reg h4_unit htr_Pt hcyc hst)
  · -- Case 3 (`4` lines): `perm4_transitive_dichotomy` -> either `2+2` pairing (via `quad_selftwist_of_four_lines_pairing`)
    -- or `A_4 ≤ G` (via `wedge2_monomial_of_four_lines` + `wedge2_of_four_lines_irreducible`)!
    rcases perm4_transitive_dichotomy G hG_trans with
        ⟨P₁, P₂, hP₁, hP₂, hdisj, hstab⟩ | ⟨_, hpair_trans⟩
    · obtain ⟨η_gal, P', hquad, hnt, hker_le, hP'_int⟩ :=
        quad_selftwist_of_four_lines_pairing h2ne U' G φ hφ_surj hG_trans hmono P₁ P₂ hP₁ hP₂ hdisj hstab
      have hH_le : H ≤ η_gal.ker := hφ_ker ▸ hker_le
      have hη_open : IsOpen (η_gal.ker : Set (AbsGal F)) := by
        rw [isOpen_iff_mem_nhds]
        intro g hg
        have hopen_coset : IsOpen ((fun x : AbsGal F => g⁻¹ * x) ⁻¹' (H : Set (AbsGal F))) :=
          hH_open.preimage (continuous_const.mul continuous_id)
        refine Filter.mem_of_superset (hopen_coset.mem_nhds (by simp [H.one_mem])) ?_
        intro x hx
        have hgx : g⁻¹ * x ∈ η_gal.ker := hH_le hx
        have hmul : g * (g⁻¹ * x) ∈ η_gal.ker := η_gal.ker.mul_mem hg hgx
        simpa using hmul
      have hη_fin : η_gal.ker.FiniteIndex :=
        Subgroup.finiteIndex_of_le hH_le
      -- Conjugate `P'` back from `U'` to `U.toGL` via `hUU'`!
      rcases hUU' with ⟨Q, hQ⟩
      let P_mat : GL (Fin 4) (AlgebraicClosure ℚ_[p]) := Q⁻¹ * P' * Q
      have hP_int : ∀ g : AbsGal F,
          P_mat.val * (U.toGL g).val =
            ((η_gal g : AlgebraicClosure ℚ_[p]) • (U.toGL g).val) * P_mat.val := by
        intro g
        have hUg : Q.val * (U.toGL g).val = (U' g).val * Q.val := by
          have h1 : Q * U.toGL g = U' g * Q := mul_inv_eq_iff_eq_mul.mp (hQ g)
          exact congrArg Units.val h1
        have hUg' : (U.toGL g).val * Q⁻¹.val = Q⁻¹.val * (U' g).val := by
          have h1 : U.toGL g * Q⁻¹ = Q⁻¹ * U' g := by
            rw [← hQ g]; group
          exact congrArg Units.val h1
        calc P_mat.val * (U.toGL g).val
            = Q⁻¹.val * (P'.val * (Q.val * (U.toGL g).val)) := by
                simp only [P_mat, Units.val_mul, Matrix.mul_assoc]
          _ = Q⁻¹.val * (P'.val * (U' g).val * Q.val) := by rw [hUg, Matrix.mul_assoc]
          _ = Q⁻¹.val * (((η_gal g : AlgebraicClosure ℚ_[p]) • (U' g).val) * P'.val * Q.val) := by
                rw [hP'_int g]
          _ = (η_gal g : AlgebraicClosure ℚ_[p]) • ((Q⁻¹.val * (U' g).val) * P'.val * Q.val) := by
                simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
          _ = (η_gal g : AlgebraicClosure ℚ_[p]) • (((U.toGL g).val * Q⁻¹.val) * P'.val * Q.val) := by
                rw [← hUg']
          _ = ((η_gal g : AlgebraicClosure ℚ_[p]) • (U.toGL g).val) * P_mat.val := by
                simp only [P_mat, Units.val_mul, Matrix.smul_mul, Matrix.mul_assoc]
      obtain ⟨L, _, _, _, η_quad, hcyc, hst⟩ :=
        quad_selftwist_automorphic_of_galois hL hG hPt_cusp h4_unit.1 hU_att hquad hnt hη_open hη_fin P_mat hP_int
      exact False.elim (no_quad_selftwist_of_twisted_ext2 hL hBC hB h6_cusp h6_reg h6_unit
        hη'_unit h4_cusp h4_reg h4_unit htr_Pt hcyc hst)
    · have htrans6 : ∀ r c : Fin 6, ∃ (g : AbsGal F) (lam : AlgebraicClosure ℚ_[p]), lam ≠ 0 ∧
          Matrix.mulVec (wedge2GL4 (U' g)).val
            (Pi.single (M := fun _ : Fin 6 => AlgebraicClosure ℚ_[p]) r 1) =
            lam • Pi.single (M := fun _ : Fin 6 => AlgebraicClosure ℚ_[p]) c 1 := by
        intro r c
        have hSr : ({(wedgePair r).1, (wedgePair r).2} : Finset (Fin 4)).card = 2 := by
          fin_cases r <;> decide
        have hSc : ({(wedgePair c).1, (wedgePair c).2} : Finset (Fin 4)).card = 2 := by
          fin_cases c <;> decide
        obtain ⟨σ, hσG, hσmap⟩ := hpair_trans _ _ hSr hSc
        obtain ⟨g, hg⟩ := hφ_surj ⟨σ, hσG⟩
        exact ⟨g, wedge2_monomial_of_four_lines U' G φ hmono g r c (by rw [hg]; exact hσmap)⟩
      have hU'_irr : IsIrreducibleOn (wedge2GL4.comp U') ⊤ :=
        wedge2_of_four_lines_irreducible U' H χ hU'_diag hdist6 htrans6
      have hU_wedge_irr : IsIrreducibleOn (wedge2GL4.comp U.toGL) ⊤ :=
        isIrreducibleOn_of_iso (isRepIso_wedge2GL4 hUU') hU'_irr
      exact isIrreducibleOn_of_iso hρ_iso
        ((isIrreducibleOn_twistRep_iff β (wedge2GL4.comp U.toGL) ⊤).mpr hU_wedge_irr)

/-! ### 5. Section 5.1: `Sym² ⊗ d⁻¹` Pole with `δ = 1` Over a CM Field -/

theorem theoremB_sym2_pole_delta_one_CM
    (hL : AutomorphicLInputs) (hBC : BaseChangeInputs)
    (hG : GaloisAttachmentInputs) (hB : TheoremBTransferInputs) (hA : AlgebraicGroupInputs)
    {F : Type} [Field F] [NumberField F] (hCM : Automorphic.IsCMField F)
    {V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)} {t : ℝ} {ω_R d : HeckeChar F}
    {S : Finset (HeightOneSpectrum (𝓞 F))} {α : SatakeFamily F 6}
    (h6_cusp : IsCuspidalAutomorphicRep F 6 V_pi W_pi)
    (h6_reg : IsRegularAlgebraic F 6 V_pi W_pi)
    (h6_unit : IsUnitaryNormalization F 6 V_pi W_pi V_R W_R t)
    (hcc : HasCentralCharacter F 6 V_R W_R ω_R)
    (hd_unit : IsUnitaryHeckeChar d)
    (hd_unram : ∀ v, v ∉ S → IsHeckeCharUnramifiedAt d v)
    (hα : IsSatakeFamilyOf F 6 V_R W_R S α)
    (hpole : HasEulerPoleAt S (sym2LocalFactors F S α d.inv) 1)
    (hδ1 : (ω_R.mul (d.mul (d.mul d)).inv).IsTrivial)
    {p : ℕ} [Fact p.Prime] {ι : AlgebraicClosure ℚ_[p] ≃+* ℂ} {ρ : AlgClGaloisRep F p 6}
    (hatt : IsAttachedMember F 6 V_R W_R t p ι ρ) :
    IsIrreducible ρ := by
  have hR_cusp : IsCuspidalAutomorphicRep F 6 V_R W_R :=
    hL.cuspidal_satake_basics.2.1 F 6 V_pi W_pi V_R W_R t h6_cusp h6_unit
  -- Descent to split `GSpin_6(𝔸_F)` via Arthur/Gee–Taïbi (`d = η₀^2`) or Hundley–Sayag (`d` non-square).
  have hGSpin : ∃ V_G W_G : Submodule ℂ (AdelicGSpin6 F → ℂ),
      IsStandardTransferGSpin6ToGL6 F V_G W_G V_R W_R := by
    by_cases hsq : ∃ η₀ : HeckeChar F, ∀ x, d x = (η₀.mul η₀) x
    · obtain ⟨η₀, hη₀⟩ := hsq
      exact hB.arthur_gee_taibi_descent F V_R W_R ω_R d η₀ S α hR_cusp h6_unit.1 hcc
        hd_unit hd_unram hα hpole hδ1 hη₀
    · exact hB.hundley_sayag_descent F V_R W_R ω_R d S α hR_cusp h6_unit.1 hcc
        hd_unit hd_unram hα hpole hδ1 hsq
  obtain ⟨V_G, W_G, hG_tr⟩ := hGSpin
  obtain ⟨η, V_P, W_P, hη_unit, hP_disc, htr⟩ :=
    hB.hiraga_saito_restriction F V_G W_G V_R W_R hR_cusp h6_unit.1 hG_tr
  have hP_cusp : IsCuspidalAutomorphicRep F 4 V_P W_P :=
    moeglin_waldspurger_forces_cuspidal hL hB hR_cusp h6_unit.1 hη_unit hP_disc htr
  exact theoremB_twisted_wedge2_CM hL hBC hG hB hA hCM h6_cusp h6_reg h6_unit
    hη_unit hP_cusp hP_disc.2.1 htr hatt

/-! ### 6. Section 5.4: Pole Persistence Under Quadratic Base Change & Full Theorem B -/

/-- Helper for §5.4: a single unramified `Sym² ⊗ d⁻¹` local Euler factor of a unitary `GL_6` cusp
is analytic and nonzero at `s = 1` (because `‖α_i α_j d_v⁻¹‖ < q_v` by Blomer–Brumley `[BB]`). -/
theorem sym2_localEulerFactor_analytic_ne_zero_at_one
    (hL : AutomorphicLInputs)
    {F : Type} [Field F] [NumberField F]
    {V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)} {d : HeckeChar F}
    {v : HeightOneSpectrum (𝓞 F)} {α : Fin 6 → ℂ}
    (hcusp : IsCuspidalAutomorphicRep F 6 V_R W_R)
    (hunit : IsUnitaryAutomorphicRep F 6 V_R W_R)
    (hα_sat : SatakeAt F 6 V_R W_R v α)
    (hd_unit : IsUnitaryHeckeChar d) (hd_unr : IsHeckeCharUnramifiedAt d v) :
    let f : ℂ → ℂ := fun s =>
      localEulerFactor (twistSpectrum (heckeLocalVal F d.inv v) (sym2Spectrum α)) (placeNorm F v) s
    AnalyticAt ℂ f 1 ∧ f 1 ≠ 0 := by
  intro f
  have hram := hL.ramanujan_fin F 6 V_R W_R hcusp hunit v α hα_sat
  have hq_gt : 1 < (placeNorm F v : ℝ) := hram.1
  have hq_pos : 0 < (placeNorm F v : ℝ) := by linarith
  have hq0 : (placeNorm F v : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hq_pos)
  have hd_norm : ‖heckeLocalVal F d.inv v‖ = 1 :=
    heckeLocalVal_norm_one (heckeChar_inv_unitary hd_unit) (heckeChar_inv_unramified hd_unr)
  have hlt1 : ∀ c ∈ twistSpectrum (heckeLocalVal F d.inv v) (sym2Spectrum α),
      ‖c * (placeNorm F v : ℂ) ^ (-(1 : ℂ))‖ < 1 := by
    intro c hc
    rw [twistSpectrum, Multiset.mem_map] at hc
    rcases hc with ⟨x, hx, rfl⟩
    rw [sym2Spectrum, Multiset.mem_map] at hx
    rcases hx with ⟨⟨i, j⟩, _, rfl⟩
    have hnorm_q : ‖(placeNorm F v : ℂ) ^ (-(1 : ℂ))‖ = (placeNorm F v : ℝ) ^ (-1 : ℝ) := by
      have hcast : ((-1 : ℝ) : ℂ) = -(1 : ℂ) := by norm_num
      rw [← hcast, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq_pos]
      simp
    rw [norm_mul, norm_mul, norm_mul, hd_norm, one_mul, hnorm_q]
    have hi := (hram.2 i).2
    have hj := (hram.2 j).2
    have hprod_lt : ‖α i‖ * ‖α j‖ < (placeNorm F v : ℝ) := by
      have hsq : (placeNorm F v : ℝ) ^ (1 / 2 : ℝ) * (placeNorm F v : ℝ) ^ (1 / 2 : ℝ) =
          (placeNorm F v : ℝ) := by
        rw [← Real.rpow_add hq_pos]; norm_num
      rw [← hsq]
      exact mul_lt_mul'' hi hj (norm_nonneg _) (norm_nonneg _)
    have hinv_pos : 0 < (placeNorm F v : ℝ) ^ (-1 : ℝ) := Real.rpow_pos_of_pos hq_pos _
    have hmul_lt := mul_lt_mul_of_pos_right hprod_lt hinv_pos
    have hq_inv : (placeNorm F v : ℝ) * (placeNorm F v : ℝ) ^ (-1 : ℝ) = 1 := by
      rw [Real.rpow_neg_one, mul_inv_cancel₀ (ne_of_gt hq_pos)]
    linarith
  -- Prove for any multiset `U` whose elements all satisfy `‖c * q^{-1}‖ < 1`!
  suffices hgen : ∀ U : Multiset ℂ, (∀ c ∈ U, ‖c * (placeNorm F v : ℂ) ^ (-(1 : ℂ))‖ < 1) →
      AnalyticAt ℂ (fun s => localEulerFactor U (placeNorm F v) s) 1 ∧
      localEulerFactor U (placeNorm F v) 1 ≠ 0 from hgen _ hlt1
  intro U hU
  induction U using Multiset.induction_on with
  | empty =>
    simp only [localEulerFactor, Multiset.map_zero, Multiset.prod_zero]
    exact ⟨analyticAt_const, one_ne_zero⟩
  | cons c s ih =>
    have hc : ‖c * (placeNorm F v : ℂ) ^ (-(1 : ℂ))‖ < 1 := hU c (Multiset.mem_cons_self c s)
    obtain ⟨hs_an, hs_ne⟩ := ih (fun x hx => hU x (Multiset.mem_cons_of_mem hx))
    have hfac_ne : (1 : ℂ) - c * (placeNorm F v : ℂ) ^ (-(1 : ℂ)) ≠ 0 := by
      intro h0
      have h1 : c * (placeNorm F v : ℂ) ^ (-(1 : ℂ)) = 1 := (sub_eq_zero.mp h0).symm
      rw [h1, norm_one] at hc
      linarith
    have hcpow_an : AnalyticAt ℂ (fun z : ℂ => (placeNorm F v : ℂ) ^ (-z)) 1 := by
      have hexp : (fun z : ℂ => (placeNorm F v : ℂ) ^ (-z)) =
          fun z : ℂ => Complex.exp (Complex.log (placeNorm F v : ℂ) * (-z)) := by
        ext z; rw [Complex.cpow_def_of_ne_zero hq0]
      rw [hexp]
      exact (analyticAt_const.mul analyticAt_id.neg).cexp
    have hinv_an : AnalyticAt ℂ (fun z : ℂ => (1 - c * (placeNorm F v : ℂ) ^ (-z))⁻¹) 1 :=
      (analyticAt_const.sub (analyticAt_const.mul hcpow_an)).inv hfac_ne
    have hrew : (fun z : ℂ => localEulerFactor (c ::ₘ s) (placeNorm F v) z) =
        fun z : ℂ => (1 - c * (placeNorm F v : ℂ) ^ (-z))⁻¹ * localEulerFactor s (placeNorm F v) z := by
      ext z; simp [localEulerFactor]
    refine ⟨?_, ?_⟩
    · rw [hrew]; exact hinv_an.mul hs_an
    · rw [congr_fun hrew 1]; exact mul_ne_zero (inv_ne_zero hfac_ne) hs_ne

private theorem tprod_sdiff_mul_subset {α : Type*} [DecidableEq α]
    {S S' : Finset α} (hSS' : S ⊆ S') (g : α → ℂ)
    (hm' : Multipliable (fun v : {v : α // v ∉ S'} => g v.1)) :
    (∏' v : {v : α // v ∉ S}, g v.1) =
      (∏ v ∈ S' \ S, g v) * (∏' v : {v : α // v ∉ S'}, g v.1) := by
  let s : Set {v : α // v ∉ S} := {v | v.1 ∈ S' \ S}
  let e₁ : {v : α // v ∈ S' \ S} ≃ s :=
    { toFun := fun ⟨v, hv⟩ => ⟨⟨v, (Finset.mem_sdiff.mp hv).2⟩, hv⟩
      invFun := fun ⟨⟨v, _⟩, hv⟩ => ⟨v, hv⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  let e₂ : {v : α // v ∉ S'} ≃ (sᶜ : Set {v : α // v ∉ S}) :=
    { toFun := fun ⟨v, hv⟩ => ⟨⟨v, fun h => hv (hSS' h)⟩, fun hmem => hv (Finset.mem_sdiff.mp hmem).1⟩
      invFun := fun ⟨⟨v, hv⟩, hnc⟩ => ⟨v, fun hv' => hnc (Finset.mem_sdiff.mpr ⟨hv', hv⟩)⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have hs : Multipliable (fun x : s => g x.1.1) :=
    (e₁.multipliable_iff (f := fun x : s => g x.1.1)).mp
      (hasProd_fintype (fun x : {v : α // v ∈ S' \ S} => g x.1)).multipliable
  have hsc : Multipliable (fun x : (sᶜ : Set {v : α // v ∉ S}) => g x.1.1) :=
    (e₂.multipliable_iff (f := fun x : (sᶜ : Set {v : α // v ∉ S}) => g x.1.1)).mp hm'
  have hsplit := (Multipliable.tprod_mul_tprod_compl (f := fun v : {v : α // v ∉ S} => g v.1) hs hsc).symm
  have ht1 : (∏' x : s, g x.1.1) = ∏ v ∈ S' \ S, g v := by
    rw [← e₁.tprod_eq (fun x : s => g x.1.1)]
    change (∏' x : {v : α // v ∈ S' \ S}, g x.1) = _
    rw [tprod_fintype]
    exact Finset.prod_coe_sort (S' \ S) g
  have ht2 : (∏' x : (sᶜ : Set {v : α // v ∉ S}), g x.1.1) = ∏' v : {v : α // v ∉ S'}, g v.1 :=
    (e₂.tprod_eq (fun x : (sᶜ : Set {v : α // v ∉ S}) => g x.1.1)).symm
  rw [hsplit, ht1, ht2]

/-- The paper, Section 5.4 (proved in Lean from `quadratic_bc_sym2_factor` + `[Sh, Thm 1.1]`):
under cuspidal quadratic base change `L / F` (`η` quadratic character of `L / F`), a `Sym² ⊗ d⁻¹`
pole at `s = 1` persists to `BC_{L/F}(R)` (since `L^S(s, R, Sym² ⊗ d⁻¹ η)` does not vanish at
`s = 1` by `[Sh, Thm 1.1]`), and the discriminant `ω_{RL} / d_L^3` becomes trivial whenever
`ω_R / d^3 ∈ {1, η}`! -/
theorem quadratic_bc_sym2_pole_persists
    (hL : AutomorphicLInputs) (hBC : BaseChangeInputs)
    {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    {η : HeckeChar F}
    {V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)} {ω_R d : HeckeChar F}
    {V_RL W_RL : Submodule ℂ (AdelicGL L 6 → ℂ)}
    {S : Finset (HeightOneSpectrum (𝓞 F))} {α : SatakeFamily F 6}
    (hcyc : IsPrimeCyclicExtension F L 2 η)
    (hR_cusp : IsCuspidalAutomorphicRep F 6 V_R W_R)
    (hR_unit : IsUnitaryAutomorphicRep F 6 V_R W_R)
    (hcc : HasCentralCharacter F 6 V_R W_R ω_R)
    (hd_unit : IsUnitaryHeckeChar d)
    (hd_unr : ∀ v, v ∉ S → IsHeckeCharUnramifiedAt d v)
    (hα_sat : IsSatakeFamilyOf F 6 V_R W_R S α)
    (hpole : HasEulerPoleAt S (sym2LocalFactors F S α d.inv) 1)
    (hbc : IsBaseChange F L 6 V_RL W_RL V_R W_R)
    (hRL_cusp : IsCuspidalAutomorphicRep L 6 V_RL W_RL)
    (hRL_unit : IsUnitaryAutomorphicRep L 6 V_RL W_RL) :
    ∃ (ω_RL d_L : HeckeChar L) (S_L : Finset (HeightOneSpectrum (𝓞 L))) (α_L : SatakeFamily L 6),
      HasCentralCharacter L 6 V_RL W_RL ω_RL ∧
      IsUnitaryHeckeChar d_L ∧ (∀ w, w ∉ S_L → IsHeckeCharUnramifiedAt d_L w) ∧
      IsSatakeFamilyOf L 6 V_RL W_RL S_L α_L ∧
      HasEulerPoleAt S_L (sym2LocalFactors L S_L α_L d_L.inv) 1 ∧
      ((ω_R.mul (d.mul (d.mul d)).inv).IsTrivial ∨
        (∀ x, (ω_R.mul (d.mul (d.mul d)).inv) x = η x) →
        (ω_RL.mul (d_L.mul (d_L.mul d_L)).inv).IsTrivial) := by
  classical
  obtain ⟨pull, S', S_L, α_L, σ_fac, hSS', hη_unr', hpull_mul, hpull_inv, hpull_triv, hpull_η,
      hcc_L, hdL_u, hdL_unr, hαL_sat, hfac⟩ :=
    hBC.quadratic_bc_sym2_factor F L η V_R W_R ω_R d V_RL W_RL S α
      hcyc hR_cusp hR_unit hcc hd_unit hd_unr hα_sat hbc hRL_cusp hRL_unit
  have hη_unit : IsUnitaryHeckeChar η := fun x => by
    have h2 : (η x) ^ 2 = 1 := by
      have := hcyc.2.2.2.2.1 x
      simpa [HeckeChar.npow, HeckeChar.mul, trivialHeckeChar, sq] using this
    have hnorm := congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) h2
    simp only [Units.val_pow_eq_pow_val, norm_pow, Units.val_one, norm_one] at hnorm
    have hnn : 0 ≤ ‖(η x : ℂ)‖ := norm_nonneg _
    nlinarith
  have hα_sat' : IsSatakeFamilyOf F 6 V_R W_R S' α := fun v hv => hα_sat v (fun h => hv (hSS' h))
  have hd_inv_unr' : ∀ v, v ∉ S' → IsHeckeCharUnramifiedAt d.inv v := fun v hv =>
    heckeChar_inv_unramified (hd_unr v (fun h => hv (hSS' h)))
  have hdη_unr' : ∀ v, v ∉ S' → IsHeckeCharUnramifiedAt (d.inv.mul η) v := fun v hv =>
    heckeChar_mul_unramified (hd_inv_unr' v hv) (hη_unr' v hv)
  -- Obtain analytic continuations of `L^S(Sym² ⊗ d⁻¹)`, `L^{S'}(Sym² ⊗ d⁻¹)`, `L^{S'}(Sym² ⊗ d⁻¹ η)`, and `L^{S_L}(BC(R), Sym² ⊗ d_L⁻¹)`.
  obtain ⟨L_S, _, hLS_c, _, _, _, _, _⟩ :=
    hL.sym2_ext2_analytic F 6 V_R W_R ω_R S α d.inv hR_cusp hR_unit hcc hα_sat
      (heckeChar_inv_unitary hd_unit) (fun v hv => heckeChar_inv_unramified (hd_unr v hv))
  obtain ⟨L_S', _, hLS'_c, _, _, _, _, _⟩ :=
    hL.sym2_ext2_analytic F 6 V_R W_R ω_R S' α d.inv hR_cusp hR_unit hcc hα_sat'
      (heckeChar_inv_unitary hd_unit) hd_inv_unr'
  obtain ⟨L_η, _, hLη_c, _, hLη_le, _, _, _⟩ :=
    hL.sym2_ext2_analytic F 6 V_R W_R ω_R S' α (d.inv.mul η) hR_cusp hR_unit hcc hα_sat'
      (heckeChar_mul_unitary (heckeChar_inv_unitary hd_unit) hη_unit) hdη_unr'
  obtain ⟨L_L, _, hLL_c, _, _, _, _, _⟩ :=
    hL.sym2_ext2_analytic L 6 V_RL W_RL (pull ω_R) S_L α_L (pull d).inv hRL_cusp hRL_unit hcc_L
      hαL_sat (heckeChar_inv_unitary hdL_u) (fun w hw => heckeChar_inv_unramified (hdL_unr w hw))
  -- Step 1: `meromorphicOrderAt L_S 1 < 0` from `hpole`.
  rcases hpole with ⟨L_p, hLp_c, hLp_lt⟩
  have hLS_lt : meromorphicOrderAt L_S 1 < (0 : ℤ) := by
    rwa [← meromorphicOrderAt_eq_of_eulerCont hLp_c hLS_c]
  -- Step 2: `L_S` and `(∏_{v ∈ S' \ S} factor_v) * L_S'` agree on a right half-plane, and the
  -- finite product is analytic & nonzero at `s = 1`, so `meromorphicOrderAt L_S' 1 = meromorphicOrderAt L_S 1 < 0`!
  let F_fin : ℂ → ℂ := fun s =>
    ∏ v ∈ S' \ S, localEulerFactor (twistSpectrum (heckeLocalVal F d.inv v) (sym2Spectrum (α v)))
      (placeNorm F v) s
  have hF_an : AnalyticAt ℂ F_fin 1 ∧ F_fin 1 ≠ 0 := by
    have hEach : ∀ v ∈ S' \ S,
        AnalyticAt ℂ (fun s => localEulerFactor (twistSpectrum (heckeLocalVal F d.inv v) (sym2Spectrum (α v)))
          (placeNorm F v) s) 1 ∧
        localEulerFactor (twistSpectrum (heckeLocalVal F d.inv v) (sym2Spectrum (α v)))
          (placeNorm F v) 1 ≠ 0 := fun v hv =>
      sym2_localEulerFactor_analytic_ne_zero_at_one hL hR_cusp hR_unit
        (hα_sat v (Finset.mem_sdiff.mp hv).2) hd_unit (hd_unr v (Finset.mem_sdiff.mp hv).2)
    refine ⟨?_, Finset.prod_ne_zero_iff.mpr fun v hv => (hEach v hv).2⟩
    exact Finset.analyticAt_fun_prod (S' \ S) fun v hv => (hEach v hv).1
  have hF_mero : MeromorphicOn F_fin Set.univ := by
    -- Actually we only need `MeromorphicOn` on a neighborhood or `Set.univ`: each factor is meromorphic on `ℂ`!
    -- Wait: `(1 - c * q^{-s})⁻¹` is meromorphic on `Set.univ` (`AnalyticOnNhd.meromorphicOn`, `.inv`)!
    intro s _
    have hfac_m : ∀ v ∈ S' \ S,
        MeromorphicAt (fun z => localEulerFactor (twistSpectrum (heckeLocalVal F d.inv v) (sym2Spectrum (α v)))
          (placeNorm F v) z) s := fun v hv => by
      have hq_pos : 0 < (placeNorm F v : ℝ) := by
        have := (hL.ramanujan_fin F 6 V_R W_R hR_cusp hR_unit v (α v)
          (hα_sat v (Finset.mem_sdiff.mp hv).2)).1; linarith
      have hq0 : (placeNorm F v : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hq_pos)
      suffices ∀ U : Multiset ℂ, MeromorphicAt (fun z => localEulerFactor U (placeNorm F v) z) s from this _
      intro U
      induction U using Multiset.induction_on with
      | empty =>
        simp only [localEulerFactor, Multiset.map_zero, Multiset.prod_zero]
        exact MeromorphicAt.const 1 s
      | cons c u ih =>
        have hrew : (fun z : ℂ => localEulerFactor (c ::ₘ u) (placeNorm F v) z) =
            fun z : ℂ => (1 - c * (placeNorm F v : ℂ) ^ (-z))⁻¹ * localEulerFactor u (placeNorm F v) z := by
          ext z; simp [localEulerFactor]
        rw [hrew]
        have hcp : AnalyticAt ℂ (fun z : ℂ => (placeNorm F v : ℂ) ^ (-z)) s := by
          have hexp : (fun z : ℂ => (placeNorm F v : ℂ) ^ (-z)) =
              fun z : ℂ => Complex.exp (Complex.log (placeNorm F v : ℂ) * (-z)) := by
            ext z; rw [Complex.cpow_def_of_ne_zero hq0]
          rw [hexp]; exact (analyticAt_const.mul analyticAt_id.neg).cexp
        exact ((analyticAt_const.sub (analyticAt_const.mul hcp)).meromorphicAt.inv).mul ih
    suffices ∀ T : Finset (HeightOneSpectrum (𝓞 F)), (∀ v ∈ T, v ∈ S' \ S) →
        MeromorphicAt (fun z => ∏ v ∈ T,
          localEulerFactor (twistSpectrum (heckeLocalVal F d.inv v) (sym2Spectrum (α v)))
            (placeNorm F v) z) s from this (S' \ S) (fun _ hv => hv)
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp only [Finset.prod_empty]; exact MeromorphicAt.const 1 s
    | insert v T' hvT ih =>
      intro hsub
      have hrew : (fun z : ℂ => ∏ u ∈ insert v T',
          localEulerFactor (twistSpectrum (heckeLocalVal F d.inv u) (sym2Spectrum (α u)))
            (placeNorm F u) z) =
          fun z : ℂ =>
            localEulerFactor (twistSpectrum (heckeLocalVal F d.inv v) (sym2Spectrum (α v)))
              (placeNorm F v) z *
            ∏ u ∈ T',
              localEulerFactor (twistSpectrum (heckeLocalVal F d.inv u) (sym2Spectrum (α u)))
                (placeNorm F u) z := by
        ext z; exact Finset.prod_insert hvT
      rw [hrew]
      exact (hfac_m v (hsub v (Finset.mem_insert_self v T'))).mul
        (ih fun u hu => hsub u (Finset.mem_insert_of_mem hu))
  rcases hLS_c with ⟨hLS_m, σ_S, hLS_e⟩
  rcases hLS'_c with ⟨hLS'_m, σ_S', hLS'_e⟩
  rcases hLη_c with ⟨hLη_m, σ_η, hLη_e⟩
  rcases hLL_c with ⟨hLL_m, σ_L, hLL_e⟩
  have hLS_eq_F : meromorphicOrderAt L_S 1 = meromorphicOrderAt (fun s => F_fin s * L_S' s) 1 := by
    refine meromorphicOrderAt_eq_of_eq_on_halfPlane (σ₀ := max σ_S σ_S')
      hLS_m (hF_mero.mul hLS'_m) isPreconnected_univ (Set.mem_univ (1 : ℂ)) (Set.subset_univ _) ?_
    intro s hs
    have hs1 : σ_S < s.re := lt_of_le_of_lt (le_max_left _ _) hs
    have hs2 : σ_S' < s.re := lt_of_le_of_lt (le_max_right _ _) hs
    have ⟨hm1, he1⟩ := hLS_e s hs1
    have ⟨hm2, he2⟩ := hLS'_e s hs2
    rw [he1, he2]
    exact tprod_sdiff_mul_subset hSS'
      (fun v => localEulerFactor (twistSpectrum (heckeLocalVal F d.inv v) (sym2Spectrum (α v)))
        (placeNorm F v) s) hm2
  have hF_ord0 : meromorphicOrderAt F_fin 1 = (0 : ℤ) :=
    (meromorphicOrderAt_eq_int_iff hF_an.1.meromorphicAt).mpr
      ⟨F_fin, hF_an.1, hF_an.2, Filter.Eventually.of_forall fun z => by simp⟩
  have hLS'_lt : meromorphicOrderAt L_S' 1 < (0 : ℤ) := by
    have hmul_ord := meromorphicOrderAt_mul (hF_mero 1 trivial) (hLS'_m 1 trivial)
    rw [hF_ord0, WithTop.coe_zero, zero_add] at hmul_ord
    change meromorphicOrderAt (fun s => F_fin s * L_S' s) 1 = meromorphicOrderAt L_S' 1 at hmul_ord
    rw [← hmul_ord, ← hLS_eq_F]
    exact hLS_lt
  -- Step 3: `L_L = L_S' * L_η` on `{Re s > max ...}`, so `ord(L_L, 1) = ord(L_S', 1) + ord(L_η, 1) < 0`!
  have hLL_ord : meromorphicOrderAt L_L 1 = meromorphicOrderAt L_S' 1 + meromorphicOrderAt L_η 1 := by
    have hEq : meromorphicOrderAt L_L 1 = meromorphicOrderAt (L_S' * L_η) 1 :=
      meromorphicOrderAt_eq_of_eq_on_halfPlane (σ₀ := max (max σ_fac σ_L) (max σ_S' σ_η))
        hLL_m (hLS'_m.mul hLη_m) isPreconnected_univ (Set.mem_univ (1 : ℂ)) (Set.subset_univ _)
        fun s hs => by
          have h1 : σ_fac < s.re := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hs
          have h2 : σ_L < s.re := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hs
          have h3 : σ_S' < s.re := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hs
          have h4 : σ_η < s.re := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hs
          change L_L s = L_S' s * L_η s
          rw [(hLL_e s h2).2, (hLS'_e s h3).2, (hLη_e s h4).2]
          exact hfac s h1
    rw [hEq, meromorphicOrderAt_mul (hLS'_m 1 trivial) (hLη_m 1 trivial)]
  have hLL_lt : meromorphicOrderAt L_L 1 < (0 : ℤ) := by
    rw [hLL_ord]
    cases ha : meromorphicOrderAt L_S' 1 with
    | top => rw [ha] at hLS'_lt; exact absurd hLS'_lt (by simp)
    | coe a =>
      cases hb : meromorphicOrderAt L_η 1 with
      | top => rw [hb] at hLη_le; exact absurd hLη_le (by simp)
      | coe b =>
        rw [ha, WithTop.coe_lt_coe] at hLS'_lt
        rw [hb, WithTop.coe_le_coe] at hLη_le
        rw [← WithTop.coe_add, WithTop.coe_lt_coe]
        omega
  -- Step 4: Discriminant triviality via `pull`!
  refine ⟨pull ω_R, pull d, S_L, α_L, hcc_L, hdL_u, hdL_unr, hαL_sat,
    ⟨L_L, HasRightHalfPlaneEulerCont.toIsEulerContinuationAt ⟨hLL_m, σ_L, hLL_e⟩ 1, hLL_lt⟩, ?_⟩
  intro hcase
  have hpull_disc : (pull ω_R).mul ((pull d).mul ((pull d).mul (pull d))).inv =
      pull (ω_R.mul (d.mul (d.mul d)).inv) := by
    rw [hpull_mul, hpull_inv, hpull_mul, hpull_mul]
  rw [hpull_disc]
  rcases hcase with h1 | hηeq
  · exact hpull_triv _ h1
  · have hEq : ω_R.mul (d.mul (d.mul d)).inv = η := heckeChar_ext hηeq
    rw [hEq]
    exact hpull_η

/-- Part 1, `δ = 1`, over any totally real or CM field `F`. -/
theorem theoremB_sym2_pole_delta_one
    (hL : AutomorphicLInputs) (hBC : BaseChangeInputs)
    (hG : GaloisAttachmentInputs) (hB : TheoremBTransferInputs) (hA : AlgebraicGroupInputs)
    {F : Type} [Field F] [NumberField F] (hF : IsTotallyRealOrCM F)
    {V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)} {t : ℝ} {ω_R d : HeckeChar F}
    {S : Finset (HeightOneSpectrum (𝓞 F))} {α : SatakeFamily F 6}
    (h6_cusp : IsCuspidalAutomorphicRep F 6 V_pi W_pi)
    (h6_reg : IsRegularAlgebraic F 6 V_pi W_pi)
    (h6_unit : IsUnitaryNormalization F 6 V_pi W_pi V_R W_R t)
    (hcc : HasCentralCharacter F 6 V_R W_R ω_R)
    (hd_unit : IsUnitaryHeckeChar d)
    (hd_unram : ∀ v, v ∉ S → IsHeckeCharUnramifiedAt d v)
    (hα : IsSatakeFamilyOf F 6 V_R W_R S α)
    (hpole : HasEulerPoleAt S (sym2LocalFactors F S α d.inv) 1)
    (hδ1 : (ω_R.mul (d.mul (d.mul d)).inv).IsTrivial)
    {p : ℕ} [Fact p.Prime] {ι : AlgebraicClosure ℚ_[p] ≃+* ℂ} {ρ : AlgClGaloisRep F p 6}
    (hatt : IsAttachedMember F 6 V_R W_R t p ι ρ) :
    IsIrreducible ρ := by
  rcases hF with hTR | hCM
  · have hR_cusp : IsCuspidalAutomorphicRep F 6 V_R W_R :=
      hL.cuspidal_satake_basics.2.1 F 6 V_pi W_pi V_R W_R t h6_cusp h6_unit
    obtain ⟨L, _, _, _, η, hLCM, hcyc, _, hno_st⟩ :=
      hBC.exists_cm_quadratic_fresh_ram F hTR p S
    have hno_tw : ∀ k : ℕ, 1 ≤ k → k < 2 →
        ¬ IsAutomorphicIso F 6 (twistSubmodule (η.npow k) V_R) (twistSubmodule (η.npow k) W_R) V_R W_R := by
      intro k hk1 hk2
      have hk : k = 1 := by omega
      subst hk; rw [heckeChar_npow_one]
      exact hno_st 6 (by omega) V_R W_R hR_cusp (fun v hv => (hα v hv).1)
    obtain ⟨V_piL, W_piL, V_RL, W_RL, hL_cusp, hL_reg, hL_unit, hL_bc⟩ :=
      (hBC.cyclic_base_change F L 2 6 (by omega) η V_pi W_pi V_R W_R t hcyc h6_cusp h6_reg h6_unit).1 hno_tw
    have hRL_cusp : IsCuspidalAutomorphicRep L 6 V_RL W_RL :=
      hL.cuspidal_satake_basics.2.1 L 6 V_piL W_piL V_RL W_RL t hL_cusp hL_unit
    obtain ⟨ω_RL, d_L, S_L, α_L, hcc_L, hdL_u, hdL_unr, hαL_sat, hpole_L, hδL⟩ :=
      quadratic_bc_sym2_pole_persists hL hBC hcyc hR_cusp h6_unit.1 hcc hd_unit hd_unram hα hpole
        hL_bc hRL_cusp hL_unit.1
    obtain ⟨ρ_L, hρL_att, _⟩ :=
      hG.exists_attached_CM L (Or.inr hLCM) 6 V_piL W_piL V_RL W_RL t hL_cusp hL_reg hL_unit p ι
    have hρL_irr : IsIrreducible ρ_L :=
      theoremB_sym2_pole_delta_one_CM hL hBC hG hB hA hLCM hL_cusp hL_reg hL_unit hcc_L
        hdL_u hdL_unr hαL_sat hpole_L (hδL (Or.inl hδ1)) hρL_att
    have hiso := hG.attached_unique_and_bc.2.1 F L 6 V_R W_R V_RL W_RL t p ι ρ ρ_L hL_bc hatt hρL_att
    exact isIrreducible_of_resRep (isIrreducibleOn_of_iso hiso hρL_irr)
  · exact theoremB_sym2_pole_delta_one_CM hL hBC hG hB hA hCM h6_cusp h6_reg h6_unit hcc
      hd_unit hd_unram hα hpole hδ1 hatt

/-- Part 2 (unitary `η`, unitary cuspidal `P`), over any totally real or CM field `F`. -/
theorem theoremB_twisted_wedge2_unitary
    (hL : AutomorphicLInputs) (hBC : BaseChangeInputs)
    (hG : GaloisAttachmentInputs) (hB : TheoremBTransferInputs) (hA : AlgebraicGroupInputs)
    {F : Type} [Field F] [NumberField F] (hF : IsTotallyRealOrCM F)
    {V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)} {t : ℝ}
    {η : HeckeChar F} {V_P W_P : Submodule ℂ (AdelicGL F 4 → ℂ)}
    (h6_cusp : IsCuspidalAutomorphicRep F 6 V_pi W_pi)
    (h6_reg : IsRegularAlgebraic F 6 V_pi W_pi)
    (h6_unit : IsUnitaryNormalization F 6 V_pi W_pi V_R W_R t)
    (hη_unit : IsUnitaryHeckeChar η)
    (hP_cusp : IsCuspidalAutomorphicRep F 4 V_P W_P)
    (hP_unit : IsUnitaryAutomorphicRep F 4 V_P W_P)
    (htr : IsTwistedExtSquareTransfer F V_R W_R η V_P W_P)
    {p : ℕ} [Fact p.Prime] {ι : AlgebraicClosure ℚ_[p] ≃+* ℂ} {ρ : AlgClGaloisRep F p 6}
    (hatt : IsAttachedMember F 6 V_R W_R t p ι ρ) :
    IsIrreducible ρ := by
  classical
  rcases hF with hTR | hCM
  · have hR_cusp : IsCuspidalAutomorphicRep F 6 V_R W_R :=
      hL.cuspidal_satake_basics.2.1 F 6 V_pi W_pi V_R W_R t h6_cusp h6_unit
    obtain ⟨_, S_R, α_R, _, _, hαR_sat, _⟩ := hL.cuspidal_satake_basics.1 F 6 V_R W_R hR_cusp h6_unit.1
    obtain ⟨_, S_P, α_P, _, _, hαP_sat, _⟩ := hL.cuspidal_satake_basics.1 F 4 V_P W_P hP_cusp hP_unit
    rcases htr with ⟨S_tr, hS_tr⟩
    let S_bad : Finset (HeightOneSpectrum (𝓞 F)) := S_R ∪ S_P ∪ S_tr
    obtain ⟨L, _, _, _, η_cm, hLCM, hcyc, _, hno_st⟩ :=
      hBC.exists_cm_quadratic_fresh_ram F hTR p S_bad
    have hno_R : ∀ k : ℕ, 1 ≤ k → k < 2 →
        ¬ IsAutomorphicIso F 6 (twistSubmodule (η_cm.npow k) V_R) (twistSubmodule (η_cm.npow k) W_R) V_R W_R := by
      intro k hk1 hk2; have hk : k = 1 := by omega
      subst hk; rw [heckeChar_npow_one]
      exact hno_st 6 (by omega) V_R W_R hR_cusp (fun v hv =>
        (hαR_sat v (fun h => hv (Finset.mem_union_left _ (Finset.mem_union_left _ h)))).1)
    have hno_P : ∀ k : ℕ, 1 ≤ k → k < 2 →
        ¬ IsAutomorphicIso F 4 (twistSubmodule (η_cm.npow k) V_P) (twistSubmodule (η_cm.npow k) W_P) V_P W_P := by
      intro k hk1 hk2; have hk : k = 1 := by omega
      subst hk; rw [heckeChar_npow_one]
      exact hno_st 4 (by omega) V_P W_P hP_cusp (fun v hv =>
        (hαP_sat v (fun h => hv (Finset.mem_union_left _ (Finset.mem_union_right _ h)))).1)
    obtain ⟨V_piL, W_piL, V_RL, W_RL, hL_cusp, hL_reg, hL_unit, hRL_bc⟩ :=
      (hBC.cyclic_base_change F L 2 6 (by omega) η_cm V_pi W_pi V_R W_R t hcyc h6_cusp h6_reg h6_unit).1 hno_R
    obtain ⟨V_PL, W_PL, hPL_cusp, hPL_unit, hPL_bc⟩ :=
      hBC.cuspidal_cyclic_base_change F L 2 4 (by omega) η_cm V_P W_P hcyc hP_cusp hP_unit hno_P
    obtain ⟨η_L, S_ηL, hηL_unit, hηL_unr, hηL_val⟩ :=
      hBC.hecke_base_change F L η S_tr hη_unit (fun v hv => (hS_tr v hv).1)
    -- Show `IsTwistedExtSquareTransfer L V_RL W_RL η_L V_PL W_PL` via `stdSpectrum_pow`, `ext2Spectrum_pow`, `twistSpectrum_pow`!
    have htr_L : IsTwistedExtSquareTransfer L V_RL W_RL η_L V_PL W_PL := by
      rcases hRL_bc with ⟨S_bcR, hbcR⟩
      rcases hPL_bc with ⟨S_bcP, hbcP⟩
      obtain ⟨S_ab, hS_ab⟩ := exists_finset_above F L (S_tr ∪ S_bcR ∪ S_bcP)
      refine ⟨S_ηL ∪ S_ab, fun w hw => ?_⟩
      have hw_η : w ∉ S_ηL := fun h => hw (Finset.mem_union_left _ h)
      have hw_ab : w ∉ S_ab := fun h => hw (Finset.mem_union_right _ h)
      let v := contractPlace F L w
      have hv_all : v ∉ S_tr ∪ S_bcR ∪ S_bcP := hS_ab w hw_ab
      have hv_tr : v ∉ S_tr := fun h => hv_all (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hv_bcR : v ∉ S_bcR := fun h => hv_all (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hv_bcP : v ∉ S_bcP := fun h => hv_all (Finset.mem_union_right _ h)
      obtain ⟨_, ⟨β₀, hβ₀_sat⟩, hmatch₀⟩ := hS_tr v hv_tr
      obtain ⟨f₀, hf₀_norm, hf₀_sat⟩ := (hbcP v hv_bcP w (fun _ => Iff.rfl)).2 β₀ hβ₀_sat
      -- `SatakeAt` determines the spherical Hecke eigenvalues `e_k(β_L)`, hence `stdSpectrum β_L`
      -- uniquely via Vieta's formulas.
      refine ⟨hηL_unr w hw_η, ⟨fun i => (β₀ i) ^ f₀, hf₀_sat⟩, fun β_L hβL_sat => ?_⟩
      obtain ⟨α₀, hα₀_sat, hspec₀⟩ := hmatch₀ β₀ hβ₀_sat
      obtain ⟨f₁, hf₁_norm, hf₁_sat⟩ := (hbcR v hv_bcR w (fun _ => Iff.rfl)).2 α₀ hα₀_sat
      have hq_gt : 1 < (placeNorm F v : ℝ) := (hL.ramanujan_fin F 6 V_R W_R hR_cusp h6_unit.1 v α₀ hα₀_sat).1
      have hq_ge2 : 2 ≤ placeNorm F v := by
        have hq1 : 1 < placeNorm F v := by exact_mod_cast hq_gt
        omega
      have hf_eq : f₁ = f₀ := Nat.pow_right_injective hq_ge2 (hf₁_norm.trans hf₀_norm.symm)
      subst hf_eq
      have hη_pow : heckeLocalVal L η_L w = (heckeLocalVal F η v) ^ f₁ :=
        hηL_val v w hv_tr hw_η (fun _ => Iff.rfl) f₁ hf₁_norm
      refine ⟨fun i => (α₀ i) ^ f₁, hf₁_sat, ?_⟩
      have hstd_βL : stdSpectrum β_L = stdSpectrum (fun i => (β₀ i) ^ f₁) :=
        hL.satake_unique L 4 V_PL W_PL w β_L (fun i => (β₀ i) ^ f₁) hβL_sat hf₀_sat
      rw [stdSpectrum_pow, hspec₀, ← twistSpectrum_pow, ← hη_pow, ← ext2Spectrum_pow,
        ext2Spectrum_eq_of_stdSpectrum_eq hstd_βL]
    obtain ⟨ρ_L, hρL_att, _⟩ :=
      hG.exists_attached_CM L (Or.inr hLCM) 6 V_piL W_piL V_RL W_RL t hL_cusp hL_reg hL_unit p ι
    have hρL_irr : IsIrreducible ρ_L :=
      theoremB_twisted_wedge2_CM hL hBC hG hB hA hLCM hL_cusp hL_reg hL_unit
        hηL_unit hPL_cusp hPL_unit htr_L hρL_att
    have hiso := hG.attached_unique_and_bc.2.1 F L 6 V_R W_R V_RL W_RL t p ι ρ ρ_L hRL_bc hatt hρL_att
    exact isIrreducible_of_resRep (isIrreducibleOn_of_iso hiso hρL_irr)
  · exact theoremB_twisted_wedge2_CM hL hBC hG hB hA hCM h6_cusp h6_reg h6_unit
      hη_unit hP_cusp hP_unit htr hatt

/-- **The paper, Theorem B (complete):** both Part 1 (orthogonal `Sym²` pole, `δ = 1` or
nontrivial `δ` with TR/CM quadratic field `L / F`) and Part 2 (arbitrary twisted `∧² GL_4`
transfer) over any totally real or CM number field `F`. -/
theorem theoremB_full
    (hL : AutomorphicLInputs) (hBC : BaseChangeInputs)
    (hG : GaloisAttachmentInputs) (hB : TheoremBTransferInputs) (hA : AlgebraicGroupInputs) :
    TheoremB_Statement := by
  intro F _ _ hF V_pi W_pi V_R W_R t ω_R h6_cusp h6_reg h6_unit hcc
  have hR_cusp : IsCuspidalAutomorphicRep F 6 V_R W_R :=
    hL.cuspidal_satake_basics.2.1 F 6 V_pi W_pi V_R W_R t h6_cusp h6_unit
  constructor
  · -- Part 1: `Sym² ⊗ d⁻¹` pole at `s = 1`
    intro d S α hd_unit hd_unram hα_sat hpole
    obtain ⟨hmult, hδsq⟩ :=
      sym2_pole_gives_multiplier_and_delta_sq hL hR_cusp h6_unit.1 hcc hd_unit hd_unram hα_sat hpole
    refine ⟨hmult, hδsq, ?_⟩
    set δ : HeckeChar F := ω_R.mul (d.mul (d.mul d)).inv
    intro hcase p _ ι ρ hatt
    rcases hcase with hδ1 | ⟨L, _, _, _, hL_trcm, hquad⟩
    · exact theoremB_sym2_pole_delta_one hL hBC hG hB hA hF h6_cusp h6_reg h6_unit hcc
        hd_unit hd_unram hα_sat hpole hδ1 hatt
    · by_cases hδ_triv : δ.IsTrivial
      · exact theoremB_sym2_pole_delta_one hL hBC hG hB hA hF h6_cusp h6_reg h6_unit hcc
          hd_unit hd_unram hα_sat hpole hδ_triv hatt
      · -- Nontrivial quadratic `δ` cutting out TR or CM quadratic `L / F`!
        have hgal : IsGalois F L := isGalois_of_finrank_two F L hquad.1
        have hcyc : IsPrimeCyclicExtension F L 2 δ :=
          ⟨Nat.prime_two, hquad.1, hgal, hδ_triv,
            fun x => by simpa [HeckeChar.npow, HeckeChar.mul, trivialHeckeChar] using hδsq x,
            hquad.2⟩
        by_cases hRst : ∃ k : ℕ, 1 ≤ k ∧ k < 2 ∧
            IsAutomorphicIso F 6 (twistSubmodule (δ.npow k) V_R) (twistSubmodule (δ.npow k) W_R)
              V_R W_R
        · -- `R ⊗ δ ≃ R`: `BC_{L/F}(R)` splits into two conjugate regular algebraic ternary cusps
          -- over TR/CM `L` -> both irreducible by Lemma 3.1 -> `ρ` irreducible (proved via `irreducible_of_split_bc`)!
          obtain ⟨hdvd, V_sub, W_sub, V_pi_sub, W_pi_sub, t_sub, ht_sub, hsub_props, hsplit⟩ :=
            (hBC.cyclic_base_change F L 2 6 (by omega) δ V_pi W_pi V_R W_R t hcyc h6_cusp h6_reg h6_unit).2 hRst
          have hex_ρ : ∀ i : Fin 2, ∃ ρ_i : AlgClGaloisRep L p 3,
              IsAttachedMember L 3 (V_sub i) (W_sub i) t_sub p ι ρ_i ∧ IsDeRham ρ_i := fun i =>
            hG.exists_attached_CM L hL_trcm 3 (V_pi_sub i) (W_pi_sub i) (V_sub i) (W_sub i) t_sub
              (hsub_props i).1 (hsub_props i).2.1 (hsub_props i).2.2 p ι
          let ρ_sub : Fin 2 → AlgClGaloisRep L p 3 := fun i => Classical.choose (hex_ρ i)
          have hρ_sub_att : ∀ i : Fin 2, IsAttachedMember L 3 (V_sub i) (W_sub i) t_sub p ι (ρ_sub i) :=
            fun i => (Classical.choose_spec (hex_ρ i)).1
          have hρ_sub_irr : ∀ i : Fin 2, IsIrreducible (ρ_sub i) := fun i =>
            lemma3_1_ternary_irreducible hL hBC hG hB hL_trcm
              (hsub_props i).1 (hsub_props i).2.1 (hsub_props i).2.2 (hρ_sub_att i)
          exact irreducible_of_split_bc hG (by omega) hdvd hcyc ht_sub hsplit hatt hρ_sub_att hρ_sub_irr
        · -- `R` has no `δ` self-twist: `R_L = BC_{L/F}(R)` is cuspidal over TR/CM `L` with
          -- `Sym² ⊗ d_L⁻¹` pole and `δ_L = 1`!
          have hno : ∀ k : ℕ, 1 ≤ k → k < 2 →
              ¬ IsAutomorphicIso F 6 (twistSubmodule (δ.npow k) V_R)
                  (twistSubmodule (δ.npow k) W_R) V_R W_R := by
            intro k hk1 hk2 h; exact hRst ⟨k, hk1, hk2, h⟩
          obtain ⟨V_piL, W_piL, V_RL, W_RL, hL_cusp, hL_reg, hL_unit, hL_bc⟩ :=
            (hBC.cyclic_base_change F L 2 6 (by omega) δ V_pi W_pi V_R W_R t hcyc h6_cusp h6_reg h6_unit).1 hno
          have hRL_cusp : IsCuspidalAutomorphicRep L 6 V_RL W_RL :=
            hL.cuspidal_satake_basics.2.1 L 6 V_piL W_piL V_RL W_RL t hL_cusp hL_unit
          obtain ⟨ω_RL, d_L, S_L, α_L, hcc_L, hdL_u, hdL_unr, hαL_sat, hpole_L, hδL⟩ :=
            quadratic_bc_sym2_pole_persists hL hBC hcyc hR_cusp h6_unit.1 hcc hd_unit hd_unram
              hα_sat hpole hL_bc hRL_cusp hL_unit.1
          obtain ⟨ρ_L, hρL_att, _⟩ :=
            hG.exists_attached_CM L hL_trcm 6 V_piL W_piL V_RL W_RL t hL_cusp hL_reg hL_unit p ι
          have hρL_irr : IsIrreducible ρ_L :=
            theoremB_sym2_pole_delta_one hL hBC hG hB hA hL_trcm hL_cusp hL_reg hL_unit hcc_L
              hdL_u hdL_unr hαL_sat hpole_L (hδL (Or.inr fun _ => rfl)) hρL_att
          have hiso := hG.attached_unique_and_bc.2.1 F L 6 V_R W_R V_RL W_RL t p ι ρ ρ_L hL_bc hatt hρL_att
          exact isIrreducible_of_resRep (isIrreducibleOn_of_iso hiso hρL_irr)
  · -- Part 2: arbitrary twisted `∧² GL_4` transfer (`η`, cuspidal `V_4 W_4`)
    intro η V_4 W_4 h4_cusp htr p _ ι ρ hatt
    -- Unitary normalization of `V_4 W_4` and modulus decomposition of `η`:
    obtain ⟨V_P, W_P, t_4, hP_unorm, hP_sat_shift⟩ :=
      hL.cuspidal_satake_basics.2.2 F 4 V_4 W_4 h4_cusp
    have hP_cusp : IsCuspidalAutomorphicRep F 4 V_P W_P :=
      hL.cuspidal_satake_basics.2.1 F 4 V_4 W_4 V_P W_P t_4 h4_cusp hP_unorm
    obtain ⟨η₀, e_η, hη₀_unit, _, hη_unr, hη_val⟩ := hL.hecke_modulus_decomp F η
    obtain ⟨ω_R', S_R, _, hωR'_u, _, _, hωR'_prod⟩ :=
      hL.cuspidal_satake_basics.1 F 6 V_R W_R hR_cusp h6_unit.1
    obtain ⟨ω_P, S_P, _, hωP_u, _, _, hωP_prod⟩ :=
      hL.cuspidal_satake_basics.1 F 4 V_P W_P hP_cusp hP_unorm.1
    rcases htr with ⟨S_tr, hS_tr⟩
    -- Prove `e_η + 2 * t_4 = 0` by taking norms of the 6-fold product at a single good place `v ∉ S_tr`!
    have hshift0 : e_η + 2 * t_4 = 0 := by
      obtain ⟨v, hv⟩ := exists_place_not_mem F S_tr
      obtain ⟨hηv, ⟨β, hβ_sat⟩, hmatch⟩ := hS_tr v hv
      obtain ⟨α, hα_sat, hspec⟩ := hmatch β hβ_sat
      have hβP_sat : SatakeAt F 4 V_P W_P v (fun i => ((placeNorm F v : ℂ) ^ (t_4 : ℂ)) * β i) :=
        (hP_sat_shift v β).mp hβ_sat
      have hram := hL.ramanujan_fin F 6 V_R W_R hR_cusp h6_unit.1 v α hα_sat
      have hq_gt : 1 < (placeNorm F v : ℝ) := hram.1
      have hq_pos : 0 < (placeNorm F v : ℝ) := by linarith
      have hq0 : (placeNorm F v : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hq_pos)
      have hprod_R : ‖(stdSpectrum α).prod‖ = 1 := by
        rw [stdSpectrum_prod, (hωR'_prod v α hα_sat).2]
        exact heckeLocalVal_norm_one hωR'_u (hωR'_prod v α hα_sat).1
      have hprod_P : ‖∏ i : Fin 4, ((placeNorm F v : ℂ) ^ (t_4 : ℂ)) * β i‖ = 1 := by
        rw [(hωP_prod v _ hβP_sat).2]
        exact heckeLocalVal_norm_one hωP_u (hωP_prod v _ hβP_sat).1
      have hη₀_unrv : IsHeckeCharUnramifiedAt η₀ v := (hη_unr v).mp hηv
      have hη_norm : ‖heckeLocalVal F η v‖ = (placeNorm F v : ℝ) ^ (-e_η) := by
        rw [hη_val v hη₀_unrv, norm_mul, heckeLocalVal_norm_one hη₀_unit hη₀_unrv, one_mul,
          ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq_pos]
        simp
      have hprod_eq := congrArg (fun M : Multiset ℂ => ‖M.prod‖) hspec
      rw [hprod_R, twistSpectrum_prod, ext2Spectrum_card_fin4, ext2Spectrum_prod_fin4,
        norm_mul, norm_pow, norm_pow, hη_norm] at hprod_eq
      -- Relate `‖∏ β i‖` to `1` via `hprod_P`:
      have hβ_prod_norm : ‖∏ i : Fin 4, β i‖ = (placeNorm F v : ℝ) ^ (-(4 * t_4)) := by
        have h1 : (∏ i : Fin 4, ((placeNorm F v : ℂ) ^ (t_4 : ℂ)) * β i) =
            ((placeNorm F v : ℂ) ^ (t_4 : ℂ)) ^ 4 * ∏ i : Fin 4, β i := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [h1, norm_mul, norm_pow, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hq_pos] at hprod_P
        simp only [Complex.ofReal_re] at hprod_P
        have hpos_pow : 0 < ((placeNorm F v : ℝ) ^ t_4) ^ 4 :=
          pow_pos (Real.rpow_pos_of_pos hq_pos t_4) 4
        have heq1 : ‖∏ i : Fin 4, β i‖ = (((placeNorm F v : ℝ) ^ t_4) ^ 4)⁻¹ :=
          eq_inv_of_mul_eq_one_right hprod_P
        rw [heq1, ← Real.rpow_natCast _ 4, ← Real.rpow_mul (le_of_lt hq_pos), ← Real.rpow_neg (le_of_lt hq_pos)]
        congr 1; ring
      rw [hβ_prod_norm, ← Real.rpow_natCast _ 6, ← Real.rpow_mul (le_of_lt hq_pos),
        ← Real.rpow_natCast _ 3, ← Real.rpow_mul (le_of_lt hq_pos),
        ← Real.rpow_add hq_pos] at hprod_eq
      have hpow0 : (placeNorm F v : ℝ) ^ (-e_η * 6 + -(4 * t_4) * 3) = (placeNorm F v : ℝ) ^ (0 : ℝ) := by
        rw [Real.rpow_zero]; exact hprod_eq.symm
      have hinj := (Real.strictMono_rpow_of_base_gt_one hq_gt).injective hpow0
      linarith
    -- Now `IsTwistedExtSquareTransfer F V_R W_R η₀ V_P W_P` holds cleanly!
    have htr₀ : IsTwistedExtSquareTransfer F V_R W_R η₀ V_P W_P := by
      refine ⟨S_tr, fun v hv => ?_⟩
      obtain ⟨hηv, ⟨β₀, hβ₀_sat⟩, hmatch⟩ := hS_tr v hv
      have hη₀v : IsHeckeCharUnramifiedAt η₀ v := (hη_unr v).mp hηv
      refine ⟨hη₀v, ⟨fun i => ((placeNorm F v : ℂ) ^ (t_4 : ℂ)) * β₀ i, (hP_sat_shift v β₀).mp hβ₀_sat⟩,
        fun β_P hβP_sat => ?_⟩
      -- Recover `β = q_v^{-t_4} · β_P` with `SatakeAt F 4 V_4 W_4 v β`:
      have hq_gt : 1 < (placeNorm F v : ℝ) :=
        (hL.ramanujan_fin F 4 V_P W_P hP_cusp hP_unorm.1 v β_P hβP_sat).1
      have hq_pos : 0 < (placeNorm F v : ℝ) := by linarith
      have hq0 : (placeNorm F v : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hq_pos)
      let β : Fin 4 → ℂ := fun i => ((placeNorm F v : ℂ) ^ (-t_4 : ℂ)) * β_P i
      have hβ_eq : (fun i => ((placeNorm F v : ℂ) ^ (t_4 : ℂ)) * β i) = β_P := by
        ext i; simp only [β, ← mul_assoc, ← Complex.cpow_add _ _ hq0, add_neg_cancel, Complex.cpow_zero, one_mul]
      have hβ_sat : SatakeAt F 4 V_4 W_4 v β := (hP_sat_shift v β).mpr (hβ_eq ▸ hβP_sat)
      obtain ⟨α, hα_sat, hspec⟩ := hmatch β hβ_sat
      refine ⟨α, hα_sat, ?_⟩
      rw [hspec, hη_val v hη₀v]
      unfold twistSpectrum ext2Spectrum
      rw [Multiset.map_map, Multiset.map_map]
      congr 1; ext ⟨i, j⟩
      simp only [Function.comp_apply, β]
      have hcancel : (placeNorm F v : ℂ) ^ (-e_η : ℂ) *
          ((placeNorm F v : ℂ) ^ (-t_4 : ℂ) * (placeNorm F v : ℂ) ^ (-t_4 : ℂ)) = 1 := by
        rw [← Complex.cpow_add _ _ hq0, ← Complex.cpow_add _ _ hq0]
        have hexp : (-e_η : ℂ) + ((-t_4 : ℂ) + (-t_4 : ℂ)) = 0 := by
          have : (-e_η : ℝ) + ((-t_4 : ℝ) + (-t_4 : ℝ)) = 0 := by linarith
          exact_mod_cast this
        rw [hexp, Complex.cpow_zero]
      calc (heckeLocalVal F η₀ v * (placeNorm F v : ℂ) ^ (-e_η : ℂ)) *
            ((placeNorm F v : ℂ) ^ (-t_4 : ℂ) * β_P i * ((placeNorm F v : ℂ) ^ (-t_4 : ℂ) * β_P j))
          = heckeLocalVal F η₀ v * (β_P i * β_P j) *
              ((placeNorm F v : ℂ) ^ (-e_η : ℂ) *
                ((placeNorm F v : ℂ) ^ (-t_4 : ℂ) * (placeNorm F v : ℂ) ^ (-t_4 : ℂ))) := by ring
        _ = heckeLocalVal F η₀ v * (β_P i * β_P j) := by rw [hcancel, mul_one]
    exact theoremB_twisted_wedge2_unitary hL hBC hG hB hA hF h6_cusp h6_reg h6_unit
      hη₀_unit hP_cusp hP_unorm.1 htr₀ hatt

end P102_1D.Section5
