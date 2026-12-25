-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import P102_1D.ExternalInputs

@[expose] public section

/-!
# Local Hecke Character, Uniformizer, and Twisted Euler-Factor Helpers

Unconditional pure-Mathlib lemmas (completely proved, no custom axioms) on:
- Existence of a local uniformizer `ϖ ∈ F_v^×` at every finite place `v` of a number field `F`;
- Exact multiplicativity, inversion, nonvanishing, and unitarity of `heckeLocalVal`;
- Closure of `IsUnitaryHeckeChar` and `IsHeckeCharUnramifiedAt` under `mul`, `inv`, `npow`;
- Twisted `Sym² · ∧² = R × R` local Euler factor identity;
- Uniqueness of `meromorphicOrderAt` across any two `IsEulerContinuationAt` / `HasRightHalfPlaneEulerCont`
  continuations of the same local Euler factors.
-/

noncomputable section

open Finset Multiset IsDedekindDomain NumberField
open P102_1D.Automorphic P102_1D.LFunctions P102_1D.VirtualL P102_1D.External

namespace P102_1D.Helpers

/-! ### 1. Existence of Local Uniformizers & Multiplicativity of `heckeLocalVal` -/

/-- Every finite place `v` of a number field `F` admits a local uniformizer `ϖ ∈ (v.adicCompletion F)ˣ`. -/
theorem exists_localUniformizer (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) :
    ∃ ϖ : (v.adicCompletion F)ˣ, IsLocalUniformizer v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  let x : v.adicCompletion F := (π : v.adicCompletion F)
  have hvx : Valued.v x = Multiplicative.ofAdd (-1 : ℤ) :=
    (IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v π).trans hπ
  have hx_ne : x ≠ 0 := by
    intro h0
    rw [h0, _root_.map_zero] at hvx
    exact absurd hvx (by simp)
  exact ⟨Units.mk0 x hx_ne, hvx⟩

/-- If `χ` is unramified at `v`, any two uniformizers give the same value `χ(localFinIdele F v ϖ)`. -/
theorem heckeChar_uniformizer_indep {F : Type*} [Field F] [NumberField F]
    {χ : HeckeChar F} {v : HeightOneSpectrum (𝓞 F)} (hunram : IsHeckeCharUnramifiedAt χ v)
    (ϖ₁ ϖ₂ : (v.adicCompletion F)ˣ)
    (h₁ : IsLocalUniformizer v ϖ₁) (h₂ : IsLocalUniformizer v ϖ₂) :
    χ (localFinIdele F v ϖ₁) = χ (localFinIdele F v ϖ₂) := by
  classical
  let u : (v.adicCompletion F)ˣ := ϖ₁ * ϖ₂⁻¹
  have hvu : Valued.v (u : v.adicCompletion F) = 1 := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, _root_.map_mul, map_inv₀, h₁, h₂,
      mul_inv_cancel₀ (by simp)]
  have hvu_inv : Valued.v ((u : v.adicCompletion F)⁻¹) = 1 := by
    rw [map_inv₀, hvu, inv_one]
  have hu_mem : (u : v.adicCompletion F) ∈ v.adicCompletionIntegers F := by
    change Valued.v (u : v.adicCompletion F) ≤ 1; rw [hvu]
  have hu_inv_mem : ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ∈ v.adicCompletionIntegers F := by
    rw [Units.val_inv_eq_inv_val]
    change Valued.v ((u : v.adicCompletion F)⁻¹) ≤ 1; rw [hvu_inv]
  have h1 : χ (localFinIdele F v u) = 1 := hunram u hu_mem (by simpa [Units.val_inv_eq_inv_val] using hu_inv_mem)
  have hmul : localFinIdele F v ϖ₁ = localFinIdele F v u * localFinIdele F v ϖ₂ := by
    apply Prod.ext
    · simp [localFinIdele]
    · apply Units.ext
      apply RestrictedProduct.ext
      intro w
      change (if h : w = v then h ▸ (ϖ₁ : v.adicCompletion F) else 1) =
        (if h : w = v then h ▸ (u : v.adicCompletion F) else 1) *
        (if h : w = v then h ▸ (ϖ₂ : v.adicCompletion F) else 1)
      by_cases hw : w = v
      · subst hw; simp [u]
      · simp [hw]
  rw [hmul, _root_.map_mul, h1, one_mul]

/-- Every unramified Hecke character satisfies `HeckeCharAtPlace χ v (heckeLocalVal F χ v)`. -/
theorem heckeCharAtPlace_of_unramified {F : Type*} [Field F] [NumberField F]
    {χ : HeckeChar F} {v : HeightOneSpectrum (𝓞 F)} (hunram : IsHeckeCharUnramifiedAt χ v) :
    HeckeCharAtPlace χ v (heckeLocalVal F χ v) := by
  obtain ⟨ϖ₀, hϖ₀⟩ := exists_localUniformizer F v
  have hex : ∃ c : ℂ, HeckeCharAtPlace χ v c :=
    ⟨(χ (localFinIdele F v ϖ₀) : ℂ), hunram, fun ϖ hϖ =>
      congrArg Units.val (heckeChar_uniformizer_indep hunram ϖ ϖ₀ hϖ hϖ₀)⟩
  unfold heckeLocalVal
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec

theorem heckeLocalVal_eq_of_atPlace {F : Type*} [Field F] [NumberField F]
    {χ : HeckeChar F} {v : HeightOneSpectrum (𝓞 F)} {c : ℂ}
    (h : HeckeCharAtPlace χ v c) : heckeLocalVal F χ v = c := by
  obtain ⟨ϖ, hϖ⟩ := exists_localUniformizer F v
  have h1 := heckeCharAtPlace_of_unramified h.1
  rw [← h1.2 ϖ hϖ, h.2 ϖ hϖ]

theorem heckeLocalVal_trivial (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) :
    heckeLocalVal F (trivialHeckeChar F) v = 1 :=
  heckeLocalVal_eq_of_atPlace ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem heckeChar_mul_unramified {F : Type*} [Field F] [NumberField F]
    {χ₁ χ₂ : HeckeChar F} {v : HeightOneSpectrum (𝓞 F)}
    (h₁ : IsHeckeCharUnramifiedAt χ₁ v) (h₂ : IsHeckeCharUnramifiedAt χ₂ v) :
    IsHeckeCharUnramifiedAt (χ₁.mul χ₂) v := fun u hu hu' => by
  change χ₁ (localFinIdele F v u) * χ₂ (localFinIdele F v u) = 1
  rw [h₁ u hu hu', h₂ u hu hu', one_mul]

theorem heckeChar_inv_unramified {F : Type*} [Field F] [NumberField F]
    {χ : HeckeChar F} {v : HeightOneSpectrum (𝓞 F)}
    (h : IsHeckeCharUnramifiedAt χ v) :
    IsHeckeCharUnramifiedAt χ.inv v := fun u hu hu' => by
  change (χ (localFinIdele F v u))⁻¹ = 1
  rw [h u hu hu', inv_one]

theorem heckeChar_npow_unramified {F : Type*} [Field F] [NumberField F]
    {χ : HeckeChar F} {v : HeightOneSpectrum (𝓞 F)}
    (h : IsHeckeCharUnramifiedAt χ v) : ∀ k : ℕ, IsHeckeCharUnramifiedAt (χ.npow k) v
  | 0 => fun _ _ _ => rfl
  | k + 1 => heckeChar_mul_unramified (heckeChar_npow_unramified h k) h

theorem heckeChar_mul_unitary {F : Type*} [Field F] [NumberField F]
    {χ₁ χ₂ : HeckeChar F} (h₁ : IsUnitaryHeckeChar χ₁) (h₂ : IsUnitaryHeckeChar χ₂) :
    IsUnitaryHeckeChar (χ₁.mul χ₂) := fun x => by
  change ‖(χ₁ x : ℂ) * (χ₂ x : ℂ)‖ = 1
  rw [norm_mul, h₁ x, h₂ x, one_mul]

theorem heckeChar_inv_unitary {F : Type*} [Field F] [NumberField F]
    {χ : HeckeChar F} (h : IsUnitaryHeckeChar χ) :
    IsUnitaryHeckeChar χ.inv := fun x => by
  change ‖((χ x)⁻¹ : ℂˣ).val‖ = 1
  rw [Units.val_inv_eq_inv_val, norm_inv, h x, inv_one]

theorem heckeChar_npow_unitary {F : Type*} [Field F] [NumberField F]
    {χ : HeckeChar F} (h : IsUnitaryHeckeChar χ) : ∀ k : ℕ, IsUnitaryHeckeChar (χ.npow k)
  | 0 => fun _ => by simp [HeckeChar.npow, trivialHeckeChar]
  | k + 1 => heckeChar_mul_unitary (heckeChar_npow_unitary h k) h

theorem heckeLocalVal_mul {F : Type*} [Field F] [NumberField F]
    {χ₁ χ₂ : HeckeChar F} {v : HeightOneSpectrum (𝓞 F)}
    (h₁ : IsHeckeCharUnramifiedAt χ₁ v) (h₂ : IsHeckeCharUnramifiedAt χ₂ v) :
    heckeLocalVal F (χ₁.mul χ₂) v = heckeLocalVal F χ₁ v * heckeLocalVal F χ₂ v := by
  apply heckeLocalVal_eq_of_atPlace
  refine ⟨heckeChar_mul_unramified h₁ h₂, fun ϖ hϖ => ?_⟩
  have ha := (heckeCharAtPlace_of_unramified h₁).2 ϖ hϖ
  have hb := (heckeCharAtPlace_of_unramified h₂).2 ϖ hϖ
  change (χ₁ (localFinIdele F v ϖ) : ℂ) * (χ₂ (localFinIdele F v ϖ) : ℂ) = _
  rw [ha, hb]

theorem heckeLocalVal_inv {F : Type*} [Field F] [NumberField F]
    {χ : HeckeChar F} {v : HeightOneSpectrum (𝓞 F)}
    (h : IsHeckeCharUnramifiedAt χ v) :
    heckeLocalVal F χ.inv v = (heckeLocalVal F χ v)⁻¹ := by
  apply heckeLocalVal_eq_of_atPlace
  refine ⟨heckeChar_inv_unramified h, fun ϖ hϖ => ?_⟩
  have ha := (heckeCharAtPlace_of_unramified h).2 ϖ hϖ
  change (((χ (localFinIdele F v ϖ))⁻¹ : ℂˣ) : ℂ) = _
  rw [Units.val_inv_eq_inv_val, ha]

theorem heckeLocalVal_ne_zero {F : Type*} [Field F] [NumberField F]
    {χ : HeckeChar F} {v : HeightOneSpectrum (𝓞 F)}
    (h : IsHeckeCharUnramifiedAt χ v) : heckeLocalVal F χ v ≠ 0 := by
  obtain ⟨ϖ, hϖ⟩ := exists_localUniformizer F v
  have ha := (heckeCharAtPlace_of_unramified h).2 ϖ hϖ
  rw [← ha]
  exact (χ (localFinIdele F v ϖ)).ne_zero

theorem heckeLocalVal_norm_one {F : Type*} [Field F] [NumberField F]
    {χ : HeckeChar F} {v : HeightOneSpectrum (𝓞 F)}
    (hu : IsUnitaryHeckeChar χ) (h : IsHeckeCharUnramifiedAt χ v) :
    ‖heckeLocalVal F χ v‖ = 1 := by
  obtain ⟨ϖ, hϖ⟩ := exists_localUniformizer F v
  have ha := (heckeCharAtPlace_of_unramified h).2 ϖ hϖ
  rw [← ha]
  exact hu (localFinIdele F v ϖ)

/-! ### 2. Twisted `Sym² · ∧² = R × R` and Euler Continuation Order Uniqueness -/

theorem twistSpectrum_add (c : ℂ) (U V : Multiset ℂ) :
    twistSpectrum c (U + V) = twistSpectrum c U + twistSpectrum c V := by
  simp [twistSpectrum]

theorem sym2Spectrum_add_ext2Spectrum {n : ℕ} (α : Fin n → ℂ) :
    sym2Spectrum α + ext2Spectrum α = rankinSpectrum α α := by
  unfold sym2Spectrum ext2Spectrum rankinSpectrum
  have hpart :
      ((Finset.univ.product Finset.univ).filter fun p : Fin n × Fin n => p.1 ≤ p.2).val +
      ((Finset.univ.product Finset.univ).filter fun p : Fin n × Fin n => ¬ (p.1 ≤ p.2)).val =
      (Finset.univ.product Finset.univ).val := by
    exact Multiset.filter_add_not (fun p : Fin n × Fin n => p.1 ≤ p.2)
      (Finset.univ.product Finset.univ).val
  have hswap :
      (((Finset.univ.product Finset.univ).filter fun p : Fin n × Fin n => p.1 < p.2).val.map
        fun p => α p.1 * α p.2) =
      (((Finset.univ.product Finset.univ).filter fun p : Fin n × Fin n => ¬ (p.1 ≤ p.2)).val.map
        fun p => α p.1 * α p.2) := by
    have hbij :
        ((Finset.univ.product Finset.univ).filter fun p : Fin n × Fin n => ¬ (p.1 ≤ p.2)) =
        ((Finset.univ.product Finset.univ).filter fun p : Fin n × Fin n => p.1 < p.2).image
          Prod.swap := by
      ext ⟨a, b⟩
      simp only [Finset.mem_image, Finset.mem_filter, not_le, Prod.exists, Prod.swap_prod_mk,
        Prod.mk.injEq]
      exact ⟨fun h => ⟨b, a, ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h.2⟩,
          rfl, rfl⟩,
        fun ⟨x, y, h, hx, hy⟩ => by
          subst hx; subst hy
          exact ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h.2⟩⟩
    rw [hbij, Finset.image_val_of_injOn (fun x _ y _ h => Prod.swap_injective h), Multiset.map_map]
    congr 1; ext ⟨a, b⟩; exact mul_comm (α a) (α b)
  rw [hswap, ← Multiset.map_add, hpart]

theorem localEulerFactor_sym2_mul_ext2_twisted {n : ℕ} (α : Fin n → ℂ) (c : ℂ) (q : ℕ) (s : ℂ) :
    localEulerFactor (twistSpectrum c (sym2Spectrum α)) q s *
      localEulerFactor (twistSpectrum c (ext2Spectrum α)) q s =
    localEulerFactor (twistSpectrum c (rankinSpectrum α α)) q s := by
  rw [← localEulerFactor_add, ← twistSpectrum_add, sym2Spectrum_add_ext2Spectrum]

/-- Uniqueness of `meromorphicOrderAt` across any `IsEulerContinuationAt` and
`HasRightHalfPlaneEulerCont` of the same local factor family at any `s₀ : ℂ`! -/
theorem meromorphicOrderAt_eq_of_eulerCont
    {F : Type*} [Field F] [NumberField F]
    {S : Finset (HeightOneSpectrum (𝓞 F))}
    {factor : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} → ℂ → ℂ}
    {L₁ L₂ : ℂ → ℂ} {s₀ : ℂ}
    (h₁ : IsEulerContinuationAt S factor L₁ s₀)
    (h₂ : HasRightHalfPlaneEulerCont S factor L₂) :
    meromorphicOrderAt L₁ s₀ = meromorphicOrderAt L₂ s₀ := by
  rcases h₁ with ⟨σ₁, U₁, _, hU₁_conn, hs₀_U₁, hhalf₁, hmero₁, heuler₁⟩
  rcases h₂ with ⟨hmero₂, σ₂, heuler₂⟩
  let σ : ℝ := max σ₁ σ₂
  have hsub : {s : ℂ | σ < s.re} ⊆ U₁ :=
    fun s hs => hhalf₁ (lt_of_le_of_lt (le_max_left σ₁ σ₂) hs)
  have hmero₂' : MeromorphicOn L₂ U₁ := fun s _ => hmero₂ s trivial
  exact meromorphicOrderAt_eq_of_eq_on_halfPlane hmero₁ hmero₂' hU₁_conn hs₀_U₁ hsub fun s hs => by
    rw [(heuler₁ s (lt_of_le_of_lt (le_max_left σ₁ σ₂) hs)).2,
        (heuler₂ s (lt_of_le_of_lt (le_max_right σ₁ σ₂) hs)).2]

end P102_1D.Helpers
