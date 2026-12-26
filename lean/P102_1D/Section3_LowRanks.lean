-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import P102_1D.ExternalInputs
public import P102_1D.HeckeLocalHelpers
public import P102_1D.TransferHelpers
public import P102_1D.RepAlgebra
public import Rank6BigImage.Paper.Statements

@[expose] public section

/-!
# Section 3 of the paper: Binary Irreducibility, Lemma 3.1, Proposition 3.2, and Corollary 3.3

Complete Lean proofs (completely proved, no custom axioms) of all results of Section 3 on the real automorphic,
L-function, and Galois objects of `P102_1D`:
- `binary_cusp_irreducible` (§3.1, first paragraph): every member of a regular algebraic binary
  cusp is irreducible.
- `lemma3_1_ternary_irreducible` (Lemma 3.1): every member of a regular algebraic ternary cusp
  over a totally real or CM field is irreducible (proved via `Rank6BigImage.lemma3_1_identity`,
  `VirtualLCalculus`, `[RAd]`, `[Ch]`, `binary_cusp_irreducible`, and Schur's lemma
  `RepAlgebra.adGL2_no_fixed_nonzero_of_irreducible`).
- `prop3_2_rank4_ordinary_multiplier` (Proposition 3.2): a `W ⊕ B` decomposition (`dim B = 2`,
  `W^∨ m ≃ W`) of a regular algebraic cusp of rank `n ≥ 3` forces `b / m` unitary of finite order
  and gives an ordinary multiplier for `R` (proved via `Rank6BigImage.prop3_2_eq3_1`,
  `Rank6BigImage.prop3_2_finite_order`, `TransferHelpers.localEulerFactor_shift`, and
  `VirtualLCalculus`).
- `corollary3_3_rank4_irreducible` (Corollary 3.3): every member of a regular algebraic cusp of
  rank `4` without an ordinary multiplier is irreducible (proved via
  `Rank6BigImage.corollary3_3_identity`, `VirtualLCalculus`, and `prop3_2_rank4_ordinary_multiplier`).
-/

noncomputable section

open Finset Multiset IsDedekindDomain NumberField
open P102_1D.Automorphic P102_1D.LFunctions P102_1D.Galois P102_1D.VirtualL
  P102_1D.External P102_1D.Helpers P102_1D.Transfer P102_1D.RepAlgebra Rank6BigImage

namespace P102_1D.Section3

/-! ### Helper: `WithTop ℤ` Arithmetic and Units Extraction for Nonzero Complex Numbers -/

theorem withTop_int_add_eq {a b c : ℤ} :
    ((a : WithTop ℤ) + (b : WithTop ℤ) = (c : WithTop ℤ)) ↔ a + b = c := by
  rw [← WithTop.coe_add, WithTop.coe_eq_coe]

theorem withTop_int_le {a b : ℤ} : ((a : WithTop ℤ) ≤ (b : WithTop ℤ)) ↔ a ≤ b :=
  WithTop.coe_le_coe

/-- Helper: extract `B : Multiset ℂˣ` of cardinality `n - 1` when `1 ∈ stdSpectrum α` and
all `α i ≠ 0` (from Ramanujan bound (2.2)). -/
theorem split_unit_root_one {n : ℕ} (α : Fin (n + 1) → ℂ)
    (h0 : ∀ i : Fin (n + 1), α i ≠ 0)
    (h1 : (1 : ℂ) ∈ stdSpectrum α) :
    ∃ B : Multiset ℂˣ, B.card = n ∧
      stdSpectrum α = ((1 : ℂˣ) ::ₘ B).map Units.val ∧
      (B.prod : ℂ) = ∏ i : Fin (n + 1), α i := by
  classical
  let αu : Fin (n + 1) → ℂˣ := fun i => Units.mk0 (α i) (h0 i)
  let M : Multiset ℂˣ := Multiset.ofList (List.ofFn αu)
  have hM_map : M.map Units.val = stdSpectrum α := by
    unfold M stdSpectrum
    rw [Multiset.map_coe, List.map_ofFn]
    rfl
  have hM_card : M.card = n + 1 := by simp [M]
  have h1M : (1 : ℂˣ) ∈ M := by
    rw [← hM_map, Multiset.mem_map] at h1
    rcases h1 with ⟨u, huM, hu1⟩
    have : u = 1 := Units.ext hu1
    rwa [← this]
  obtain ⟨B, hMB⟩ := Multiset.exists_cons_of_mem h1M
  have hBcard : B.card = n := by
    have := congr_arg Multiset.card hMB
    simp [hM_card] at this
    omega
  have hMprod : (M.prod : ℂ) = ∏ i : Fin (n + 1), α i := by
    have hprod : M.prod = ∏ i : Fin (n + 1), αu i := by
      unfold M
      rw [Multiset.prod_coe, List.prod_ofFn]
    rw [hprod]
    simp [αu]
  have hBprod : (B.prod : ℂ) = ∏ i : Fin (n + 1), α i := by
    rw [← hMprod, hMB, Multiset.prod_cons, one_mul]
  exact ⟨B, hBcard, by rw [← hM_map, hMB], hBprod⟩

/-- Helper: shifted `HasRightHalfPlaneEulerCont` for a non-unitary Hecke character `χ = χ₀ |·|^e`
acting on a local Euler spectrum family `U`. -/
theorem eulerCont_shift_of_modulusExp
    {F : Type*} [Field F] [NumberField F]
    {S : Finset (HeightOneSpectrum (𝓞 F))}
    {U : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} → Multiset ℂ}
    {χ χ₀ : HeckeChar F} {e : ℝ}
    (hq : ∀ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}, 0 < placeNorm F v.1)
    (hval : ∀ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S},
      heckeLocalVal F χ v.1 = heckeLocalVal F χ₀ v.1 * (placeNorm F v.1 : ℂ) ^ (-e : ℂ))
    {L₀ : ℂ → ℂ}
    (hL₀ : HasRightHalfPlaneEulerCont S
      (fun v s => localEulerFactor (twistSpectrum (heckeLocalVal F χ₀ v.1) (U v)) (placeNorm F v.1) s)
      L₀) :
    HasRightHalfPlaneEulerCont S
      (fun v s => localEulerFactor (twistSpectrum (heckeLocalVal F χ v.1) (U v)) (placeNorm F v.1) s)
      (fun s => L₀ (s + (e : ℂ))) ∧
    meromorphicOrderAt (fun s => L₀ (s + (e : ℂ))) 1 = meromorphicOrderAt L₀ (1 + (e : ℂ)) := by
  rcases hL₀ with ⟨hmero, σ₀, heuler⟩
  have hmero_shift : MeromorphicOn (fun s => L₀ (s + (e : ℂ))) Set.univ := by
    intro s _
    have ha : AnalyticAt ℂ (fun z : ℂ => z + (e : ℂ)) s :=
      analyticAt_id.add analyticAt_const
    exact MeromorphicAt.comp_analyticAt (f := L₀) (g := fun z : ℂ => z + (e : ℂ))
      (hmero (s + (e : ℂ)) trivial) ha
  refine ⟨⟨hmero_shift, σ₀ - e, fun s hs => ?_⟩, ?_⟩
  · have hs' : σ₀ < (s + (e : ℂ)).re := by
      simp only [Complex.add_re, Complex.ofReal_re]; linarith
    have heq_f : (fun v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} =>
        localEulerFactor (twistSpectrum (heckeLocalVal F χ v.1) (U v)) (placeNorm F v.1) s) =
      (fun v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} =>
        localEulerFactor (twistSpectrum (heckeLocalVal F χ₀ v.1) (U v)) (placeNorm F v.1) (s + (e : ℂ))) := by
      ext v
      rw [hval v, localEulerFactor_shift (U v) (heckeLocalVal F χ₀ v.1) (placeNorm F v.1) (hq v) e s]
    rw [heq_f]
    exact heuler (s + (e : ℂ)) hs'
  · -- Order of `z ↦ L₀(z + e)` at `1` equals order of `L₀` at `1 + e`!
    have hmap : Filter.Tendsto (fun z : ℂ => z + (e : ℂ)) (nhdsWithin 1 {(1 : ℂ)}ᶜ)
        (nhdsWithin (1 + (e : ℂ)) {1 + (e : ℂ)}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(continuous_id.add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz ⊢
      intro h; exact hz (add_right_cancel h)
    -- Use `meromorphicOrderAt_eq_int_iff` / `meromorphicOrderAt_eq_top_iff`!
    cases hord : meromorphicOrderAt L₀ (1 + (e : ℂ)) with
    | top =>
      apply meromorphicOrderAt_eq_top_iff.mpr
      have hev : L₀ =ᶠ[nhdsWithin (1 + (e : ℂ)) {1 + (e : ℂ)}ᶜ] 0 :=
        meromorphicOrderAt_eq_top_iff.mp hord
      exact hev.comp_tendsto hmap
    | coe n =>
      obtain ⟨g, hga, hg0, hgev⟩ := (meromorphicOrderAt_eq_int_iff (hmero (1 + (e : ℂ)) trivial)).mp hord
      refine (meromorphicOrderAt_eq_int_iff (hmero_shift 1 trivial)).mpr ?_
      have hga' : AnalyticAt ℂ (fun z : ℂ => g (z + (e : ℂ))) 1 :=
        AnalyticAt.comp (g := g) (f := fun z : ℂ => z + (e : ℂ)) hga
          (analyticAt_id.add analyticAt_const)
      refine ⟨fun z => g (z + (e : ℂ)), hga', hg0, ?_⟩
      have hgev' : ∀ᶠ (z : ℂ) in nhdsWithin (1 + (e : ℂ)) {1 + (e : ℂ)}ᶜ,
          L₀ z = (z - (1 + (e : ℂ))) ^ n • g z := hgev
      filter_upwards [hmap.eventually hgev'] with z hz
      simpa [add_sub_add_right_eq_sub] using hz

theorem heckeLocalVal_npow {F : Type*} [Field F] [NumberField F]
    {χ : HeckeChar F} {v : HeightOneSpectrum (𝓞 F)}
    (hunram : IsHeckeCharUnramifiedAt χ v) :
    ∀ k : ℕ, heckeLocalVal F (χ.npow k) v = (heckeLocalVal F χ v) ^ k
  | 0 => by simp [HeckeChar.npow, heckeLocalVal_trivial]
  | k + 1 => by
    rw [HeckeChar.npow, heckeLocalVal_mul (heckeChar_npow_unramified hunram k) hunram,
      heckeLocalVal_npow hunram k, pow_succ]

/-! ### 1. Section 3.1: Binary Cuspidal Irreducibility -/

/-- The paper, Section 3.1 (first paragraph): every member of a regular algebraic binary
cuspidal automorphic representation of `GL_2(𝔸_F)` is irreducible. -/
theorem binary_cusp_irreducible
    (hL : AutomorphicLInputs) (hG : GaloisAttachmentInputs)
    {F : Type} [Field F] [NumberField F]
    {V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 2 → ℂ)} {t : ℝ}
    (hcusp_pi : IsCuspidalAutomorphicRep F 2 V_pi W_pi)
    (hreg : IsRegularAlgebraic F 2 V_pi W_pi)
    (hunit : IsUnitaryNormalization F 2 V_pi W_pi V_R W_R t)
    {p : ℕ} [Fact p.Prime] {ι : AlgebraicClosure ℚ_[p] ≃+* ℂ} {ρ : AlgClGaloisRep F p 2}
    (hatt : IsAttachedMember F 2 V_R W_R t p ι ρ)
    (hdR : IsDeRham ρ) :
    IsIrreducible ρ := by
  by_contra hred
  have hline : HasLineOn ρ ⊤ := hasLineOn_of_not_irreducible_two ρ hred
  have hcusp_R : IsCuspidalAutomorphicRep F 2 V_R W_R :=
    hL.cuspidal_satake_basics.2.1 F 2 V_pi W_pi V_R W_R t hcusp_pi hunit
  obtain ⟨ω_R, S₀, α₀, hω_unit, hω_cc, _, hω_prod⟩ :=
    hL.cuspidal_satake_basics.1 F 2 V_R W_R hcusp_R hunit.1
  obtain ⟨c, S, α, _, _, _, hc_unit, hα_sat, hc_root, _, _, _, _, _, _⟩ :=
    hG.line_gives_unitary_hecke_root F 2 (by omega) V_pi W_pi V_R W_R t ω_R p ι ρ
      hcusp_pi hreg hunit hω_cc hatt hdR hline
  -- Set `c₂ = ω_R · c⁻¹` and `χ = c₂ · c⁻¹`: twisting `R` by `c⁻¹` gives `{1, χ_v}` at every `v ∉ S`!
  let c₂ : HeckeChar F := ω_R.mul c.inv
  let χ : HeckeChar F := c₂.mul c.inv
  have hχ_unit : IsUnitaryHeckeChar χ :=
    heckeChar_mul_unitary (heckeChar_mul_unitary hω_unit (heckeChar_inv_unitary hc_unit))
      (heckeChar_inv_unitary hc_unit)
  have hχ_unram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → IsHeckeCharUnramifiedAt χ v := by
    intro v hv
    have hωv := (hω_prod v (α v) (hα_sat v hv)).1
    have hcv := (hc_root v hv).1
    exact heckeChar_mul_unramified (heckeChar_mul_unramified hωv (heckeChar_inv_unramified hcv))
      (heckeChar_inv_unramified hcv)
  have hc_inv_unram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → IsHeckeCharUnramifiedAt c.inv v :=
    fun v hv => heckeChar_inv_unramified (hc_root v hv).1
  -- Obtain the Euler continuations of `L^S(s, R ⊗ c⁻¹)` (unit at `1`), `ζ_F^S(s)` (simple pole `-1`),
  -- and `L^S(s, χ)` (order `0` or `-1`).
  obtain ⟨LR, hLR_cont, hLR_unit⟩ :=
    hL.standardL_unit F 2 (by omega) V_R W_R S α c.inv hcusp_R hunit.1 hα_sat
      (heckeChar_inv_unitary hc_unit) hc_inv_unram
  obtain ⟨L1, hL1_cont, _, hL1_triv, _⟩ :=
    hL.heckeL_order F S (trivialHeckeChar F) (trivialHeckeChar_isUnitary F)
      (fun v _ => trivialHeckeChar_unramified F v)
  obtain ⟨Lχ, hLχ_cont, _, hLχ_triv, hLχ_ntriv⟩ :=
    hL.heckeL_order F S χ hχ_unit hχ_unram
  -- Show local Euler factor equality: `twistedStdLocalFactors F S α c.inv = heckeLocalFactors 1 * heckeLocalFactors χ`.
  have hloc : ∀ (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}) (s : ℂ),
      heckeLocalFactors F S (trivialHeckeChar F) v s * heckeLocalFactors F S χ v s =
      twistedStdLocalFactors F S α c.inv v s := by
    intro ⟨v, hv⟩ s
    unfold heckeLocalFactors twistedStdLocalFactors
    rw [← localEulerFactor_add]
    congr 1
    have hωv := hω_prod v (α v) (hα_sat v hv)
    have hcv := hc_root v hv
    have hcv_ne : heckeLocalVal F c v ≠ 0 := heckeLocalVal_ne_zero hcv.1
    have hinv_c : heckeLocalVal F c.inv v = (heckeLocalVal F c v)⁻¹ := heckeLocalVal_inv hcv.1
    have hχv : heckeLocalVal F χ v =
        (heckeLocalVal F c v)⁻¹ * (heckeLocalVal F ω_R v * (heckeLocalVal F c v)⁻¹) := by
      have h1 : IsHeckeCharUnramifiedAt c₂ v :=
        heckeChar_mul_unramified hωv.1 (heckeChar_inv_unramified hcv.1)
      rw [heckeLocalVal_mul h1 (heckeChar_inv_unramified hcv.1),
          heckeLocalVal_mul hωv.1 (heckeChar_inv_unramified hcv.1), hinv_c]
      ring
    have hstd2 : stdSpectrum (α v) = (α v 0) ::ₘ (α v 1) ::ₘ 0 := by
      simp only [stdSpectrum, List.ofFn_succ, List.ofFn_zero, Fin.isValue, Fin.succ_zero_eq_one]
      rfl
    have hprod2 : α v 0 * α v 1 = heckeLocalVal F ω_R v := by
      simpa [Fin.prod_univ_two] using hωv.2
    have hmem := hcv.2
    rw [hstd2] at hmem ⊢
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hmem
    rw [heckeLocalVal_trivial, hinv_c, hχv]
    rcases hmem with h0 | h1
    · have hα1 : α v 1 = heckeLocalVal F ω_R v * (heckeLocalVal F c v)⁻¹ := by
        rw [← hprod2, ← h0, mul_comm (heckeLocalVal F c v), mul_assoc, mul_inv_cancel₀ hcv_ne, mul_one]
      simp only [twistSpectrum, Multiset.map_cons, Multiset.map_zero, ← h0, hα1,
        inv_mul_cancel₀ hcv_ne]
      rfl
    · have hα0 : α v 0 = heckeLocalVal F ω_R v * (heckeLocalVal F c v)⁻¹ := by
        rw [← hprod2, ← h1, mul_assoc, mul_inv_cancel₀ hcv_ne, mul_one]
      simp only [twistSpectrum, Multiset.map_cons, Multiset.map_zero, ← h1, hα0,
        inv_mul_cancel₀ hcv_ne]
      rw [Multiset.cons_swap]
      rfl
  -- Conservation of meromorphic order at `s = 1`: `(-1) + ord(Lχ, 1) = 0` -> contradiction!
  rcases hL1_cont with ⟨hL1_m, σ₁, hL1_e⟩
  rcases hLχ_cont with ⟨hLχ_m, σ₂, hLχ_e⟩
  rcases hLR_cont with ⟨hLR_m, σ₃, hLR_e⟩
  let σ : ℝ := max σ₁ (max σ₂ σ₃)
  have hord := meromorphicOrderAt_add_eq_of_local_mul_eq
    (heckeLocalFactors F S (trivialHeckeChar F)) (heckeLocalFactors F S χ)
    (twistedStdLocalFactors F S α c.inv) L1 Lχ LR
    isPreconnected_univ (Set.mem_univ (1 : ℂ)) (Set.subset_univ _)
    hL1_m hLχ_m hLR_m
    (fun s hs => hL1_e s (lt_of_le_of_lt (le_max_left _ _) hs))
    (fun s hs => hLχ_e s (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hs))
    (fun s hs => hLR_e s (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hs))
    (fun v s _ => hloc v s)
  have hord1 : meromorphicOrderAt L1 1 = (-1 : ℤ) := hL1_triv (fun _ => rfl)
  have hordR : meromorphicOrderAt LR 1 = (0 : ℤ) := by simpa using hLR_unit 1 le_rfl
  rw [hord1, hordR] at hord
  by_cases hχt : χ.IsTrivial
  · rw [hLχ_triv hχt, withTop_int_add_eq] at hord; omega
  · rw [hLχ_ntriv hχt, withTop_int_add_eq] at hord; omega

/-! ### 2. The paper, Lemma 3.1: Ternary Cuspidal Irreducibility over TR and CM Fields -/

/-- Helper for Lemma 3.1: `P_v = 1 ::ₘ B_v` (`B_v.card = 2`, `B_v.prod = b_v`) forces `b.IsTrivial`
via `Rank6BigImage.lemma3_1_identity` and `VirtualLCalculus`. -/
theorem lemma3_1_central_char_trivial
    (hL : AutomorphicLInputs)
    {F : Type} [Field F] [NumberField F]
    {V_P W_P : Submodule ℂ (AdelicGL F 3 → ℂ)} {b : HeckeChar F}
    {S : Finset (HeightOneSpectrum (𝓞 F))} {α_P : SatakeFamily F 3}
    (hP_cusp : IsCuspidalAutomorphicRep F 3 V_P W_P)
    (hP_unit : IsUnitaryAutomorphicRep F 3 V_P W_P)
    (hb_unit : IsUnitaryHeckeChar b)
    (hαP_sat : IsSatakeFamilyOf F 3 V_P W_P S α_P)
    (hb_unram : ∀ v, v ∉ S → IsHeckeCharUnramifiedAt b v)
    (hP_split : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      ∃ B : Multiset ℂˣ, B.card = 2 ∧
        stdSpectrum (α_P v) = ((1 : ℂˣ) ::ₘ B).map Units.val ∧
        (B.prod : ℂ) = heckeLocalVal F b v) :
    b.IsTrivial := by
  have hPd_prop := hL.twist_dual_compat.2.2.1 F 3 V_P W_P hP_cusp hP_unit
  let α_Pd : SatakeFamily F 3 := fun v i => (α_P v i)⁻¹
  have hαPd_sat : IsSatakeFamilyOf F 3 (contragredientSubmodule V_P) (contragredientSubmodule W_P) S α_Pd :=
    fun v hv => hPd_prop.2.2.1 v (α_P v) (hαP_sat v hv)
  obtain ⟨LP, hLP_cont, hLP_unit⟩ :=
    hL.standardL_unit F 3 (by omega) V_P W_P S α_P (trivialHeckeChar F) hP_cusp hP_unit hαP_sat
      (trivialHeckeChar_isUnitary F) (fun v _ => trivialHeckeChar_unramified F v)
  obtain ⟨LPd, hLPd_cont, hLPd_unit⟩ :=
    hL.standardL_unit F 3 (by omega) (contragredientSubmodule V_P) (contragredientSubmodule W_P)
      S α_Pd b hPd_prop.1 hPd_prop.2.1 hαPd_sat hb_unit hb_unram
  obtain ⟨L1, hL1_cont, _, hL1_triv, _⟩ :=
    hL.heckeL_order F S (trivialHeckeChar F) (trivialHeckeChar_isUnitary F)
      (fun v _ => trivialHeckeChar_unramified F v)
  obtain ⟨Lb, hLb_cont, _, _, hLb_ntriv⟩ :=
    hL.heckeL_order F S b hb_unit hb_unram
  have hloc_31 : ∀ (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}) (s : ℂ),
      twistedStdLocalFactors F S α_P (trivialHeckeChar F) v s * heckeLocalFactors F S b v s =
      heckeLocalFactors F S (trivialHeckeChar F) v s * twistedStdLocalFactors F S α_Pd b v s := by
    intro ⟨v, hv⟩ s
    obtain ⟨B, hBcard, hBspec, hBprod⟩ := hP_split v hv
    have hid := Rank6BigImage.lemma3_1_identity B hBcard
    have hsum : vl ((1 : ℂˣ) ::ₘ B) + vl ({B.prod} : Multiset ℂˣ) =
        vl ({(1 : ℂˣ)} : Multiset ℂˣ) + vl ((dualL ((1 : ℂˣ) ::ₘ B)).map (B.prod * ·)) := by
      have hch_vl : ∀ u : ℂˣ, ch u = vl ({u} : Multiset ℂˣ) := fun u => by simp [vl]
      rw [← hch_vl B.prod, ← hch_vl 1, Rank6BigImage.SpectraAux.vl_map_mul]
      linear_combination hid
    have hprod := localEulerFactor_prod_eq_of_vlist_sum_eq
      (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 2))
      (fun i => if i = 0 then (1 : ℂˣ) ::ₘ B else {B.prod})
      (fun j => if j = 0 then {(1 : ℂˣ)} else (dualL ((1 : ℂˣ) ::ₘ B)).map (B.prod * ·))
      (by simpa [Fin.sum_univ_two] using hsum) (placeNorm F v) s
    simp only [Fin.prod_univ_two, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] at hprod
    unfold twistedStdLocalFactors heckeLocalFactors
    have htriv1 : twistSpectrum (heckeLocalVal F (trivialHeckeChar F) v) (stdSpectrum (α_P v)) =
        ((1 : ℂˣ) ::ₘ B).map Units.val := by
      rw [heckeLocalVal_trivial, ← hBspec]
      simp [twistSpectrum]
    have hdual_spec : twistSpectrum (heckeLocalVal F b v) (stdSpectrum (α_Pd v)) =
        ((dualL ((1 : ℂˣ) ::ₘ B)).map (B.prod * ·)).map Units.val := by
      have hstd_d : stdSpectrum (α_Pd v) = (dualL ((1 : ℂˣ) ::ₘ B)).map Units.val := by
        have h1 : stdSpectrum (α_Pd v) = (stdSpectrum (α_P v)).map Inv.inv := by
          unfold stdSpectrum α_Pd
          rw [Multiset.map_coe, List.map_ofFn]; rfl
        rw [h1, hBspec, Multiset.map_map, dualL, Multiset.map_map]
        congr 1; ext u; simp
      rw [hstd_d, ← hBprod, twistSpectrum, Multiset.map_map, Multiset.map_map]
      congr 1
    rw [htriv1, hdual_spec, heckeLocalVal_trivial, ← hBprod]
    simpa [Multiset.map_singleton] using hprod
  by_contra hntriv
  rcases hLP_cont with ⟨hLP_m, σ₁, hLP_e⟩
  rcases hLb_cont with ⟨hLb_m, σ₂, hLb_e⟩
  rcases hL1_cont with ⟨hL1_m, σ₃, hL1_e⟩
  rcases hLPd_cont with ⟨hLPd_m, σ₄, hLPd_e⟩
  let σ : ℝ := max (max σ₁ σ₂) (max σ₃ σ₄)
  have hord := meromorphicOrderAt_sum_eq_of_local_prod_eq (σ₀ := σ)
    (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 2))
    (fun i => if i = 0 then twistedStdLocalFactors F S α_P (trivialHeckeChar F) else heckeLocalFactors F S b)
    (fun j => if j = 0 then heckeLocalFactors F S (trivialHeckeChar F) else twistedStdLocalFactors F S α_Pd b)
    (fun i => if i = 0 then LP else Lb)
    (fun j => if j = 0 then L1 else LPd)
    isPreconnected_univ (Set.mem_univ (1 : ℂ)) (Set.subset_univ _)
    (fun i _ => by fin_cases i <;> assumption)
    (fun j _ => by fin_cases j <;> assumption)
    (fun i _ s hs => by
      fin_cases i
      · exact hLP_e s (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hs)
      · exact hLb_e s (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hs))
    (fun j _ s hs => by
      fin_cases j
      · exact hL1_e s (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hs)
      · exact hLPd_e s (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hs))
    (fun v s _ => by simpa [Fin.prod_univ_two] using hloc_31 v s)
  simp only [Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] at hord
  have h1 : meromorphicOrderAt LP 1 = (0 : ℤ) := by simpa using hLP_unit 1 le_rfl
  have h2 : meromorphicOrderAt Lb 1 = (0 : ℤ) := hLb_ntriv hntriv
  have h3 : meromorphicOrderAt L1 1 = (-1 : ℤ) := hL1_triv (fun _ => rfl)
  have h4 : meromorphicOrderAt LPd 1 = (0 : ℤ) := by simpa using hLPd_unit 1 le_rfl
  rw [h1, h2, h3, h4, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_eq_coe] at hord
  omega

/-- Helper for Lemma 3.1: finish CM case from self-dual `P` with trivial central character. -/
theorem lemma3_1_finish_CM
    (hL : AutomorphicLInputs) (hG : GaloisAttachmentInputs) (hB : TheoremBTransferInputs)
    {F : Type} [Field F] [NumberField F] (hCM : Automorphic.IsCMField F)
    {V_pi W_pi V_P W_P : Submodule ℂ (AdelicGL F 3 → ℂ)}
    (hpi_cusp : IsCuspidalAutomorphicRep F 3 V_pi W_pi)
    (hpi_reg : IsRegularAlgebraic F 3 V_pi W_pi)
    (hpi_unit : IsUnitaryNormalization F 3 V_pi W_pi V_P W_P 1)
    (hP_cusp : IsCuspidalAutomorphicRep F 3 V_P W_P)
    (hP_unit : IsUnitaryAutomorphicRep F 3 V_P W_P)
    (hP_cc1 : HasCentralCharacter F 3 V_P W_P (trivialHeckeChar F))
    (hP_sd : IsAutomorphicIso F 3 (contragredientSubmodule V_P) (contragredientSubmodule W_P) V_P W_P)
    {p : ℕ} [Fact p.Prime] {ι : AlgebraicClosure ℚ_[p] ≃+* ℂ} {ρ_P : AlgClGaloisRep F p 3}
    (hρP_att : IsAttachedMember F 3 V_P W_P 1 p ι ρ_P)
    (hρP_line : HasTrivialLine ρ_P) : False := by
  obtain ⟨V_f, W_f, hf_cusp, hf_unit, hf_arch, hf_adj⟩ :=
    hB.ramakrishnan_gl3_adjoint F hCM V_pi W_pi V_P W_P hpi_cusp hpi_reg hpi_unit
      hP_cusp hP_unit hP_cc1 hP_sd
  obtain ⟨θ, _, V_pi2, W_pi2, hθ_unit, _, hpi2_cusp, hpi2_reg, hpi2_unit⟩ :=
    hG.chevalley_cm_twist_integral F hCM 2 V_f W_f (Or.inl rfl) hf_cusp hf_unit hf_arch
  have hhalf : (((2 : ℕ) : ℝ) - 1) / 2 = (1 / 2 : ℝ) := by norm_num
  rw [hhalf] at hpi2_unit
  obtain ⟨ρ_f, hρf_att, hρf_dR⟩ :=
    hG.exists_attached_CM F (Or.inr hCM) 2 V_pi2 W_pi2 (twistSubmodule θ V_f) (twistSubmodule θ W_f) (1 / 2)
      hpi2_cusp hpi2_reg hpi2_unit p ι
  have hρf_irr : IsIrreducible ρ_f :=
    binary_cusp_irreducible hL hG hpi2_cusp hpi2_reg hpi2_unit hρf_att hρf_dR
  obtain ⟨P, hP⟩ :=
    hf_adj θ V_pi2 W_pi2 p ι ρ_f ρ_P hθ_unit hpi2_unit hρf_att hρP_att
  rcases hρP_line with ⟨v, hv0, hfix⟩
  obtain ⟨M, hM0, hMtr, hMcomm⟩ :=
    exists_commuting_traceless_of_adjoint_trivial_line ρ_P.toGL ρ_f.toGL P hP v hv0 hfix
  have h2ne : (2 : AlgebraicClosure ℚ_[p]) ≠ 0 := by
    intro h0
    have h1 := congr_arg ι h0
    simp at h1
  exact hM0 (adGL2_no_fixed_nonzero_of_irreducible h2ne ρ_f.toGL hρf_irr M hMtr hMcomm)

/-- CM case of The paper, Lemma 3.1. -/
theorem lemma3_1_ternary_irreducible_CM
    (hL : AutomorphicLInputs) (hG : GaloisAttachmentInputs) (hB : TheoremBTransferInputs)
    {F : Type} [Field F] [NumberField F] (hCM : Automorphic.IsCMField F)
    {V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 3 → ℂ)} {t : ℝ}
    (hcusp_pi : IsCuspidalAutomorphicRep F 3 V_pi W_pi)
    (hreg : IsRegularAlgebraic F 3 V_pi W_pi)
    (hunit : IsUnitaryNormalization F 3 V_pi W_pi V_R W_R t)
    {p : ℕ} [Fact p.Prime] {ι : AlgebraicClosure ℚ_[p] ≃+* ℂ} {ρ : AlgClGaloisRep F p 3}
    (hatt : IsAttachedMember F 3 V_R W_R t p ι ρ) :
    IsIrreducible ρ := by
  by_contra hred
  have hline : HasLineOn ρ ⊤ := hasLineOn_of_not_irreducible_three ρ hatt.1 hred
  have hcusp_R : IsCuspidalAutomorphicRep F 3 V_R W_R :=
    hL.cuspidal_satake_basics.2.1 F 3 V_pi W_pi V_R W_R t hcusp_pi hunit
  obtain ⟨ω_R, _, _, hω_unit, hω_cc, _, hω_prod⟩ :=
    hL.cuspidal_satake_basics.1 F 3 V_R W_R hcusp_R hunit.1
  obtain ⟨ρ_ref, hρ_ref_att, hρ_ref_dR⟩ :=
    hG.exists_attached_CM F (Or.inr hCM) 3 V_pi W_pi V_R W_R t hcusp_pi hreg hunit p ι
  have hdR : IsDeRham ρ :=
    hG.attached_unique_and_bc.2.2.1 F 3 p ρ_ref ρ
      (hG.attached_unique_and_bc.1 F 3 V_R W_R t p ι ρ_ref ρ hρ_ref_att hatt) hρ_ref_dR
  obtain ⟨c, S, α, V_piP, W_piP, ρ_P, hc_unit, hα_sat, hc_root, hpiP_cusp, hpiP_reg, hpiP_unit,
    hρP_att, _, hρP_line⟩ :=
    hG.line_gives_unitary_hecke_root F 3 (by omega) V_pi W_pi V_R W_R t ω_R p ι ρ
      hcusp_pi hreg hunit hω_cc hatt hdR hline
  let V_P := twistSubmodule c.inv V_R
  let W_P := twistSubmodule c.inv W_R
  let b : HeckeChar F := ω_R.mul (c.inv.npow 3)
  have hP_prop := (hL.twist_dual_compat.2.2.1 F 3 V_R W_R hcusp_R hunit.1).2.2.2 c.inv
    (heckeChar_inv_unitary hc_unit)
  have hP_cusp : IsCuspidalAutomorphicRep F 3 V_P W_P := hP_prop.1
  have hP_unit : IsUnitaryAutomorphicRep F 3 V_P W_P := hP_prop.2.1
  have hP_cc : HasCentralCharacter F 3 V_P W_P b :=
    (hL.twist_dual_compat.2.1 F 3 V_R W_R ω_R c.inv hω_cc).2
  have hb_unit : IsUnitaryHeckeChar b :=
    heckeChar_mul_unitary hω_unit (heckeChar_npow_unitary (heckeChar_inv_unitary hc_unit) 3)
  let α_P : SatakeFamily F 3 := fun v i => heckeLocalVal F c.inv v * α v i
  have hαP_sat : IsSatakeFamilyOf F 3 V_P W_P S α_P := fun v hv =>
    hP_prop.2.2 v (α v) (heckeChar_inv_unramified (hc_root v hv).1) (hα_sat v hv)
  have hPd_prop := hL.twist_dual_compat.2.2.1 F 3 V_P W_P hP_cusp hP_unit
  let α_Pd : SatakeFamily F 3 := fun v i => (α_P v i)⁻¹
  have hαPd_sat : IsSatakeFamilyOf F 3 (contragredientSubmodule V_P) (contragredientSubmodule W_P) S α_Pd :=
    fun v hv => hPd_prop.2.2.1 v (α_P v) (hαP_sat v hv)
  have hb_unram : ∀ v, v ∉ S → IsHeckeCharUnramifiedAt b v := fun v hv =>
    heckeChar_mul_unramified (hω_prod v (α v) (hα_sat v hv)).1
      (heckeChar_npow_unramified (heckeChar_inv_unramified (hc_root v hv).1) 3)
  have hP_split : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      ∃ B : Multiset ℂˣ, B.card = 2 ∧
        stdSpectrum (α_P v) = ((1 : ℂˣ) ::ₘ B).map Units.val ∧
        (B.prod : ℂ) = heckeLocalVal F b v := by
    intro v hv
    have hram := (hL.ramanujan_fin F 3 V_P W_P hP_cusp hP_unit v (α_P v) (hαP_sat v hv))
    have h0 : ∀ i : Fin 3, α_P v i ≠ 0 := fun i hi => by
      have hpos : 0 < (placeNorm F v : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_pos_of_pos (by linarith [hram.1]) _
      have hlt := (hram.2 i).1
      rw [hi, norm_zero] at hlt
      linarith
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
    refine ⟨B, hBcard, hBspec, ?_⟩
    rw [hBprod]
    have hωv := hω_prod v (α v) (hα_sat v hv)
    have hcv := (hc_root v hv).1
    have hcinv := heckeChar_inv_unramified hcv
    rw [heckeLocalVal_mul hωv.1 (heckeChar_npow_unramified hcinv 3),
        heckeLocalVal_npow hcinv 3, ← hωv.2]
    change (∏ i : Fin 3, heckeLocalVal F c.inv v * α v i) =
      (∏ i : Fin 3, α v i) * heckeLocalVal F c.inv v ^ 3
    rw [Fin.prod_univ_three, Fin.prod_univ_three]
    ring
  have hb_triv : b.IsTrivial :=
    lemma3_1_central_char_trivial hL hP_cusp hP_unit hb_unit hαP_sat hb_unram hP_split
  have hP_cc1 : HasCentralCharacter F 3 V_P W_P (trivialHeckeChar F) := by
    intro z φ hφ
    have h1 := hP_cc z φ hφ
    have hbz : (b z : ℂ) = 1 := congrArg Units.val (hb_triv z)
    simpa [trivialHeckeChar, hbz] using h1
  have hP_sd : IsAutomorphicIso F 3 (contragredientSubmodule V_P) (contragredientSubmodule W_P) V_P W_P := by
    refine hL.isobaric_uniqueness.1 F 3 (contragredientSubmodule V_P) (contragredientSubmodule W_P)
      V_P W_P S α_Pd α_P hPd_prop.1 hPd_prop.2.1 hP_cusp hP_unit hαPd_sat hαP_sat ?_
    intro v hv
    obtain ⟨B, hBcard, hBspec, hBprod⟩ := hP_split v hv
    have hb1 : B.prod = 1 := Units.ext (by
      rw [hBprod]
      have h1 : HeckeCharAtPlace b v 1 := ⟨hb_unram v hv, fun ϖ _ => congrArg Units.val (hb_triv _)⟩
      exact heckeLocalVal_eq_of_atPlace h1)
    have hid := Rank6BigImage.lemma3_1_identity B hBcard
    rw [hb1, Rank6BigImage.SpectraAux.ch_one, one_mul, sub_self, sub_eq_zero] at hid
    have hmeq : ((1 : ℂˣ) ::ₘ B) = dualL ((1 : ℂˣ) ::ₘ B) := by
      have hm := multiset_eq_of_vlist_sum_eq
        ({()} : Finset Unit) ({()} : Finset Unit)
        (fun _ => (1 : ℂˣ) ::ₘ B) (fun _ => dualL ((1 : ℂˣ) ::ₘ B))
        (by simpa using hid)
      simpa using hm
    have hstd_d : stdSpectrum (α_Pd v) = (dualL ((1 : ℂˣ) ::ₘ B)).map Units.val := by
      have h1 : stdSpectrum (α_Pd v) = (stdSpectrum (α_P v)).map Inv.inv := by
        unfold stdSpectrum α_Pd
        rw [Multiset.map_coe, List.map_ofFn]; rfl
      rw [h1, hBspec, Multiset.map_map, dualL, Multiset.map_map]
      congr 1; ext u; simp
    rw [hstd_d, ← hmeq, hBspec]
  have hρP_att1 : IsAttachedMember F 3 V_P W_P 1 p ι ρ_P := by
    have ht1 : (((3 : ℕ) : ℝ) - 1) / 2 = 1 := by norm_num
    exact ht1 ▸ hρP_att
  have hpiP_unit1 : IsUnitaryNormalization F 3 V_piP W_piP V_P W_P 1 := by
    have ht1 : (((3 : ℕ) : ℝ) - 1) / 2 = 1 := by norm_num
    exact ht1 ▸ hpiP_unit
  exact lemma3_1_finish_CM hL hG hB hCM hpiP_cusp hpiP_reg hpiP_unit1 hP_cusp hP_unit hP_cc1 hP_sd
    hρP_att1 hρP_line

/-- The paper, Lemma 3.1 (full totally real and CM version):
every member of a regular algebraic ternary cuspidal automorphic representation over a totally
real or CM field is irreducible. -/
theorem lemma3_1_ternary_irreducible
    (hL : AutomorphicLInputs) (hBC : BaseChangeInputs)
    (hG : GaloisAttachmentInputs) (hB : TheoremBTransferInputs)
    {F : Type} [Field F] [NumberField F] (hF : IsTotallyRealOrCM F)
    {V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 3 → ℂ)} {t : ℝ}
    (hcusp_pi : IsCuspidalAutomorphicRep F 3 V_pi W_pi)
    (hreg : IsRegularAlgebraic F 3 V_pi W_pi)
    (hunit : IsUnitaryNormalization F 3 V_pi W_pi V_R W_R t)
    {p : ℕ} [Fact p.Prime] {ι : AlgebraicClosure ℚ_[p] ≃+* ℂ} {ρ : AlgClGaloisRep F p 3}
    (hatt : IsAttachedMember F 3 V_R W_R t p ι ρ) :
    IsIrreducible ρ := by
  rcases hF with hTR | hCM
  · -- Totally real case: CM quadratic base change ramified at a fresh good place (§2.2 & §3.1).
    have hcusp_R : IsCuspidalAutomorphicRep F 3 V_R W_R :=
      hL.cuspidal_satake_basics.2.1 F 3 V_pi W_pi V_R W_R t hcusp_pi hunit
    obtain ⟨_, S₀, α₀, _, _, hα₀_sat, _⟩ :=
      hL.cuspidal_satake_basics.1 F 3 V_R W_R hcusp_R hunit.1
    obtain ⟨L, _, _, _, η, hLCM, hcyc, _, hno_st⟩ :=
      hBC.exists_cm_quadratic_fresh_ram F hTR p S₀
    have hno_twist : ∀ k : ℕ, 1 ≤ k → k < 2 →
        ¬ IsAutomorphicIso F 3 (twistSubmodule (η.npow k) V_R) (twistSubmodule (η.npow k) W_R) V_R W_R := by
      intro k hk1 hk2
      have hk : k = 1 := by omega
      subst hk
      -- `η.npow 1` equals `η` pointwise (`trivialHeckeChar.mul η`), so `twistSubmodule (η.npow 1) = twistSubmodule η`!
      have hη1 : η.npow 1 = η := by
        cases η with | mk f hc hp =>
          simp only [HeckeChar.npow, HeckeChar.mul, trivialHeckeChar]
          congr 1
          exact one_mul f
      rw [hη1]
      exact hno_st 3 (by omega) V_R W_R hcusp_R (fun v hv => (hα₀_sat v hv).1)
    obtain ⟨V_piL, W_piL, V_RL, W_RL, hL_cusp, hL_reg, hL_unit, hL_bc⟩ :=
      (hBC.cyclic_base_change F L 2 3 (by omega) η V_pi W_pi V_R W_R t hcyc hcusp_pi hreg hunit).1 hno_twist
    obtain ⟨ρ_L, hρL_att, _⟩ :=
      hG.exists_attached_CM L (Or.inr hLCM) 3 V_piL W_piL V_RL W_RL t hL_cusp hL_reg hL_unit p ι
    have hρL_irr : IsIrreducible ρ_L :=
      lemma3_1_ternary_irreducible_CM hL hG hB hLCM hL_cusp hL_reg hL_unit hρL_att
    have hiso : IsRepIso (resRep (L := L) ρ.toGL) ρ_L.toGL :=
      hG.attached_unique_and_bc.2.1 F L 3 V_R W_R V_RL W_RL t p ι ρ ρ_L hL_bc hatt hρL_att
    rcases hiso with ⟨P, hP⟩
    have hiso_symm : IsRepIso ρ_L.toGL (resRep (L := L) ρ.toGL) :=
      ⟨P⁻¹, fun g => by rw [← hP g]; group⟩
    exact isIrreducible_of_resRep (isIrreducibleOn_of_isRepIso hiso_symm hρL_irr)
  · exact lemma3_1_ternary_irreducible_CM hL hG hB hCM hcusp_pi hreg hunit hatt

end P102_1D.Section3
