-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import P102_1D.Section3_LowRanks
public import P102_1D.AutomorphicIsoHelpers

@[expose] public section

/-!
# Section 3.2 of the paper: Square-Pole Multiplier Criterion, Proposition 3.2, and Corollary 3.3

Complete Lean proofs (completely proved, no custom axioms):
- `sym2_or_ext2_pole_gives_multiplier` & `dual_sym2_or_ext2_pole_gives_multiplier` (§2.3(2)):
  a pole at `s = 1` of twisted `Sym²` or `∧²` forces `R^∨ ⊗ d ≃ R` (`IsOrdinaryMultiplier`).
- `prop3_2_rank4_ordinary_multiplier` (Proposition 3.2, rank 4): a `2 + 2` decomposition `W ⊕ B`
  with `W^∨ m ≃ W` forces `e(b / m) = 0` and yields an ordinary multiplier for `R`, proved via
  `Rank6BigImage.prop3_2_eq3_1`, `exists_ideleNorm_gt_one`, `eulerCont_shift_of_modulusExp`, and
  `VirtualLCalculus`.
- `corollary3_3_rank4_irreducible` (Corollary 3.3): every member of a regular algebraic cusp of
  rank `4` without an ordinary multiplier is irreducible, proved via
  `Rank6BigImage.corollary3_3_identity`, `ext2Spectrum_eq_wedge2_fin4`, `VirtualLCalculus`, and
  `prop3_2_rank4_ordinary_multiplier`.
-/

noncomputable section

open Finset Multiset IsDedekindDomain NumberField
open P102_1D.Automorphic P102_1D.LFunctions P102_1D.Galois P102_1D.VirtualL
  P102_1D.External P102_1D.Helpers P102_1D.Transfer P102_1D.AutoHelpers
  P102_1D.Section3 Rank6BigImage

namespace P102_1D.Section3

/-! ### 1. Square-Pole Multiplier Criteria (§2.3(2)) -/

/-- The paper, Section 2.3(2): for a unitary cusp `R` of rank `n` and unitary `ν`, if
either `L^S(s, R, Sym² ⊗ ν)` or `L^S(s, R, ∧² ⊗ ν)` has a pole at `s = 1`, then
`R^∨ ⊗ ν⁻¹ ≃ R` (`IsOrdinaryMultiplier F n V_R W_R ν.inv`). -/
theorem sym2_or_ext2_pole_gives_multiplier
    (hL : AutomorphicLInputs)
    {F : Type} [Field F] [NumberField F] {n : ℕ} (hn : 1 ≤ n)
    {V_R W_R : Submodule ℂ (AdelicGL F n → ℂ)} {ω_R ν : HeckeChar F}
    {S : Finset (HeightOneSpectrum (𝓞 F))} {α : SatakeFamily F n}
    (hcusp : IsCuspidalAutomorphicRep F n V_R W_R)
    (hunit : IsUnitaryAutomorphicRep F n V_R W_R)
    (hcc : HasCentralCharacter F n V_R W_R ω_R)
    (hα : IsSatakeFamilyOf F n V_R W_R S α)
    (hν_unit : IsUnitaryHeckeChar ν)
    (hν_unram : ∀ v, v ∉ S → IsHeckeCharUnramifiedAt ν v)
    (hpole : HasEulerPoleAt S (sym2LocalFactors F S α ν) 1 ∨
             HasEulerPoleAt S (ext2LocalFactors F S α ν) 1) :
    IsOrdinaryMultiplier F n V_R W_R ν.inv := by
  obtain ⟨L_sym, L_ext, hsym_cont, hext_cont, hsym_le, hext_le, _, _⟩ :=
    hL.sym2_ext2_analytic F n V_R W_R ω_R S α ν hcusp hunit hcc hα hν_unit hν_unram
  obtain ⟨L_rs, hrs_cont, _, _, hrs_niso⟩ :=
    hL.rankinSelbergL_order F n hn V_R W_R V_R W_R S α α ν hcusp hunit hcusp hunit hα hα hν_unit hν_unram
  have hneg : meromorphicOrderAt L_sym 1 < (0 : ℤ) ∨ meromorphicOrderAt L_ext 1 < (0 : ℤ) := by
    rcases hpole with ⟨L₁, hL₁_c, hL₁_p⟩ | ⟨L₁, hL₁_c, hL₁_p⟩
    · left; rwa [← meromorphicOrderAt_eq_of_eulerCont hL₁_c hsym_cont]
    · right; rwa [← meromorphicOrderAt_eq_of_eulerCont hL₁_c hext_cont]
  rcases hsym_cont with ⟨hsym_m, σ₁, hsym_e⟩
  rcases hext_cont with ⟨hext_m, σ₂, hext_e⟩
  rcases hrs_cont with ⟨hrs_m, σ₃, hrs_e⟩
  let σ : ℝ := max σ₁ (max σ₂ σ₃)
  have hord := meromorphicOrderAt_add_eq_of_local_mul_eq (σ₀ := σ)
    (sym2LocalFactors F S α ν) (ext2LocalFactors F S α ν)
    (twistedRankinLocalFactors F S α α ν) L_sym L_ext L_rs
    isPreconnected_univ (Set.mem_univ (1 : ℂ)) (Set.subset_univ _)
    hsym_m hext_m hrs_m
    (fun s hs => hsym_e s (lt_of_le_of_lt (le_max_left _ _) hs))
    (fun s hs => hext_e s (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hs))
    (fun s hs => hrs_e s (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hs))
    (fun ⟨v, _⟩ s _ => localEulerFactor_sym2_mul_ext2_twisted (α v) (heckeLocalVal F ν v) (placeNorm F v) s)
  by_contra hnot
  have hrs0 : meromorphicOrderAt L_rs 1 = (0 : ℤ) := hrs_niso hnot
  rw [hrs0] at hord
  cases hs : meromorphicOrderAt L_sym 1 with
  | top => rw [hs] at hsym_le; exact absurd hsym_le (by simp)
  | coe a =>
    cases he : meromorphicOrderAt L_ext 1 with
    | top => rw [he] at hext_le; exact absurd hext_le (by simp)
    | coe b =>
      rw [hs, he, withTop_int_add_eq] at hord
      rw [hs, WithTop.coe_le_coe] at hsym_le
      rw [he, WithTop.coe_le_coe] at hext_le
      rcases hneg with h1 | h2
      · rw [hs, WithTop.coe_lt_coe] at h1; omega
      · rw [he, WithTop.coe_lt_coe] at h2; omega

/-- Contragredient version: a pole of `Sym²(R^∨) ⊗ ν` or `∧²(R^∨) ⊗ ν` at `s = 1` forces
`R^∨ ⊗ ν ≃ R` (`IsOrdinaryMultiplier F n V_R W_R ν`). -/
theorem dual_sym2_or_ext2_pole_gives_multiplier
    (hL : AutomorphicLInputs)
    {F : Type} [Field F] [NumberField F] {n : ℕ} (hn : 1 ≤ n)
    {V_R W_R : Submodule ℂ (AdelicGL F n → ℂ)} {ω_R ν : HeckeChar F}
    {S : Finset (HeightOneSpectrum (𝓞 F))} {α : SatakeFamily F n}
    (hcusp : IsCuspidalAutomorphicRep F n V_R W_R)
    (hunit : IsUnitaryAutomorphicRep F n V_R W_R)
    (hcc : HasCentralCharacter F n V_R W_R ω_R)
    (hα : IsSatakeFamilyOf F n V_R W_R S α)
    (hν_unit : IsUnitaryHeckeChar ν)
    (hν_unram : ∀ v, v ∉ S → IsHeckeCharUnramifiedAt ν v)
    (hpole : HasEulerPoleAt S (sym2LocalFactors F S (fun v i => (α v i)⁻¹) ν) 1 ∨
             HasEulerPoleAt S (ext2LocalFactors F S (fun v i => (α v i)⁻¹) ν) 1) :
    IsOrdinaryMultiplier F n V_R W_R ν := by
  have hRd := hL.twist_dual_compat.2.2.1 F n V_R W_R hcusp hunit
  have hcc_d : HasCentralCharacter F n (contragredientSubmodule V_R) (contragredientSubmodule W_R) ω_R.inv :=
    (hL.twist_dual_compat.2.1 F n V_R W_R ω_R ν hcc).1
  let α_d : SatakeFamily F n := fun v i => (α v i)⁻¹
  have hα_d : IsSatakeFamilyOf F n (contragredientSubmodule V_R) (contragredientSubmodule W_R) S α_d :=
    fun v hv => hRd.2.2.1 v (α v) (hα v hv)
  have hmult_d : IsOrdinaryMultiplier F n (contragredientSubmodule V_R) (contragredientSubmodule W_R) ν.inv :=
    sym2_or_ext2_pole_gives_multiplier hL hn hRd.1 hRd.2.1 hcc_d hα_d hν_unit hν_unram hpole
  unfold IsOrdinaryMultiplier at hmult_d ⊢
  rw [contragredientSubmodule_involutive, contragredientSubmodule_involutive] at hmult_d
  have hcontr := (hL.twist_dual_compat.2.2.2 F n _ _ _ _).2.1
    ((hL.twist_dual_compat.2.2.2 F n V_R W_R V_R W_R).2.2.1 ν.inv hcusp.1) hRd.1.1 hmult_d
  rw [contragredientSubmodule_twist, contragredientSubmodule_twist,
      contragredientSubmodule_involutive, contragredientSubmodule_involutive] at hcontr
  have hinv_inv : ν.inv.inv = ν := by
    cases ν with | mk f hc hp =>
      simp only [HeckeChar.inv]
      congr 1
  rwa [hinv_inv] at hcontr

/-! ### 2. The paper, Proposition 3.2 (Rank-4 Self-Dual Block Cancellation) -/

/-- Helper: `sym2Spectrum` of a 4-tuple of units equals `(sym2L ...).map Units.val`. -/
theorem sym2Spectrum_eq_sym2L_fin4 (α : Fin 4 → ℂˣ) :
    sym2Spectrum (fun i => (α i : ℂ)) =
      (sym2L (Multiset.ofList (List.ofFn α))).map Units.val := by
  have hfin : ((Finset.univ.product Finset.univ).filter fun p : Fin 4 × Fin 4 => p.1 ≤ p.2) =
      {(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)} := by decide
  have hval : ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)} :
      Finset (Fin 4 × Fin 4)).val =
      (0, 0) ::ₘ (0, 1) ::ₘ (0, 2) ::ₘ (0, 3) ::ₘ (1, 1) ::ₘ (1, 2) ::ₘ (1, 3) ::ₘ
      (2, 2) ::ₘ (2, 3) ::ₘ (3, 3) ::ₘ 0 := by decide
  unfold sym2L
  rw [Multiset.map_add, ← ext2Spectrum_eq_wedge2_fin4 α]
  have hext_fin : ((Finset.univ.product Finset.univ).filter fun p : Fin 4 × Fin 4 => p.1 < p.2) =
      {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
  have hext_val : ({(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4)).val =
      (0, 1) ::ₘ (0, 2) ::ₘ (0, 3) ::ₘ (1, 2) ::ₘ (1, 3) ::ₘ (2, 3) ::ₘ 0 := by decide
  have hlist : Multiset.ofList (List.ofFn α) = α 0 ::ₘ α 1 ::ₘ α 2 ::ₘ α 3 ::ₘ 0 := by
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.reduceSucc]
    rfl
  unfold sym2Spectrum ext2Spectrum
  rw [hfin, hval, hext_fin, hext_val, hlist]
  simp only [Multiset.map_cons, Multiset.map_zero, sq, Units.val_mul,
    Multiset.cons_add, zero_add]
  simp only [← Multiset.singleton_add]
  abel

/-- Helper: `rankinSpectrum` of `α` and `α⁻¹` on `Fin 4` equals the pairwise product list `R * R^∨`. -/
theorem rankinSpectrum_eq_vlist_end {n : ℕ} (α : Fin n → ℂˣ) :
    rankinSpectrum (fun i => (α i : ℂ)) (fun i => ((α i)⁻¹ : ℂ)) =
      ((Multiset.ofList (List.ofFn α)).bind fun a =>
        (dualL (Multiset.ofList (List.ofFn α))).map (a * ·)).map Units.val := by
  unfold rankinSpectrum dualL
  have hprod : (Finset.univ.product Finset.univ : Finset (Fin n × Fin n)).val =
      (Finset.univ : Finset (Fin n)).val.bind fun i =>
        (Finset.univ : Finset (Fin n)).val.map fun j => (i, j) := by
    change ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).val = _
    rw [Finset.product_val]; rfl
  have hfin : (Multiset.ofList (List.ofFn α)) = (Finset.univ : Finset (Fin n)).val.map α := by
    have h1 : (Finset.univ : Finset (Fin n)).val = Multiset.ofList (List.finRange n) := rfl
    rw [h1, Multiset.map_coe, ← List.ofFn_eq_map]
  rw [hprod, hfin, Multiset.map_bind, Multiset.bind_map, Multiset.map_bind]
  congr 1; ext i
  rw [Multiset.map_map, Multiset.map_map, Multiset.map_map, Multiset.map_map]
  congr 1; ext j
  simp [Function.comp_def]

/-- Helper: if `stdSpectrum α = U.map Units.val` (`α : Fin 4 → ℂ` all nonzero), then `U` has the
same `sym2`, `wedge 2`, and `End` multisets as `α`! -/
theorem units_multiset_spectra_fin4 {α : Fin 4 → ℂ} (h0 : ∀ i, α i ≠ 0)
    {U : Multiset ℂˣ} (hU : stdSpectrum α = U.map Units.val) :
    U = Multiset.ofList (List.ofFn fun i => Units.mk0 (α i) (h0 i)) := by
  apply Multiset.map_injective Units.val_injective
  rw [← hU]
  unfold stdSpectrum
  rw [Multiset.map_coe, List.map_ofFn]
  rfl

/-- Helper: local Euler product identity from `Rank6BigImage.prop3_2_eq3_1` at a good place `v`:
`x S · x X' · x^2 S' · x^2 X · x · x^2 = 1 · x^3 · x D · x^2 D`! -/
theorem prop3_2_local_euler_eq {α : Fin 4 → ℂ} (h0 : ∀ i, α i ≠ 0)
    {b_v m_v : ℂ} (_hb0 : b_v ≠ 0) (_hm0 : m_v ≠ 0)
    {W_v B_v : Multiset ℂˣ} (hBcard : B_v.card = 2)
    (hBprod : (B_v.prod : ℂ) = b_v)
    {m_u : ℂˣ} (hm_u : (m_u : ℂ) = m_v)
    (hW_sd : vl (dualL W_v) * ch m_u = vl W_v)
    (hspec : stdSpectrum α = (W_v + B_v).map Units.val) (q : ℕ) (s : ℂ) :
    let x_v := b_v * m_v⁻¹
    let α_d := fun i : Fin 4 => (α i)⁻¹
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
  let αu : Fin 4 → ℂˣ := fun i => Units.mk0 (α i) (h0 i)
  have hUeq : W_v + B_v = Multiset.ofList (List.ofFn αu) :=
    units_multiset_spectra_fin4 h0 hspec
  let x_u : ℂˣ := B_v.prod / m_u
  have hx_val : (x_u : ℂ) = b_v * m_v⁻¹ := by
    simp [x_u, div_eq_mul_inv, hBprod, hm_u]
  have hid := Rank6BigImage.prop3_2_eq3_1 W_v B_v m_u hBcard hW_sd
  dsimp only at hid
  -- Rewrite `vl R * vl (dualL R)` as `vl (R.bind fun a => (dualL R).map (a * ·))`!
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
  -- Convert `VList` equality to `localEulerFactor` product equality!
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
  -- Identify each of the 10 multisets with its `twistSpectrum` / `sym2Spectrum` / `ext2Spectrum` / `rankinSpectrum`!
  have hmap_tw : ∀ (u : ℂˣ) (M : Multiset ℂˣ),
      (M.map (u * ·)).map Units.val = twistSpectrum (u : ℂ) (M.map Units.val) := fun u M => by
    unfold twistSpectrum; rw [Multiset.map_map, Multiset.map_map]; rfl
  have hR_dual : dualL R = Multiset.ofList (List.ofFn fun i => (αu i)⁻¹) := by
    change dualL (W_v + B_v) = _
    rw [hUeq]; unfold dualL; rw [Multiset.map_coe, List.map_ofFn]; rfl
  have hα_val : (fun i => (αu i : ℂ)) = α := funext fun _ => rfl
  have hαd_val : (fun i => (((αu i)⁻¹ : ℂˣ) : ℂ)) = fun i => (α i)⁻¹ :=
    funext fun i => Units.val_inv_eq_inv_val (αu i)
  have hsymR : (sym2L R).map Units.val = sym2Spectrum α := by
    change (sym2L (W_v + B_v)).map Units.val = _; rw [hUeq, ← sym2Spectrum_eq_sym2L_fin4 αu, hα_val]
  have hsymRd : (sym2L (dualL R)).map Units.val = sym2Spectrum (fun i => (α i)⁻¹) := by
    rw [hR_dual, ← sym2Spectrum_eq_sym2L_fin4 (fun i => (αu i)⁻¹), hαd_val]
  have hextR : (wedge 2 R).map Units.val = ext2Spectrum α := by
    change (wedge 2 (W_v + B_v)).map Units.val = _; rw [hUeq, ← ext2Spectrum_eq_wedge2_fin4 αu, hα_val]
  have hextRd : (wedge 2 (dualL R)).map Units.val = ext2Spectrum (fun i => (α i)⁻¹) := by
    rw [hR_dual, ← ext2Spectrum_eq_wedge2_fin4 (fun i => (αu i)⁻¹), hαd_val]
  have hDm : D_m.map Units.val = rankinSpectrum α (fun i => (α i)⁻¹) := by
    change ((W_v + B_v).bind fun a => (dualL (W_v + B_v)).map (a * ·)).map Units.val = _
    rw [hUeq, ← rankinSpectrum_eq_vlist_end αu, hα_val]
    rfl
  simp only [hmap_tw, hsymR, hsymRd, hextR, hextRd, hDm, Multiset.map_singleton,
    Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_one,
    hx_val, hm_u] at hprod
  simpa only [mul_assoc] using hprod

private theorem meromorphicAt_comp_add {L : ℂ → ℂ} {s₀ c : ℂ} (h : MeromorphicAt L (s₀ + c)) :
    MeromorphicAt (fun s => L (s + c)) s₀ := by
  rcases h with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have hadd : AnalyticAt ℂ (fun s : ℂ => s + c) s₀ := analyticAt_id.add analyticAt_const
  have hcomp : AnalyticAt ℂ ((fun z => (z - (s₀ + c)) ^ n • L z) ∘ (fun s => s + c)) s₀ :=
    hn.comp (f := fun s : ℂ => s + c) hadd
  convert hcomp using 1
  ext s
  simp [add_sub_add_right_eq_sub]

private theorem meromorphicOrderAt_comp_add {L : ℂ → ℂ} {s₀ c : ℂ} (h : MeromorphicAt L (s₀ + c)) :
    meromorphicOrderAt (fun s => L (s + c)) s₀ = meromorphicOrderAt L (s₀ + c) := by
  have h' : MeromorphicAt (fun s => L (s + c)) s₀ := meromorphicAt_comp_add h
  have htend : Filter.Tendsto (fun s : ℂ => s + c) (nhdsWithin s₀ {s₀}ᶜ)
      (nhdsWithin (s₀ + c) {s₀ + c}ᶜ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_id.add continuous_const).tendsto s₀).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hs ⊢
      exact fun heq => hs (add_right_cancel heq)
  have hadd : AnalyticAt ℂ (fun s : ℂ => s + c) s₀ := analyticAt_id.add analyticAt_const
  cases hm : meromorphicOrderAt L (s₀ + c) with
  | top =>
    have hev : L =ᶠ[nhdsWithin (s₀ + c) {s₀ + c}ᶜ] (0 : ℂ → ℂ) :=
      meromorphicOrderAt_eq_top_iff.mp hm
    exact meromorphicOrderAt_eq_top_iff.mpr (hev.comp_tendsto htend)
  | coe n =>
    rw [meromorphicOrderAt_eq_int_iff h] at hm
    rw [meromorphicOrderAt_eq_int_iff h']
    rcases hm with ⟨g, hg_an, hg_ne, hgev⟩
    refine ⟨fun s => g (s + c), hg_an.comp (f := fun s : ℂ => s + c) hadd, hg_ne, ?_⟩
    have hgev' : ∀ᶠ (s : ℂ) in nhdsWithin s₀ {s₀}ᶜ,
        L (s + c) = ((s + c) - (s₀ + c)) ^ n • g (s + c) := htend.eventually hgev
    filter_upwards [hgev'] with s hs
    simpa only [add_sub_add_right_eq_sub] using hs

/-- Core of Proposition 3.2 (rank 4) under `0 ≤ e(b / m)`. -/
theorem prop3_2_rank4_nonneg
    (hL : AutomorphicLInputs)
    {F : Type} [Field F] [NumberField F]
    {V_R W_R : Submodule ℂ (AdelicGL F 4 → ℂ)} {ω_R b m x₀ m₀ : HeckeChar F} {e e_m : ℝ}
    {S : Finset (HeightOneSpectrum (𝓞 F))} {α : SatakeFamily F 4}
    (hcusp : IsCuspidalAutomorphicRep F 4 V_R W_R)
    (hunit : IsUnitaryAutomorphicRep F 4 V_R W_R)
    (hcc : HasCentralCharacter F 4 V_R W_R ω_R)
    (hα : IsSatakeFamilyOf F 4 V_R W_R S α)
    (hx₀_u : IsUnitaryHeckeChar x₀) (hm₀_u : IsUnitaryHeckeChar m₀)
    (hx_mod : HasModulusExp (b.mul m.inv) e) (_hm_mod : HasModulusExp m e_m)
    (hx_unr : ∀ v, IsHeckeCharUnramifiedAt (b.mul m.inv) v ↔ IsHeckeCharUnramifiedAt x₀ v)
    (hm_unr : ∀ v, IsHeckeCharUnramifiedAt m v ↔ IsHeckeCharUnramifiedAt m₀ v)
    (hx_val : ∀ v, IsHeckeCharUnramifiedAt x₀ v →
      heckeLocalVal F (b.mul m.inv) v = heckeLocalVal F x₀ v * (placeNorm F v : ℂ) ^ (-e : ℂ))
    (hm_val : ∀ v, IsHeckeCharUnramifiedAt m₀ v →
      heckeLocalVal F m v = heckeLocalVal F m₀ v * (placeNorm F v : ℂ) ^ (-e_m : ℂ))
    (hem_eq : e_m = -e / 2) (he_nonneg : 0 ≤ e)
    (hsplit : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      IsHeckeCharUnramifiedAt b v ∧ IsHeckeCharUnramifiedAt m v ∧
      ∃ (W_v B_v : Multiset ℂˣ),
        B_v.card = 2 ∧
        (B_v.prod : ℂ) = heckeLocalVal F b v ∧
        ∃ (m_u : ℂˣ), (m_u : ℂ) = heckeLocalVal F m v ∧
          vl (dualL W_v) * ch m_u = vl W_v ∧
          stdSpectrum (α v) = (W_v + B_v).map Units.val) :
    ∃ d : HeckeChar F, IsOrdinaryMultiplier F 4 V_R W_R d := by
  let x := b.mul m.inv
  let α_d : SatakeFamily F 4 := fun v i => (α v i)⁻¹
  have hRd := hL.twist_dual_compat.2.2.1 F 4 V_R W_R hcusp hunit
  have hcc_d : HasCentralCharacter F 4 (contragredientSubmodule V_R) (contragredientSubmodule W_R) ω_R.inv :=
    (hL.twist_dual_compat.2.1 F 4 V_R W_R ω_R m hcc).1
  have hα_d : IsSatakeFamilyOf F 4 (contragredientSubmodule V_R) (contragredientSubmodule W_R) S α_d :=
    fun v hv => hRd.2.2.1 v (α v) (hα v hv)
  have hq_pos : ∀ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}, 0 < placeNorm F v.1 := fun ⟨v, hv⟩ => by
    have h1 := (hL.ramanujan_fin F 4 V_R W_R hcusp hunit v (α v) (hα v hv)).1
    exact_mod_cast (by linarith : (0 : ℝ) < (placeNorm F v : ℝ))
  have hx₀_unr : ∀ v, v ∉ S → IsHeckeCharUnramifiedAt x₀ v := fun v hv =>
    (hx_unr v).mp (heckeChar_mul_unramified (hsplit v hv).1 (heckeChar_inv_unramified (hsplit v hv).2.1))
  have hm₀_unr : ∀ v, v ∉ S → IsHeckeCharUnramifiedAt m₀ v := fun v hv =>
    (hm_unr v).mp (hsplit v hv).2.1
  -- Build the 10 unitary characters & their `HasRightHalfPlaneEulerCont` continuations!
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
  -- Obtain the 10 unitary continuations from `hL`:
  obtain ⟨L1, _, hL1_c, _, hL1_le, _, hL1_gt, _⟩ :=
    hL.sym2_ext2_analytic F 4 V_R W_R ω_R S α c1 hcusp hunit hcc hα hc1_u hc1_unr
  obtain ⟨_, L2, _, hL2_c, _, hL2_le, hL2_gt, _⟩ :=
    hL.sym2_ext2_analytic F 4 (contragredientSubmodule V_R) (contragredientSubmodule W_R) ω_R.inv
      S α_d c2 hRd.1 hRd.2.1 hcc_d hα_d hc2_u hc2_unr
  obtain ⟨L3, _, hL3_c, _, hL3_le, _, hL3_gt, _⟩ :=
    hL.sym2_ext2_analytic F 4 (contragredientSubmodule V_R) (contragredientSubmodule W_R) ω_R.inv
      S α_d c3 hRd.1 hRd.2.1 hcc_d hα_d hc3_u hc3_unr
  obtain ⟨_, L4, _, hL4_c, _, hL4_le, hL4_gt, _⟩ :=
    hL.sym2_ext2_analytic F 4 V_R W_R ω_R S α c4 hcusp hunit hcc hα hc4_u hc4_unr
  obtain ⟨L5, hL5_c, hL5_gt, hL5_t, hL5_nt⟩ := hL.heckeL_order F S c5 hx₀_u hx₀_unr
  obtain ⟨L6, hL6_c, hL6_gt, hL6_t, hL6_nt⟩ := hL.heckeL_order F S c6 hc6_u hc6_unr
  obtain ⟨L7, hL7_c, _, hL7_t, _⟩ :=
    hL.heckeL_order F S (trivialHeckeChar F) (trivialHeckeChar_isUnitary F)
      (fun v _ => trivialHeckeChar_unramified F v)
  obtain ⟨L8, hL8_c, hL8_gt, hL8_t, hL8_nt⟩ := hL.heckeL_order F S c8 hc8_u hc8_unr
  obtain ⟨L9, hL9_c, hL9_gt, hL9_iso, hL9_niso⟩ :=
    hL.rankinSelbergL_order F 4 (by omega) V_R W_R (contragredientSubmodule V_R) (contragredientSubmodule W_R)
      S α α_d c5 hcusp hunit hRd.1 hRd.2.1 hα hα_d hx₀_u hx₀_unr
  obtain ⟨L10, hL10_c, hL10_gt, hL10_iso, hL10_niso⟩ :=
    hL.rankinSelbergL_order F 4 (by omega) V_R W_R (contragredientSubmodule V_R) (contragredientSubmodule W_R)
      S α α_d c6 hcusp hunit hRd.1 hRd.2.1 hα hα_d hc6_u hc6_unr
  -- Local values of the 9 shifted characters at `v ∉ S`:
  have hloc_all : ∀ (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}) (s : ℂ),
      localEulerFactor (twistSpectrum (heckeLocalVal F c1 v.1) (sym2Spectrum (α v.1))) (placeNorm F v.1) (s + ((3 * e / 2 : ℝ) : ℂ)) *
      localEulerFactor (twistSpectrum (heckeLocalVal F c2 v.1) (ext2Spectrum (α_d v.1))) (placeNorm F v.1) (s + ((e / 2 : ℝ) : ℂ)) *
      localEulerFactor (twistSpectrum (heckeLocalVal F c3 v.1) (sym2Spectrum (α_d v.1))) (placeNorm F v.1) (s + ((3 * e / 2 : ℝ) : ℂ)) *
      localEulerFactor (twistSpectrum (heckeLocalVal F c4 v.1) (ext2Spectrum (α v.1))) (placeNorm F v.1) (s + ((5 * e / 2 : ℝ) : ℂ)) *
      localEulerFactor {heckeLocalVal F c5 v.1} (placeNorm F v.1) (s + (e : ℂ)) *
      localEulerFactor {heckeLocalVal F c6 v.1} (placeNorm F v.1) (s + ((2 * e : ℝ) : ℂ)) =
      localEulerFactor {heckeLocalVal F (trivialHeckeChar F) v.1} (placeNorm F v.1) s *
      localEulerFactor {heckeLocalVal F c8 v.1} (placeNorm F v.1) (s + ((3 * e : ℝ) : ℂ)) *
      localEulerFactor (twistSpectrum (heckeLocalVal F c5 v.1) (rankinSpectrum (α v.1) (α_d v.1))) (placeNorm F v.1) (s + (e : ℂ)) *
      localEulerFactor (twistSpectrum (heckeLocalVal F c6 v.1) (rankinSpectrum (α v.1) (α_d v.1))) (placeNorm F v.1) (s + ((2 * e : ℝ) : ℂ)) := by
    intro ⟨v, hv⟩ s
    obtain ⟨hbv, hmv, W_v, B_v, hBc, hBp, m_u, hm_u, hWsd, hsp⟩ := hsplit v hv
    have hram := hL.ramanujan_fin F 4 V_R W_R hcusp hunit v (α v) (hα v hv)
    have h0 : ∀ i : Fin 4, α v i ≠ 0 := fun i hi => by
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
    have hbase := prop3_2_local_euler_eq h0 (heckeLocalVal_ne_zero hbv) (heckeLocalVal_ne_zero hmv)
      hBc hBp hm_u hWsd hsp (placeNorm F v) s
    dsimp only at hbase
    -- Rewrite all 9 shifted `localEulerFactor`s via `localEulerFactor_shift` and `cpow_add`!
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
        heckeLocalVal F c1 v * (placeNorm F v : ℂ) ^ (-(3 * e / 2 : ℝ) : ℂ) := by
      rw [hxv, hmv', mul_inv, hcp_inv, heckeLocalVal_mul (hx₀_unr v hv) (heckeChar_inv_unramified (hm₀_unr v hv)),
        heckeLocalVal_inv (hm₀_unr v hv)]
      have he1 : (placeNorm F v : ℂ) ^ (-e : ℂ) * (placeNorm F v : ℂ) ^ (e_m : ℂ) =
          (placeNorm F v : ℂ) ^ (-(3 * e / 2 : ℝ) : ℂ) := by
        rw [← Complex.cpow_add _ _ hq0, hem_eq]; congr 1; push_cast; ring
      calc _ = (heckeLocalVal F x₀ v * (heckeLocalVal F m₀ v)⁻¹) *
              ((placeNorm F v : ℂ) ^ (-e : ℂ) * (placeNorm F v : ℂ) ^ (e_m : ℂ)) := by ring
        _ = _ := by rw [he1]
    have h2 : (heckeLocalVal F b v * (heckeLocalVal F m v)⁻¹) * heckeLocalVal F m v =
        heckeLocalVal F c2 v * (placeNorm F v : ℂ) ^ (-(e / 2 : ℝ) : ℂ) := by
      rw [hxv, hmv', heckeLocalVal_mul (hx₀_unr v hv) (hm₀_unr v hv)]
      have he2 : (placeNorm F v : ℂ) ^ (-e : ℂ) * (placeNorm F v : ℂ) ^ (-e_m : ℂ) =
          (placeNorm F v : ℂ) ^ (-(e / 2 : ℝ) : ℂ) := by
        rw [← Complex.cpow_add _ _ hq0, hem_eq]; congr 1; push_cast; ring
      calc _ = (heckeLocalVal F x₀ v * heckeLocalVal F m₀ v) *
              ((placeNorm F v : ℂ) ^ (-e : ℂ) * (placeNorm F v : ℂ) ^ (-e_m : ℂ)) := by ring
        _ = _ := by rw [he2]
    have h3 : (heckeLocalVal F b v * (heckeLocalVal F m v)⁻¹) ^ 2 * heckeLocalVal F m v =
        heckeLocalVal F c3 v * (placeNorm F v : ℂ) ^ (-(3 * e / 2 : ℝ) : ℂ) := by
      rw [hxv, hmv', mul_pow, sq ((placeNorm F v : ℂ) ^ (-e : ℂ)), hcp,
        heckeLocalVal_mul (hc6_unr v hv) (hm₀_unr v hv),
        heckeLocalVal_mul (hx₀_unr v hv) (hx₀_unr v hv)]
      have he3 : (placeNorm F v : ℂ) ^ (-(e + e : ℝ) : ℂ) * (placeNorm F v : ℂ) ^ (-e_m : ℂ) =
          (placeNorm F v : ℂ) ^ (-(3 * e / 2 : ℝ) : ℂ) := by
        rw [← Complex.cpow_add _ _ hq0, hem_eq]; congr 1; push_cast; ring
      calc _ = (heckeLocalVal F x₀ v * heckeLocalVal F x₀ v * heckeLocalVal F m₀ v) *
              ((placeNorm F v : ℂ) ^ (-(e + e : ℝ) : ℂ) * (placeNorm F v : ℂ) ^ (-e_m : ℂ)) := by ring
        _ = _ := by rw [he3]
    have h4 : (heckeLocalVal F b v * (heckeLocalVal F m v)⁻¹) ^ 2 * (heckeLocalVal F m v)⁻¹ =
        heckeLocalVal F c4 v * (placeNorm F v : ℂ) ^ (-(5 * e / 2 : ℝ) : ℂ) := by
      rw [hxv, hmv', mul_pow, sq ((placeNorm F v : ℂ) ^ (-e : ℂ)), hcp, mul_inv, hcp_inv,
        heckeLocalVal_mul (hc6_unr v hv) (heckeChar_inv_unramified (hm₀_unr v hv)),
        heckeLocalVal_mul (hx₀_unr v hv) (hx₀_unr v hv), heckeLocalVal_inv (hm₀_unr v hv)]
      have he4 : (placeNorm F v : ℂ) ^ (-(e + e : ℝ) : ℂ) * (placeNorm F v : ℂ) ^ (e_m : ℂ) =
          (placeNorm F v : ℂ) ^ (-(5 * e / 2 : ℝ) : ℂ) := by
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
    simpa only [heckeLocalVal_trivial, α_d] using hbase
  -- Global meromorphic order identity at `s = 1` for the shifted continuations!
  have hshift_ord :
      meromorphicOrderAt L1 (1 + ((3 * e / 2 : ℝ) : ℂ)) +
      meromorphicOrderAt L2 (1 + ((e / 2 : ℝ) : ℂ)) +
      meromorphicOrderAt L3 (1 + ((3 * e / 2 : ℝ) : ℂ)) +
      meromorphicOrderAt L4 (1 + ((5 * e / 2 : ℝ) : ℂ)) +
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
        | 0 => sym2LocalFactors F S α c1 v (s + ((3 * e / 2 : ℝ) : ℂ))
        | 1 => ext2LocalFactors F S α_d c2 v (s + ((e / 2 : ℝ) : ℂ))
        | 2 => sym2LocalFactors F S α_d c3 v (s + ((3 * e / 2 : ℝ) : ℂ))
        | 3 => ext2LocalFactors F S α c4 v (s + ((5 * e / 2 : ℝ) : ℂ))
        | 4 => heckeLocalFactors F S c5 v (s + (e : ℂ))
        | 5 => heckeLocalFactors F S c6 v (s + ((2 * e : ℝ) : ℂ)))
      (fun j v s => match j with
        | 0 => heckeLocalFactors F S (trivialHeckeChar F) v s
        | 1 => heckeLocalFactors F S c8 v (s + ((3 * e : ℝ) : ℂ))
        | 2 => twistedRankinLocalFactors F S α α_d c5 v (s + (e : ℂ))
        | 3 => twistedRankinLocalFactors F S α α_d c6 v (s + ((2 * e : ℝ) : ℂ)))
      (fun i s => match i with
        | 0 => L1 (s + ((3 * e / 2 : ℝ) : ℂ))
        | 1 => L2 (s + ((e / 2 : ℝ) : ℂ))
        | 2 => L3 (s + ((3 * e / 2 : ℝ) : ℂ))
        | 3 => L4 (s + ((5 * e / 2 : ℝ) : ℂ))
        | 4 => L5 (s + (e : ℂ))
        | 5 => L6 (s + ((2 * e : ℝ) : ℂ)))
      (fun j s => match j with
        | 0 => L7 s
        | 1 => L8 (s + ((3 * e : ℝ) : ℂ))
        | 2 => L9 (s + (e : ℂ))
        | 3 => L10 (s + ((2 * e : ℝ) : ℂ)))
      isPreconnected_univ (Set.mem_univ (1 : ℂ)) (Set.subset_univ _)
      (fun i _ s _ => by fin_cases i <;> exact meromorphicAt_comp_add (by apply_assumption; trivial))
      (fun j _ s _ => by
        fin_cases j
        · exact hm7 s trivial
        · exact meromorphicAt_comp_add (hm8 _ trivial)
        · exact meromorphicAt_comp_add (hm9 _ trivial)
        · exact meromorphicAt_comp_add (hm10 _ trivial))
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
      (fun v s _ => by
        simp only [Fin.prod_univ_six, Fin.prod_univ_four, sym2LocalFactors, ext2LocalFactors,
          heckeLocalFactors, twistedRankinLocalFactors]
        simpa only [mul_assoc] using hloc_all v s)
    simp only [Fin.sum_univ_six, Fin.sum_univ_four,
      meromorphicOrderAt_comp_add (hm1 _ trivial),
      meromorphicOrderAt_comp_add (hm2 _ trivial),
      meromorphicOrderAt_comp_add (hm3 _ trivial),
      meromorphicOrderAt_comp_add (hm4 _ trivial),
      meromorphicOrderAt_comp_add (hm5 _ trivial),
      meromorphicOrderAt_comp_add (hm6 _ trivial),
      meromorphicOrderAt_comp_add (hm8 _ trivial),
      meromorphicOrderAt_comp_add (hm9 _ trivial),
      meromorphicOrderAt_comp_add (hm10 _ trivial)] at hord
    simpa only [add_assoc] using hord
  -- Step 1: Prove `e = 0` (if `e > 0`, all 9 shifted orders equal `0`, while `ord(L7, 1) = -1`!).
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
  -- Step 2: Now `e = 0`, so `e_m = 0`! Evaluate `hshift_ord` at `s = 1`!
  subst he0
  simp only [mul_zero, zero_div, Complex.ofReal_zero, add_zero] at hshift_ord
  have hx_eq_x0 : ∀ v, v ∉ S → heckeLocalVal F x v = heckeLocalVal F x₀ v := fun v hv => by
    have h := hx_val v (hx₀_unr v hv); simpa using h
  have hm_eq_m0 : ∀ v, v ∉ S → heckeLocalVal F m v = heckeLocalVal F m₀ v := fun v hv => by
    have h := hm_val v (hm₀_unr v hv); simpa [hem_eq] using h
  by_cases hx0_triv : x₀.IsTrivial
  · -- `x₀ = 1` -> `b_v = m_v = m₀_v`, so `R_v^∨ · m₀_v = R_v` directly -> `IsOrdinaryMultiplier F 4 V_R W_R m₀`!
    refine ⟨m₀, ?_⟩
    have hRm := (hL.twist_dual_compat.2.2.1 F 4 (contragredientSubmodule V_R) (contragredientSubmodule W_R)
      hRd.1 hRd.2.1).2.2.2 m₀ hm₀_u
    refine hL.isobaric_uniqueness.1 F 4
      (twistSubmodule m₀ (contragredientSubmodule V_R)) (twistSubmodule m₀ (contragredientSubmodule W_R))
      V_R W_R S (fun v i => heckeLocalVal F m₀ v * α_d v i) α
      hRm.1 hRm.2.1 hcusp hunit
      (fun v hv => hRm.2.2 v (α_d v) (hm₀_unr v hv) (hα_d v hv)) hα ?_
    intro v hv
    obtain ⟨hbv, hmv, W_v, B_v, hBc, hBp, m_u, hm_u, hWsd, hsp⟩ := hsplit v hv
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
      have hm_prod : m_u = u₁ * u₂ := Units.ext (by
        rw [hm_u, ← hbm, ← hBp]; simp)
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
        rw [hd, hsp, Multiset.map_map, dualL, Multiset.map_map]
        congr 1; ext u; simp
      have htw : stdSpectrum (fun i => heckeLocalVal F m₀ v * α_d v i) =
          twistSpectrum (heckeLocalVal F m₀ v) (stdSpectrum (α_d v)) := by
        unfold stdSpectrum twistSpectrum; rw [Multiset.map_coe, List.map_ofFn]; rfl
      rw [htw, hstd_d, ← hm_eq_m0 v hv, ← hm_u, twistSpectrum, Multiset.map_map, Multiset.map_map]
      rfl
    rw [h1, hmeq, ← hsp]
  · -- `¬ x₀.IsTrivial`: at least ONE of `L1, L2, L3, L4` has `meromorphicOrderAt < 0` at `s = 1`!
    have hneg4 : meromorphicOrderAt L1 1 < (0 : ℤ) ∨ meromorphicOrderAt L2 1 < (0 : ℤ) ∨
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
        by_cases hi : IsAutomorphicIso F 4 (twistSubmodule c5.inv (contragredientSubmodule V_R))
            (twistSubmodule c5.inv (contragredientSubmodule W_R))
            (contragredientSubmodule V_R) (contragredientSubmodule W_R)
        · rw [hL9_iso hi]; exact WithTop.coe_le_coe.mpr (by omega)
        · rw [hL9_niso hi]
      have h8le : meromorphicOrderAt L8 1 ≤ (0 : ℤ) := by
        by_cases ht : c8.IsTrivial
        · rw [hL8_t ht]; exact WithTop.coe_le_coe.mpr (by omega)
        · rw [hL8_nt ht]
      by_cases hc6t : c6.IsTrivial
      · -- `x₀` nontrivial quadratic: `ord(L6, 1) = -1`, `ord(L10, 1) = -1` (since `c6⁻¹ = 1` and `R^∨ ≃ R^∨`!)
        have h6m1 : meromorphicOrderAt L6 1 = (-1 : ℤ) := hL6_t hc6t
        have htw1 : twistSubmodule c6.inv (contragredientSubmodule V_R) = contragredientSubmodule V_R := by
          unfold twistSubmodule; ext φ; simp only [Submodule.mem_map, LinearMap.coe_mk, AddHom.coe_mk]
          have h1 : ∀ ψ, twistForm c6.inv ψ = ψ := fun ψ => by
            ext g; unfold twistForm
            have hc1 : (c6.inv (detAdelic F 4 g) : ℂ) = 1 := by
              change ((c6 (detAdelic F 4 g))⁻¹ : ℂˣ).val = 1
              rw [hc6t (detAdelic F 4 g)]; simp
            rw [hc1, one_mul]
          simp [h1]
        have htw1W : twistSubmodule c6.inv (contragredientSubmodule W_R) = contragredientSubmodule W_R := by
          unfold twistSubmodule; ext φ; simp only [Submodule.mem_map, LinearMap.coe_mk, AddHom.coe_mk]
          have h1 : ∀ ψ, twistForm c6.inv ψ = ψ := fun ψ => by
            ext g; unfold twistForm
            have hc1 : (c6.inv (detAdelic F 4 g) : ℂ) = 1 := by
              change ((c6 (detAdelic F 4 g))⁻¹ : ℂˣ).val = 1
              rw [hc6t (detAdelic F 4 g)]; simp
            rw [hc1, one_mul]
          simp [h1]
        have h10m1 : meromorphicOrderAt L10 1 = (-1 : ℤ) := by
          apply hL10_iso
          rw [htw1, htw1W]
          exact (hL.twist_dual_compat.2.2.2 F 4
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
            simp only [← WithTop.coe_add, WithTop.coe_eq_coe] at hshift_ord
            omega
      · -- `c6` nontrivial: `ord(L6, 1) = 0`, `ord(L10, 1) ≤ 0`, `ord(L7, 1) = -1` -> `0 ≤ -1`!
        have h60 : meromorphicOrderAt L6 1 = (0 : ℤ) := hL6_nt hc6t
        have h10le : meromorphicOrderAt L10 1 ≤ (0 : ℤ) := by
          by_cases hi : IsAutomorphicIso F 4 (twistSubmodule c6.inv (contragredientSubmodule V_R))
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
              simp only [← WithTop.coe_add, WithTop.coe_eq_coe] at hshift_ord
              omega
    rcases hneg4 with h1 | h2 | h3 | h4
    · exact ⟨c1.inv, sym2_or_ext2_pole_gives_multiplier hL (by omega) hcusp hunit hcc hα hc1_u hc1_unr
        (Or.inl ⟨L1, hL1_c.toIsEulerContinuationAt 1, h1⟩)⟩
    · exact ⟨c2, dual_sym2_or_ext2_pole_gives_multiplier hL (by omega) hcusp hunit hcc hα hc2_u hc2_unr
        (Or.inr ⟨L2, hL2_c.toIsEulerContinuationAt 1, h2⟩)⟩
    · exact ⟨c3, dual_sym2_or_ext2_pole_gives_multiplier hL (by omega) hcusp hunit hcc hα hc3_u hc3_unr
        (Or.inl ⟨L3, hL3_c.toIsEulerContinuationAt 1, h3⟩)⟩
    · exact ⟨c4.inv, sym2_or_ext2_pole_gives_multiplier hL (by omega) hcusp hunit hcc hα hc4_u hc4_unr
        (Or.inr ⟨L4, hL4_c.toIsEulerContinuationAt 1, h4⟩)⟩

/-- The paper, Proposition 3.2 (rank 4, arbitrary sign of `e(b / m)`):
a `2 + 2` decomposition `W ⊕ B` with `W^∨ m ≃ W` forces existence of an ordinary multiplier. -/
theorem prop3_2_rank4_ordinary_multiplier
    (hL : AutomorphicLInputs)
    {F : Type} [Field F] [NumberField F]
    {V_R W_R : Submodule ℂ (AdelicGL F 4 → ℂ)} {ω_R b m : HeckeChar F}
    {S : Finset (HeightOneSpectrum (𝓞 F))} {α : SatakeFamily F 4}
    (hcusp : IsCuspidalAutomorphicRep F 4 V_R W_R)
    (hunit : IsUnitaryAutomorphicRep F 4 V_R W_R)
    (hcc : HasCentralCharacter F 4 V_R W_R ω_R)
    (hω_unit : IsUnitaryHeckeChar ω_R)
    (hα : IsSatakeFamilyOf F 4 V_R W_R S α)
    (hdet : ∀ x, (ω_R.mul ω_R) x = ((m.npow 4).mul ((b.mul m.inv).npow 2)) x)
    (hsplit : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      IsHeckeCharUnramifiedAt b v ∧ IsHeckeCharUnramifiedAt m v ∧
      ∃ (W_v B_v : Multiset ℂˣ),
        B_v.card = 2 ∧
        (B_v.prod : ℂ) = heckeLocalVal F b v ∧
        ∃ (m_u : ℂˣ), (m_u : ℂ) = heckeLocalVal F m v ∧
          vl (dualL W_v) * ch m_u = vl W_v ∧
          stdSpectrum (α v) = (W_v + B_v).map Units.val) :
    ∃ d : HeckeChar F, IsOrdinaryMultiplier F 4 V_R W_R d := by
  obtain ⟨x₀, e, hx₀_u, hx_mod, hx_unr, hx_val⟩ := hL.hecke_modulus_decomp F (b.mul m.inv)
  obtain ⟨m₀, e_m, hm₀_u, hm_mod, hm_unr, hm_val⟩ := hL.hecke_modulus_decomp F m
  -- Deduce `e_m = -e / 2` from `hdet` evaluated at `z` with `1 < ideleNorm F z`!
  have hem_eq : e_m = -e / 2 := by
    obtain ⟨z, hz1⟩ := exists_ideleNorm_gt_one F
    have hz_pos : 0 < ideleNorm F z := by linarith
    rcases hx_mod with ⟨x₁, hx₁_u, hx₁_eq⟩
    rcases hm_mod with ⟨m₁, hm₁_u, hm₁_eq⟩
    have hnorm_det := congr_arg (fun u : ℂˣ => ‖(u : ℂ)‖) (hdet z)
    have hlhs : ‖((ω_R.mul ω_R) z : ℂ)‖ = 1 := by
      change ‖(ω_R z : ℂ) * (ω_R z : ℂ)‖ = 1
      rw [norm_mul, hω_unit z, mul_one]
    have hnorm_m : ‖(m z : ℂ)‖ = (ideleNorm F z) ^ e_m := by
      rw [hm₁_eq z, norm_mul, hm₁_u z, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hz_pos]
      simp
    have hnorm_x : ‖((b.mul m.inv) z : ℂ)‖ = (ideleNorm F z) ^ e := by
      rw [hx₁_eq z, norm_mul, hx₁_u z, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hz_pos]
      simp
    have hrhs : ‖(((m.npow 4).mul ((b.mul m.inv).npow 2)) z : ℂ)‖ =
        (ideleNorm F z) ^ (4 * e_m + 2 * e) := by
      change ‖(m z : ℂ) ^ 4 * ((b.mul m.inv) z : ℂ) ^ 2‖ = _
      rw [norm_mul, norm_pow, norm_pow, hnorm_m, hnorm_x,
        ← Real.rpow_natCast _ 4, ← Real.rpow_mul (le_of_lt hz_pos),
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hz_pos),
        ← Real.rpow_add hz_pos]
      congr 1; ring
    rw [hlhs, hrhs] at hnorm_det
    have hpow0 : (ideleNorm F z) ^ (4 * e_m + 2 * e) = (ideleNorm F z) ^ (0 : ℝ) := by
      rw [Real.rpow_zero]; exact hnorm_det.symm
    have hinj := (Real.strictMono_rpow_of_base_gt_one hz1).injective hpow0
    linarith
  rcases le_or_gt 0 e with he_ge | he_lt
  · exact prop3_2_rank4_nonneg hL hcusp hunit hcc hα hx₀_u hm₀_u hx_mod hm_mod hx_unr hm_unr
      hx_val hm_val hem_eq he_ge hsplit
  · -- Dualize `R ↦ R^∨`, `b ↦ b⁻¹`, `m ↦ m⁻¹`, where `e' = -e > 0`!
    have hRd := hL.twist_dual_compat.2.2.1 F 4 V_R W_R hcusp hunit
    have hcc_d : HasCentralCharacter F 4 (contragredientSubmodule V_R) (contragredientSubmodule W_R) ω_R.inv :=
      (hL.twist_dual_compat.2.1 F 4 V_R W_R ω_R m hcc).1
    let α_d : SatakeFamily F 4 := fun v i => (α v i)⁻¹
    have hα_d : IsSatakeFamilyOf F 4 (contragredientSubmodule V_R) (contragredientSubmodule W_R) S α_d :=
      fun v hv => hRd.2.2.1 v (α v) (hα v hv)
    have hx_inv_mod : HasModulusExp (b.inv.mul m.inv.inv) (-e) := by
      rcases hx_mod with ⟨x₁, hx₁_u, hx₁_eq⟩
      refine ⟨x₁.inv, heckeChar_inv_unitary hx₁_u, fun z => ?_⟩
      have hbm_inv : ((b.inv.mul m.inv.inv) z : ℂ) = (((b.mul m.inv) z : ℂ))⁻¹ := by
        change ((b z)⁻¹ * ((m z)⁻¹)⁻¹ : ℂˣ).val = (((b z * (m z)⁻¹ : ℂˣ).val))⁻¹
        simp [mul_comm]
      rw [hbm_inv, hx₁_eq z, mul_inv, Complex.ofReal_neg, Complex.cpow_neg]
      simp [HeckeChar.inv]
    have hm_inv_mod : HasModulusExp m.inv (-e_m) := by
      rcases hm_mod with ⟨m₁, hm₁_u, hm₁_eq⟩
      refine ⟨m₁.inv, heckeChar_inv_unitary hm₁_u, fun z => ?_⟩
      have h1 : (m.inv z : ℂ) = ((m z : ℂ))⁻¹ := by simp [HeckeChar.inv]
      rw [h1, hm₁_eq z, mul_inv, Complex.ofReal_neg, Complex.cpow_neg]
      simp [HeckeChar.inv]
    have hx_inv_unr : ∀ v, IsHeckeCharUnramifiedAt (b.inv.mul m.inv.inv) v ↔ IsHeckeCharUnramifiedAt x₀.inv v := by
      intro v
      have hEq : b.inv.mul m.inv.inv = (b.mul m.inv).inv := by
        cases b; cases m; simp only [HeckeChar.mul, HeckeChar.inv]; congr 1
        ext g; simp [mul_comm]
      rw [hEq]
      constructor
      · intro h; exact heckeChar_inv_unramified ((hx_unr v).mp (by
          intro u hu hu'; have := h u hu hu'; simpa [HeckeChar.inv] using this))
      · intro h; exact heckeChar_inv_unramified ((hx_unr v).mpr (by
          intro u hu hu'; have := h u hu hu'; simpa [HeckeChar.inv] using this))
    have hm_inv_unr : ∀ v, IsHeckeCharUnramifiedAt m.inv v ↔ IsHeckeCharUnramifiedAt m₀.inv v := by
      intro v
      constructor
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
      have hEq : b.inv.mul m.inv.inv = (b.mul m.inv).inv := by
        cases b; cases m; simp only [HeckeChar.mul, HeckeChar.inv]; congr 1
        ext g; simp [mul_comm]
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
        ∃ (W_v B_v : Multiset ℂˣ),
          B_v.card = 2 ∧
          (B_v.prod : ℂ) = heckeLocalVal F b.inv v ∧
          ∃ (m_u : ℂˣ), (m_u : ℂ) = heckeLocalVal F m.inv v ∧
            vl (dualL W_v) * ch m_u = vl W_v ∧
            stdSpectrum (α_d v) = (W_v + B_v).map Units.val := by
      intro v hv
      obtain ⟨hbv, hmv, W_v, B_v, hBc, hBp, m_u, hm_u, hWsd, hsp⟩ := hsplit v hv
      refine ⟨heckeChar_inv_unramified hbv, heckeChar_inv_unramified hmv,
        dualL W_v, dualL B_v, by simp [dualL, hBc], ?_, m_u⁻¹, ?_, ?_, ?_⟩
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
    obtain ⟨d', hd'⟩ := prop3_2_rank4_nonneg hL hRd.1 hRd.2.1 hcc_d hα_d
      (heckeChar_inv_unitary hx₀_u) (heckeChar_inv_unitary hm₀_u)
      hx_inv_mod hm_inv_mod hx_inv_unr hm_inv_unr hx_inv_val hm_inv_val
      (by linarith) (by linarith) hsplit_d
    refine ⟨d'.inv, ?_⟩
    unfold IsOrdinaryMultiplier at hd' ⊢
    rw [contragredientSubmodule_involutive, contragredientSubmodule_involutive] at hd'
    have hcontr := (hL.twist_dual_compat.2.2.2 F 4 _ _ _ _).2.1
      ((hL.twist_dual_compat.2.2.2 F 4 V_R W_R V_R W_R).2.2.1 d' hcusp.1) hRd.1.1 hd'
    rwa [contragredientSubmodule_twist, contragredientSubmodule_twist,
        contragredientSubmodule_involutive, contragredientSubmodule_involutive] at hcontr

/-! ### 3. The paper, Corollary 3.3 (Rank-4 Irreducibility Without Ordinary Multiplier) -/

/-- The paper, Corollary 3.3: for a regular algebraic cuspidal automorphic representation of
`GL_4(𝔸_F)` without an ordinary multiplier, every attached member is irreducible. -/
theorem corollary3_3_rank4_irreducible
    (hL : AutomorphicLInputs) (hG : GaloisAttachmentInputs)
    {F : Type} [Field F] [NumberField F]
    {V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 4 → ℂ)} {t : ℝ}
    (hcusp_pi : IsCuspidalAutomorphicRep F 4 V_pi W_pi)
    (hreg : IsRegularAlgebraic F 4 V_pi W_pi)
    (hunit : IsUnitaryNormalization F 4 V_pi W_pi V_R W_R t)
    (hno_mult : ¬ ∃ d : HeckeChar F, IsOrdinaryMultiplier F 4 V_R W_R d)
    {p : ℕ} [Fact p.Prime] {ι : AlgebraicClosure ℚ_[p] ≃+* ℂ} {ρ : AlgClGaloisRep F p 4}
    (hatt : IsAttachedMember F 4 V_R W_R t p ι ρ)
    (hdR : IsDeRham ρ) :
    IsIrreducible ρ := by
  by_contra hred
  have hcusp_R : IsCuspidalAutomorphicRep F 4 V_R W_R :=
    hL.cuspidal_satake_basics.2.1 F 4 V_pi W_pi V_R W_R t hcusp_pi hunit
  obtain ⟨ω_R, _, _, hω_unit, hω_cc, _, hω_prod⟩ :=
    hL.cuspidal_satake_basics.1 F 4 V_R W_R hcusp_R hunit.1
  by_cases hline : HasLineOn ρ ⊤
  · -- Case 1: `ρ` has a 1D line -> twist `P = R ⊗ c⁻¹`, apply `Rank6BigImage.corollary3_3_identity`
    -- (`P + b P^∨ = ∧² P + 1 + b`) + `VirtualLCalculus` -> contradiction!
    obtain ⟨c, S, α, _, _, _, hc_unit, hα_sat, hc_root, _, _, _, _, _, _⟩ :=
      hG.line_gives_unitary_hecke_root F 4 (by omega) V_pi W_pi V_R W_R t ω_R p ι ρ
        hcusp_pi hreg hunit hω_cc hatt hdR hline
    let V_P := twistSubmodule c.inv V_R
    let W_P := twistSubmodule c.inv W_R
    let b : HeckeChar F := ω_R.mul (c.inv.npow 4)
    have hP_prop := (hL.twist_dual_compat.2.2.1 F 4 V_R W_R hcusp_R hunit.1).2.2.2 c.inv
      (heckeChar_inv_unitary hc_unit)
    have hP_cusp : IsCuspidalAutomorphicRep F 4 V_P W_P := hP_prop.1
    have hP_unit : IsUnitaryAutomorphicRep F 4 V_P W_P := hP_prop.2.1
    have hP_cc : HasCentralCharacter F 4 V_P W_P b :=
      (hL.twist_dual_compat.2.1 F 4 V_R W_R ω_R c.inv hω_cc).2
    have hb_unit : IsUnitaryHeckeChar b :=
      heckeChar_mul_unitary hω_unit (heckeChar_npow_unitary (heckeChar_inv_unitary hc_unit) 4)
    let α_P : SatakeFamily F 4 := fun v i => heckeLocalVal F c.inv v * α v i
    have hαP_sat : IsSatakeFamilyOf F 4 V_P W_P S α_P := fun v hv =>
      hP_prop.2.2 v (α v) (heckeChar_inv_unramified (hc_root v hv).1) (hα_sat v hv)
    have hPd_prop := hL.twist_dual_compat.2.2.1 F 4 V_P W_P hP_cusp hP_unit
    let α_Pd : SatakeFamily F 4 := fun v i => (α_P v i)⁻¹
    have hαPd_sat : IsSatakeFamilyOf F 4 (contragredientSubmodule V_P) (contragredientSubmodule W_P) S α_Pd :=
      fun v hv => hPd_prop.2.2.1 v (α_P v) (hαP_sat v hv)
    have hb_unram : ∀ v, v ∉ S → IsHeckeCharUnramifiedAt b v := fun v hv =>
      heckeChar_mul_unramified (hω_prod v (α v) (hα_sat v hv)).1
        (heckeChar_npow_unramified (heckeChar_inv_unramified (hc_root v hv).1) 4)
    obtain ⟨LP, hLP_cont, hLP_unit⟩ :=
      hL.standardL_unit F 4 (by omega) V_P W_P S α_P (trivialHeckeChar F) hP_cusp hP_unit hαP_sat
        (trivialHeckeChar_isUnitary F) (fun v _ => trivialHeckeChar_unramified F v)
    obtain ⟨LPd, hLPd_cont, hLPd_unit⟩ :=
      hL.standardL_unit F 4 (by omega) (contragredientSubmodule V_P) (contragredientSubmodule W_P)
        S α_Pd b hPd_prop.1 hPd_prop.2.1 hαPd_sat hb_unit hb_unram
    obtain ⟨_, Lext, _, hLext_cont, _, hLext_le, _, _⟩ :=
      hL.sym2_ext2_analytic F 4 V_P W_P b S α_P (trivialHeckeChar F) hP_cusp hP_unit hP_cc hαP_sat
        (trivialHeckeChar_isUnitary F) (fun v _ => trivialHeckeChar_unramified F v)
    obtain ⟨L1, hL1_cont, _, hL1_triv, _⟩ :=
      hL.heckeL_order F S (trivialHeckeChar F) (trivialHeckeChar_isUnitary F)
        (fun v _ => trivialHeckeChar_unramified F v)
    obtain ⟨Lb, hLb_cont, _, hLb_triv, hLb_ntriv⟩ :=
      hL.heckeL_order F S b hb_unit hb_unram
    have hloc : ∀ (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}) (s : ℂ),
        twistedStdLocalFactors F S α_P (trivialHeckeChar F) v s *
          twistedStdLocalFactors F S α_Pd b v s =
        ext2LocalFactors F S α_P (trivialHeckeChar F) v s *
          heckeLocalFactors F S (trivialHeckeChar F) v s *
          heckeLocalFactors F S b v s := by
      intro ⟨v, hv⟩ s
      have hram := hL.ramanujan_fin F 4 V_P W_P hP_cusp hP_unit v (α_P v) (hαP_sat v hv)
      have h0 : ∀ i : Fin 4, α_P v i ≠ 0 := fun i hi => by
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
      have hBprod_eq : (B.prod : ℂ) = heckeLocalVal F b v := by
        rw [hBprod]
        have hωv := hω_prod v (α v) (hα_sat v hv)
        have hcinv := heckeChar_inv_unramified (hc_root v hv).1
        rw [heckeLocalVal_mul hωv.1 (heckeChar_npow_unramified hcinv 4),
            heckeLocalVal_npow hcinv 4, ← hωv.2]
        change (∏ i : Fin 4, heckeLocalVal F c.inv v * α v i) =
          (∏ i : Fin 4, α v i) * heckeLocalVal F c.inv v ^ 4
        rw [Fin.prod_univ_four, Fin.prod_univ_four]
        ring
      have hid := Rank6BigImage.corollary3_3_identity B hBcard
      have hsum : vl ((1 : ℂˣ) ::ₘ B) + vl ((dualL ((1 : ℂˣ) ::ₘ B)).map (B.prod * ·)) =
          vl (wedge 2 ((1 : ℂˣ) ::ₘ B)) + vl ({(1 : ℂˣ)} : Multiset ℂˣ) + vl ({B.prod} : Multiset ℂˣ) := by
        have hch_vl : ∀ u : ℂˣ, ch u = vl ({u} : Multiset ℂˣ) := fun u => by simp [vl]
        rw [← hch_vl B.prod, ← hch_vl 1, Rank6BigImage.SpectraAux.vl_map_mul]
        linear_combination hid
      have hprod := localEulerFactor_prod_eq_of_vlist_sum_eq
        (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 3))
        (fun i => if i = 0 then (1 : ℂˣ) ::ₘ B else (dualL ((1 : ℂˣ) ::ₘ B)).map (B.prod * ·))
        (fun j => match j with | 0 => wedge 2 ((1 : ℂˣ) ::ₘ B) | 1 => {(1 : ℂˣ)} | 2 => {B.prod})
        (by simpa [Fin.sum_univ_two, Fin.sum_univ_three, add_assoc] using hsum) (placeNorm F v) s
      simp only [Fin.prod_univ_two, Fin.prod_univ_three, ↓reduceIte,
        Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] at hprod
      unfold twistedStdLocalFactors ext2LocalFactors heckeLocalFactors
      have htriv1 : twistSpectrum (heckeLocalVal F (trivialHeckeChar F) v) (stdSpectrum (α_P v)) =
          ((1 : ℂˣ) ::ₘ B).map Units.val := by
        rw [heckeLocalVal_trivial, ← hBspec]; simp [twistSpectrum]
      have hdual_spec : twistSpectrum (heckeLocalVal F b v) (stdSpectrum (α_Pd v)) =
          ((dualL ((1 : ℂˣ) ::ₘ B)).map (B.prod * ·)).map Units.val := by
        have hstd_d : stdSpectrum (α_Pd v) = (dualL ((1 : ℂˣ) ::ₘ B)).map Units.val := by
          have h1' : stdSpectrum (α_Pd v) = (stdSpectrum (α_P v)).map Inv.inv := by
            unfold stdSpectrum α_Pd; rw [Multiset.map_coe, List.map_ofFn]; rfl
          rw [h1', hBspec, Multiset.map_map, dualL, Multiset.map_map]
          congr 1; ext u; simp
        rw [hstd_d, ← hBprod_eq, twistSpectrum, Multiset.map_map, Multiset.map_map]
        congr 1
      have hext2_eq : twistSpectrum (heckeLocalVal F (trivialHeckeChar F) v) (ext2Spectrum (α_P v)) =
          (wedge 2 ((1 : ℂˣ) ::ₘ B)).map Units.val := by
        rw [heckeLocalVal_trivial]
        simp only [twistSpectrum, one_mul, Multiset.map_id']
        let αu : Fin 4 → ℂˣ := fun i => Units.mk0 (α_P v i) (h0 i)
        have hUeq : (1 : ℂˣ) ::ₘ B = Multiset.ofList (List.ofFn αu) :=
          units_multiset_spectra_fin4 h0 hBspec
        rw [hUeq, ← ext2Spectrum_eq_wedge2_fin4 αu]
        rfl
      rw [htriv1, hdual_spec, hext2_eq, heckeLocalVal_trivial, ← hBprod_eq]
      simpa [Multiset.map_singleton, mul_assoc] using hprod
    rcases hLP_cont with ⟨hLP_m, σ₁, hLP_e⟩
    rcases hLPd_cont with ⟨hLPd_m, σ₂, hLPd_e⟩
    rcases hLext_cont with ⟨hLext_m, σ₃, hLext_e⟩
    rcases hL1_cont with ⟨hL1_m, σ₄, hL1_e⟩
    rcases hLb_cont with ⟨hLb_m, σ₅, hLb_e⟩
    let σ : ℝ := max (max σ₁ σ₂) (max σ₃ (max σ₄ σ₅))
    have hord := meromorphicOrderAt_sum_eq_of_local_prod_eq (σ₀ := σ)
      (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 3))
      (fun i => if i = 0 then twistedStdLocalFactors F S α_P (trivialHeckeChar F)
                else twistedStdLocalFactors F S α_Pd b)
      (fun j => match j with
                | 0 => ext2LocalFactors F S α_P (trivialHeckeChar F)
                | 1 => heckeLocalFactors F S (trivialHeckeChar F)
                | 2 => heckeLocalFactors F S b)
      (fun i => if i = 0 then LP else LPd)
      (fun j => match j with | 0 => Lext | 1 => L1 | 2 => Lb)
      isPreconnected_univ (Set.mem_univ (1 : ℂ)) (Set.subset_univ _)
      (fun i _ => by fin_cases i <;> assumption)
      (fun j _ => by fin_cases j <;> assumption)
      (fun i _ s hs => by
        fin_cases i
        · exact hLP_e s (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hs)
        · exact hLPd_e s (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hs))
      (fun j _ s hs => by
        fin_cases j
        · exact hLext_e s (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hs)
        · exact hL1_e s (lt_of_le_of_lt (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hs)
        · exact hLb_e s (lt_of_le_of_lt (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hs))
      (fun v s _ => by simpa [Fin.prod_univ_two, Fin.prod_univ_three, mul_assoc] using hloc v s)
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, ↓reduceIte,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] at hord
    have h1 : meromorphicOrderAt LP 1 = (0 : ℤ) := by simpa using hLP_unit 1 le_rfl
    have h2 : meromorphicOrderAt LPd 1 = (0 : ℤ) := by simpa using hLPd_unit 1 le_rfl
    have h3 : meromorphicOrderAt L1 1 = (-1 : ℤ) := hL1_triv (fun _ => rfl)
    cases he : meromorphicOrderAt Lext 1 with
    | top => rw [he] at hLext_le; exact absurd hLext_le (by simp)
    | coe e_ext =>
      rw [he, WithTop.coe_le_coe] at hLext_le
      by_cases hbt : b.IsTrivial
      · have h4 : meromorphicOrderAt Lb 1 = (-1 : ℤ) := hLb_triv hbt
        rw [h1, h2, h3, h4, he] at hord
        simp only [← WithTop.coe_add, WithTop.coe_eq_coe] at hord
        omega
      · have h4 : meromorphicOrderAt Lb 1 = (0 : ℤ) := hLb_ntriv hbt
        rw [h1, h2, h3, h4, he] at hord
        simp only [← WithTop.coe_add, WithTop.coe_eq_coe] at hord
        omega
  · -- Case 2: no line -> splits as two planes `W ⊕ B` -> Proposition 3.2 gives ordinary multiplier!
    have htwo := split_two_planes_of_rank4_no_line ρ hatt.1 hred hline
    obtain ⟨b, m, S, α, hα_sat, hdet, hsplit⟩ :=
      hG.two_plane_decomp_hecke_dets F V_pi W_pi V_R W_R t ω_R p ι ρ
        hcusp_pi hreg hunit hω_cc hatt hdR htwo
    exact hno_mult (prop3_2_rank4_ordinary_multiplier hL hcusp_R hunit.1 hω_cc hω_unit hα_sat hdet hsplit)

end P102_1D.Section3
