-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import P102_1D.ExternalInputs
public import P102_1D.AutomorphicIsoHelpers
public import P102_1D.HeckeLocalHelpers

@[expose] public section

/-!
# Pure-Mathlib Helpers for Theorem B (Section 5 of the paper)

Unconditional lemmas (completely proved, no custom axioms):
- `ext2Spectrum_eq_of_stdSpectrum_eq`: two 4-tuples with equal `stdSpectrum` have equal
  `ext2Spectrum`;
- `ext2Spectrum_prod_fin4`, `stdSpectrum_prod`, `twistSpectrum_prod`, `ext2Spectrum_card_fin4`:
  product formulas used to eliminate real norm shifts in `IsTwistedExtSquareTransfer` (§5.4);
- `isAutomorphicIso_trans`: transitivity of `IsAutomorphicIso`;
- `isRepIso_symm`, `isRepIso_trans`, `isRepIso_wedge2GL4`, `isIrreducibleOn_of_iso`:
  representation isomorphism propagation;
- `twistSubmodule_of_trivial`, `twistSubmodule_mul`: algebraic twist identities on automorphic
  submodules;
- `contractPlace` & `exists_finset_above`: prime contraction `HeightOneSpectrum (𝓞 L) →
  HeightOneSpectrum (𝓞 F)` and finiteness of places above a finite set `S_F`.
-/

noncomputable section

open Finset IsDedekindDomain NumberField
open P102_1D.Automorphic P102_1D.LFunctions P102_1D.Galois P102_1D.Monodromy P102_1D.GSpin6
  P102_1D.External P102_1D.RepAlgebra P102_1D.Helpers

namespace P102_1D.TheoremBHelpers

/-! ### 1. Spectrum Identities for Rank-4 `ext2Spectrum` and `twistSpectrum` -/

theorem ext2Spectrum_eq_powersetCard_fin4 (α : Fin 4 → ℂ) :
    ext2Spectrum α = ((stdSpectrum α).powersetCard 2).map Multiset.prod := by
  have hfin : ((Finset.univ.product Finset.univ).filter fun p : Fin 4 × Fin 4 => p.1 < p.2) =
      {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
  have hval : ({(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4)).val =
      (0, 1) ::ₘ (0, 2) ::ₘ (0, 3) ::ₘ (1, 2) ::ₘ (1, 3) ::ₘ (2, 3) ::ₘ 0 := by decide
  have hstd : stdSpectrum α = Multiset.ofList [α 0, α 1, α 2, α 3] := by
    unfold stdSpectrum
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.reduceSucc]
  unfold ext2Spectrum
  rw [hfin, hval, hstd]
  change Multiset.map _ _ =
    Multiset.map Multiset.prod (Multiset.powersetCard 2 (Multiset.ofList [α 0, α 1, α 2, α 3]))
  rw [Multiset.powersetCard_coe, Multiset.map_coe]
  simp only [List.sublistsLen, List.sublistsLenAux, List.map_cons, List.map_nil,
    Function.comp_apply, id_eq, Multiset.map_cons, Multiset.map_zero, Multiset.prod_coe,
    List.prod_cons, List.prod_nil, mul_one]
  change (α 0 * α 1) ::ₘ (α 0 * α 2) ::ₘ (α 0 * α 3) ::ₘ (α 1 * α 2) ::ₘ (α 1 * α 3) ::ₘ
      (α 2 * α 3) ::ₘ 0 =
    (α 2 * α 3) ::ₘ (α 1 * α 3) ::ₘ (α 1 * α 2) ::ₘ (α 0 * α 3) ::ₘ (α 0 * α 2) ::ₘ
      (α 0 * α 1) ::ₘ 0
  simp only [← Multiset.singleton_add, add_zero]
  abel

theorem ext2Spectrum_eq_of_stdSpectrum_eq {α β : Fin 4 → ℂ}
    (h : stdSpectrum α = stdSpectrum β) : ext2Spectrum α = ext2Spectrum β := by
  rw [ext2Spectrum_eq_powersetCard_fin4, ext2Spectrum_eq_powersetCard_fin4, h]

theorem ext2Spectrum_prod_fin4 (α : Fin 4 → ℂ) :
    (ext2Spectrum α).prod = (∏ i : Fin 4, α i) ^ 3 := by
  have hfin : ((Finset.univ.product Finset.univ).filter fun p : Fin 4 × Fin 4 => p.1 < p.2) =
      {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
  have hval : ({(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4)).val =
      (0, 1) ::ₘ (0, 2) ::ₘ (0, 3) ::ₘ (1, 2) ::ₘ (1, 3) ::ₘ (2, 3) ::ₘ 0 := by decide
  unfold ext2Spectrum
  rw [hfin, hval, Fin.prod_univ_four]
  simp only [Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons, Multiset.prod_zero, mul_one]
  ring

theorem stdSpectrum_prod {n : ℕ} (α : Fin n → ℂ) :
    (stdSpectrum α).prod = ∏ i : Fin n, α i := by
  unfold stdSpectrum
  rw [Multiset.prod_coe, List.prod_ofFn]

theorem twistSpectrum_prod (c : ℂ) (U : Multiset ℂ) :
    (twistSpectrum c U).prod = c ^ U.card * U.prod := by
  induction U using Multiset.induction_on with
  | empty => simp [twistSpectrum]
  | cons a s ih =>
    simp only [twistSpectrum, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons] at ih ⊢
    rw [ih, pow_succ]
    ring

theorem ext2Spectrum_card_fin4 (α : Fin 4 → ℂ) : (ext2Spectrum α).card = 6 := by
  have hfin : ((Finset.univ.product Finset.univ).filter fun p : Fin 4 × Fin 4 => p.1 < p.2) =
      {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
  unfold ext2Spectrum
  rw [Multiset.card_map, hfin]
  decide

/-! ### 2. Automorphic & Galois Representation Isomorphism Helpers -/

theorem isAutomorphicIso_trans {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {V₁ W₁ V₂ W₂ V₃ W₃ : Submodule ℂ (AdelicGL F n → ℂ)}
    (hstab₂ : IsStable F n V₂)
    (h₁₂ : IsAutomorphicIso F n V₁ W₁ V₂ W₂) (h₂₃ : IsAutomorphicIso F n V₂ W₂ V₃ W₃) :
    IsAutomorphicIso F n V₁ W₁ V₃ W₃ := by
  rcases h₁₂ with ⟨hV₁, hW₁, hle₁, _, _, _, f₁, hfin₁, hinf₁, hlie₁⟩
  rcases h₂₃ with ⟨_, _, _, hV₃, hW₃, hle₃, f₂, hfin₂, hinf₂, hlie₂⟩
  refine ⟨hV₁, hW₁, hle₁, hV₃, hW₃, hle₃, f₁.trans f₂, ?_, ?_, ?_⟩
  · intro g φ hφ ψ hψ heq
    obtain ⟨χ, hχeq⟩ := Submodule.Quotient.mk_surjective (p := W₂.comap V₂.subtype)
      (f₁ (Submodule.Quotient.mk φ))
    have hχeq' : f₁ (Submodule.Quotient.mk φ) = Submodule.Quotient.mk χ := hχeq.symm
    have h2eq : f₂ (Submodule.Quotient.mk χ) = Submodule.Quotient.mk ψ := by
      simpa [LinearEquiv.trans_apply, hχeq'] using heq
    have hχ_fin : rightFin g χ.1 ∈ V₂ := hstab₂.1 χ.1 χ.2 g
    simp only [LinearEquiv.trans_apply, hfin₁ g φ hφ χ hχ_fin hχeq']
    exact hfin₂ g χ hχ_fin ψ hψ h2eq
  · intro k hk φ hφ ψ hψ heq
    obtain ⟨χ, hχeq⟩ := Submodule.Quotient.mk_surjective (p := W₂.comap V₂.subtype)
      (f₁ (Submodule.Quotient.mk φ))
    have hχeq' : f₁ (Submodule.Quotient.mk φ) = Submodule.Quotient.mk χ := hχeq.symm
    have h2eq : f₂ (Submodule.Quotient.mk χ) = Submodule.Quotient.mk ψ := by
      simpa [LinearEquiv.trans_apply, hχeq'] using heq
    have hχ_inf : rightInf k χ.1 ∈ V₂ := hstab₂.2.1 χ.1 χ.2 k hk
    simp only [LinearEquiv.trans_apply, hinf₁ k hk φ hφ χ hχ_inf hχeq']
    exact hinf₂ k hk χ hχ_inf ψ hψ h2eq
  · intro v X φ hφ ψ hψ heq
    obtain ⟨χ, hχeq⟩ := Submodule.Quotient.mk_surjective (p := W₂.comap V₂.subtype)
      (f₁ (Submodule.Quotient.mk φ))
    have hχeq' : f₁ (Submodule.Quotient.mk φ) = Submodule.Quotient.mk χ := hχeq.symm
    have h2eq : f₂ (Submodule.Quotient.mk χ) = Submodule.Quotient.mk ψ := by
      simpa [LinearEquiv.trans_apply, hχeq'] using heq
    have hχ_lie : lieDerivInf v X χ.1 ∈ V₂ := hstab₂.2.2 χ.1 χ.2 v X
    simp only [LinearEquiv.trans_apply, hlie₁ v X φ hφ χ hχ_lie hχeq']
    exact hlie₂ v X χ hχ_lie ψ hψ h2eq

theorem isRepIso_symm {Γ K : Type*} [Group Γ] [Field K] {n : ℕ}
    {ρ₁ ρ₂ : Γ →* GL (Fin n) K} (h : IsRepIso ρ₁ ρ₂) : IsRepIso ρ₂ ρ₁ := by
  rcases h with ⟨P, hP⟩
  refine ⟨P⁻¹, fun g => ?_⟩
  have h1 := congrArg (fun M => P⁻¹ * M * P) (hP g)
  simpa [mul_assoc] using h1.symm

theorem isRepIso_trans {Γ K : Type*} [Group Γ] [Field K] {n : ℕ}
    {ρ₁ ρ₂ ρ₃ : Γ →* GL (Fin n) K} (h₁₂ : IsRepIso ρ₁ ρ₂) (h₂₃ : IsRepIso ρ₂ ρ₃) :
    IsRepIso ρ₁ ρ₃ := by
  rcases h₁₂ with ⟨P, hP⟩
  rcases h₂₃ with ⟨Q, hQ⟩
  refine ⟨Q * P, fun g => ?_⟩
  calc (Q * P) * ρ₁ g * (Q * P)⁻¹ = Q * (P * ρ₁ g * P⁻¹) * Q⁻¹ := by group
    _ = Q * ρ₂ g * Q⁻¹ := by rw [hP g]
    _ = ρ₃ g := hQ g

theorem isRepIso_wedge2GL4 {Γ K : Type*} [Group Γ] [Field K]
    {ρ₁ ρ₂ : Γ →* GL (Fin 4) K} (h : IsRepIso ρ₁ ρ₂) :
    IsRepIso (wedge2GL4.comp ρ₁) (wedge2GL4.comp ρ₂) := by
  rcases h with ⟨P, hP⟩
  refine ⟨wedge2GL4 P, fun g => ?_⟩
  change wedge2GL4 P * wedge2GL4 (ρ₁ g) * (wedge2GL4 P)⁻¹ = wedge2GL4 (ρ₂ g)
  rw [← map_inv, ← map_mul, ← map_mul, hP g]

theorem isIrreducibleOn_of_iso {Γ K : Type*} [Group Γ] [Field K] {n : ℕ}
    {ρ₁ ρ₂ : Γ →* GL (Fin n) K} (h : IsRepIso ρ₁ ρ₂) (hirr : IsIrreducibleOn ρ₂ ⊤) :
    IsIrreducibleOn ρ₁ ⊤ := by
  rcases h with ⟨P, hP⟩
  refine ⟨hirr.1, fun W hW => ?_⟩
  let f : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    { toFun := fun v => Matrix.mulVec P.val v
      invFun := fun v => Matrix.mulVec P⁻¹.val v
      map_add' := fun u v => Matrix.mulVec_add _ u v
      map_smul' := fun c v => Matrix.mulVec_smul _ c v
      left_inv := fun v => by
        dsimp only
        rw [Matrix.mulVec_mulVec]
        have h1 : P⁻¹.val * P.val = 1 := Units.inv_mul P
        rw [h1, Matrix.one_mulVec]
      right_inv := fun v => by
        dsimp only
        rw [Matrix.mulVec_mulVec]
        have h1 : P.val * P⁻¹.val = 1 := Units.mul_inv P
        rw [h1, Matrix.one_mulVec] }
  have hsub : IsSubrep ρ₂ ⊤ (W.map f.toLinearMap) := by
    rintro g _ _ ⟨v, hv, rfl⟩
    refine ⟨Matrix.mulVec (ρ₁ g).val v, hW g trivial v hv, ?_⟩
    change Matrix.mulVec P.val (Matrix.mulVec (ρ₁ g).val v) =
      Matrix.mulVec (ρ₂ g).val (Matrix.mulVec P.val v)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hPg : P * ρ₁ g = ρ₂ g * P := mul_inv_eq_iff_eq_mul.mp (hP g)
    have hPg' : P.val * (ρ₁ g).val = (ρ₂ g).val * P.val := congrArg Units.val hPg
    rw [hPg']
  rcases hirr.2 (W.map f.toLinearMap) hsub with hbot | htop
  · left
    rw [Submodule.eq_bot_iff] at hbot ⊢
    intro v hv
    have hmem : f v ∈ W.map f.toLinearMap := Submodule.mem_map_of_mem hv
    have hv0 : f v = 0 := hbot (f v) hmem
    exact f.injective (hv0.trans (_root_.map_zero f).symm)
  · right
    rw [Submodule.eq_top_iff'] at htop ⊢
    intro v
    obtain ⟨w, hw, hfw⟩ := Submodule.mem_map.mp (htop (f v))
    have heq : w = v := f.injective hfw
    rwa [← heq]

/-! ### 3. Automorphic Twist Submodule Algebra -/

theorem twistSubmodule_mul {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (χ₁ χ₂ : HeckeChar F) (V : Submodule ℂ (AdelicGL F n → ℂ)) :
    twistSubmodule χ₁ (twistSubmodule χ₂ V) = twistSubmodule (χ₁.mul χ₂) V := by
  unfold twistSubmodule
  ext φ
  simp only [Submodule.mem_map, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · rintro ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩
    refine ⟨ψ, hψ, ?_⟩
    ext g; unfold twistForm; change ((χ₁ (detAdelic F n g) : ℂ) * (χ₂ (detAdelic F n g) : ℂ)) * ψ g = _
    ring
  · rintro ⟨ψ, hψ, rfl⟩
    refine ⟨twistForm χ₂ ψ, ⟨ψ, hψ, rfl⟩, ?_⟩
    ext g; unfold twistForm; change (χ₁ (detAdelic F n g) : ℂ) * ((χ₂ (detAdelic F n g) : ℂ) * ψ g) =
      ((χ₁ (detAdelic F n g) : ℂ) * (χ₂ (detAdelic F n g) : ℂ)) * ψ g
    ring

theorem twistSubmodule_of_trivial {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {χ : HeckeChar F} (hχ : χ.IsTrivial) (V : Submodule ℂ (AdelicGL F n → ℂ)) :
    twistSubmodule χ V = V := by
  unfold twistSubmodule
  ext φ
  simp only [Submodule.mem_map, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : ∀ ψ, twistForm χ ψ = ψ := fun ψ => by
    ext g; unfold twistForm; rw [hχ (detAdelic F n g)]; simp
  simp [h1]

/-! ### 4. Prime Contraction & Finiteness of Places Above a Finite Set `S_F` -/

/-- Ring homomorphism `𝓞 F →+* 𝓞 L` induced by `[Algebra F L]`. -/
def ringOfIntegersMap (F L : Type*) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] : 𝓞 F →+* 𝓞 L where
  toFun x := ⟨algebraMap F L x.1, x.2.map ((IsScalarTower.toAlgHom ℚ F L).restrictScalars ℤ)⟩
  map_one' := Subtype.ext (_root_.map_one (algebraMap F L))
  map_mul' x y := Subtype.ext (_root_.map_mul (algebraMap F L) x.1 y.1)
  map_zero' := Subtype.ext (_root_.map_zero (algebraMap F L))
  map_add' x y := Subtype.ext (_root_.map_add (algebraMap F L) x.1 y.1)

theorem ringOfIntegersMap_injective (F L : Type*) [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] :
    Function.Injective (ringOfIntegersMap F L) := by
  intro x y h
  apply Subtype.ext
  exact (algebraMap F L).injective (congrArg Subtype.val h)

/-- Contraction of a finite place `w` of `L` to a finite place `v` of `F` (`v = w ∩ 𝓞 F`). -/
def contractPlace (F L : Type*) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (w : HeightOneSpectrum (𝓞 L)) : HeightOneSpectrum (𝓞 F) where
  asIdeal := w.asIdeal.comap (ringOfIntegersMap F L)
  isPrime := w.isPrime.comap (ringOfIntegersMap F L)
  ne_bot := by
    classical
    obtain ⟨y, hyW, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
    have hex : ∃ d : ℕ, ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree = d ∧ Polynomial.aeval y p = 0 := by
      obtain ⟨p, hpmon, hp0⟩ := y.2
      refine ⟨p.natDegree, p, hpmon.ne_zero, rfl, ?_⟩
      apply Subtype.ext
      change algebraMap (𝓞 L) L (Polynomial.aeval y p) = 0
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
      have hcomp : (algebraMap (𝓞 L) L).comp (algebraMap ℤ (𝓞 L)) = algebraMap ℤ L :=
        RingHom.ext_int _ _
      rw [hcomp]
      exact hp0
    let d := Nat.find hex
    obtain ⟨p, hp0, hpdeg, hpeval⟩ := Nat.find_spec hex
    have hc0 : p.coeff 0 ≠ 0 := by
      intro h0
      have hdiv : p = Polynomial.X * p.divX := by
        have h := Polynomial.X_mul_divX_add p
        rw [h0, _root_.map_zero, add_zero] at h
        exact h.symm
      have hq0 : p.divX ≠ 0 := fun hq => hp0 (by rw [hdiv, hq, mul_zero])
      have hqeval : Polynomial.aeval y p.divX = 0 := by
        have h1 : y * Polynomial.aeval y p.divX = 0 := by
          have := hpeval; rw [hdiv, _root_.map_mul, Polynomial.aeval_X] at this; exact this
        exact (mul_eq_zero.mp h1).resolve_left hy0
      have hqdeg : p.divX.natDegree < d := by
        have h1 : p.natDegree = p.divX.natDegree + 1 := by
          conv_lhs => rw [hdiv]
          exact Polynomial.natDegree_X_mul hq0
        omega
      exact Nat.find_min hex hqdeg ⟨p.divX, hq0, rfl, hqeval⟩
    have hmemL : ((p.coeff 0 : ℤ) : 𝓞 L) ∈ w.asIdeal := by
      have h1 : ((p.coeff 0 : ℤ) : 𝓞 L) + y * Polynomial.aeval y p.divX = 0 := by
        have h := congrArg (Polynomial.aeval y) (Polynomial.X_mul_divX_add p)
        rw [hpeval, _root_.map_add, _root_.map_mul, Polynomial.aeval_X, Polynomial.aeval_C, add_comm] at h
        simpa using h
      have h2 : ((p.coeff 0 : ℤ) : 𝓞 L) = -(y * Polynomial.aeval y p.divX) :=
        eq_neg_of_add_eq_zero_left h1
      rw [h2]
      exact w.asIdeal.neg_mem (w.asIdeal.mul_mem_right _ hyW)
    intro hbot
    have hmemF : ((p.coeff 0 : ℤ) : 𝓞 F) ∈ w.asIdeal.comap (ringOfIntegersMap F L) := by
      rw [Ideal.mem_comap, map_intCast]
      exact hmemL
    rw [hbot, Ideal.mem_bot] at hmemF
    have h0' : p.coeff 0 = 0 := by exact_mod_cast hmemF
    exact hc0 h0'

/-- For any finite set `S_F` of finite places of `F`, only finitely many finite places `w` of `L`
contract into `S_F`. -/
theorem exists_finset_above (F L : Type*) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (S_F : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ S_L : Finset (HeightOneSpectrum (𝓞 L)),
      ∀ w : HeightOneSpectrum (𝓞 L), w ∉ S_L → contractPlace F L w ∉ S_F := by
  classical
  have ha : ∀ v : HeightOneSpectrum (𝓞 F), ∃ x : 𝓞 F, x ∈ v.asIdeal ∧ x ≠ 0 :=
    fun v => Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  let a : HeightOneSpectrum (𝓞 F) → 𝓞 F := fun v => Classical.choose (ha v)
  let b : 𝓞 L := ∏ v ∈ S_F, ringOfIntegersMap F L (a v)
  have hb0 : b ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
    intro h0
    exact (Classical.choose_spec (ha v)).2
      (ringOfIntegersMap_injective F L (h0.trans (_root_.map_zero (ringOfIntegersMap F L)).symm))
  let I : Ideal (𝓞 L) := Ideal.span {b}
  have hI0 : I ≠ ⊥ := by
    intro hbot
    have hmem : b ∈ (⊥ : Ideal (𝓞 L)) := hbot ▸ Ideal.subset_span (Set.mem_singleton b)
    exact hb0 (Ideal.mem_bot.mp hmem)
  have hfin : Set.Finite {w : HeightOneSpectrum (𝓞 L) | contractPlace F L w ∈ S_F} := by
    have hsub : {w : HeightOneSpectrum (𝓞 L) | contractPlace F L w ∈ S_F} ⊆
        (fun w : HeightOneSpectrum (𝓞 L) => w.asIdeal) ⁻¹'
          ((UniqueFactorizationMonoid.normalizedFactors I).toFinset : Set (Ideal (𝓞 L))) := by
      intro w hw
      have hbw : b ∈ w.asIdeal := by
        have hmem : ringOfIntegersMap F L (a (contractPlace F L w)) ∈ w.asIdeal :=
          (Classical.choose_spec (ha (contractPlace F L w))).1
        have hdvd : ringOfIntegersMap F L (a (contractPlace F L w)) ∣ b :=
          Finset.dvd_prod_of_mem _ hw
        rcases hdvd with ⟨c, hc⟩
        rw [hc]
        exact w.asIdeal.mul_mem_right c hmem
      have hIw : I ≤ w.asIdeal := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hbw)
      have hdvdI : w.asIdeal ∣ I := Ideal.dvd_iff_le.mpr hIw
      have hirr : Irreducible w.asIdeal :=
        (Ideal.prime_of_isPrime w.ne_bot w.isPrime).irreducible
      obtain ⟨q, hq_mem, hq_assoc⟩ :=
        UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hI0 hirr hdvdI
      have hq_eq : q = w.asIdeal :=
        le_antisymm (Ideal.dvd_iff_le.mp hq_assoc.dvd) (Ideal.dvd_iff_le.mp hq_assoc.symm.dvd)
      rw [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
      rwa [← hq_eq]
    have hfin_pre : Set.Finite ((fun w : HeightOneSpectrum (𝓞 L) => w.asIdeal) ⁻¹'
        ((UniqueFactorizationMonoid.normalizedFactors I).toFinset : Set (Ideal (𝓞 L)))) :=
      ((UniqueFactorizationMonoid.normalizedFactors I).toFinset.finite_toSet).preimage
        (fun x _ y _ hxy => HeightOneSpectrum.ext hxy)
    exact hfin_pre.subset hsub
  exact ⟨hfin.toFinset, fun w hw hmem => hw (hfin.mem_toFinset.mpr hmem)⟩

/-! ### 5. Elementary `HeckeChar` Group Identities -/

theorem heckeChar_ext {F : Type*} [Field F] [NumberField F] {χ₁ χ₂ : HeckeChar F}
    (h : ∀ x, χ₁ x = χ₂ x) : χ₁ = χ₂ := by
  cases χ₁; cases χ₂; congr 1; exact MonoidHom.ext h

theorem heckeChar_npow_one {F : Type*} [Field F] [NumberField F] (χ : HeckeChar F) :
    χ.npow 1 = χ :=
  heckeChar_ext fun x => by simp [HeckeChar.npow, HeckeChar.mul, trivialHeckeChar]

theorem heckeChar_inv_inv {F : Type*} [Field F] [NumberField F] (χ : HeckeChar F) :
    χ.inv.inv = χ :=
  heckeChar_ext fun x => by simp [HeckeChar.inv]

theorem heckeChar_mul_inv_self {F : Type*} [Field F] [NumberField F] (χ : HeckeChar F) :
    (χ.mul χ.inv).IsTrivial := fun x => by
  change χ x * (χ x)⁻¹ = 1; exact mul_inv_cancel _

theorem heckeChar_inv_mul_self {F : Type*} [Field F] [NumberField F] (χ : HeckeChar F) :
    (χ.inv.mul χ).IsTrivial := fun x => by
  change (χ x)⁻¹ * χ x = 1; exact inv_mul_cancel _

/-! ### 6. Own-Paper Proof Bridges: Split Base Change Irreducibility (§§4.2, 5.4) & Quadratic Self-Twist Transfer (§5.3) -/

/-- The paper, §§4.2 & 5.4 (proved in Lean from `RepAlgebra.irreducible_of_transitive_distinct_irred_blocks`):
if `BC_{L/F}(R)` splits into `ℓ` pairwise non-isomorphic `Gal(L/F)`-conjugate cusps whose
attached `G_L`-representations `ρ_sub i` are all irreducible, then `ρ` is irreducible on `G_F`! -/
theorem irreducible_of_split_bc
    (hG : GaloisAttachmentInputs)
    {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    {ℓ n : ℕ} (hn : 0 < n) (hdvd : ℓ ∣ n) {η : HeckeChar F}
    {V_R W_R : Submodule ℂ (AdelicGL F n → ℂ)} {t : ℝ}
    {V_sub W_sub : Fin ℓ → Submodule ℂ (AdelicGL L (n / ℓ) → ℂ)} {t_sub : ℝ}
    (hcyc : IsPrimeCyclicExtension F L ℓ η)
    (ht_sub : t_sub = t + ((n / ℓ : ℝ) - (n : ℝ)) / 2)
    (hsplit : IsBaseChangeSplit F L ℓ n V_R W_R V_sub W_sub)
    {p : ℕ} [Fact p.Prime] {ι : AlgebraicClosure ℚ_[p] ≃+* ℂ}
    {ρ : AlgClGaloisRep F p n} {ρ_sub : Fin ℓ → AlgClGaloisRep L p (n / ℓ)}
    (hatt : IsAttachedMember F n V_R W_R t p ι ρ)
    (hatt_sub : ∀ i, IsAttachedMember L (n / ℓ) (V_sub i) (W_sub i) t_sub p ι (ρ_sub i))
    (hirr_sub : ∀ i, IsIrreducible (ρ_sub i)) :
    IsIrreducible ρ := by
  let H_L : Subgroup (AbsGal F) :=
    (Field.absoluteGaloisGroup.map (algebraMap F L)).toMonoidHom.range
  obtain ⟨U, hsub, hindep, hspan, hiso_sub, hnoniso, htrans⟩ :=
    hG.attached_unique_and_bc.2.2.2 F L ℓ n η V_R W_R t V_sub W_sub t_sub p ι ρ ρ_sub
      hcyc hdvd ht_sub hsplit hatt hatt_sub
  refine irreducible_of_transitive_distinct_irred_blocks hn ρ.toGL H_L U hindep hspan ?_ hnoniso htrans
  intro i
  obtain ⟨f, hf⟩ := hiso_sub i
  refine ⟨hsub i, ?_, ?_⟩
  · intro hbot
    have hpos : 0 < n / ℓ := (hirr_sub i).1
    let e0 : Fin (n / ℓ) → AlgebraicClosure ℚ_[p] := Pi.single ⟨0, hpos⟩ 1
    have he0 : e0 ≠ 0 := fun h => by
      have := congr_fun h ⟨0, hpos⟩; simp [e0] at this
    have hfe0 : (f e0).1 = 0 := by
      have hmem : (f e0).1 ∈ (⊥ : Submodule (AlgebraicClosure ℚ_[p]) (Fin n → AlgebraicClosure ℚ_[p])) := by
        rw [← hbot]; exact (f e0).2
      simpa using hmem
    exact he0 (f.injective (Subtype.ext (by rw [hfe0, map_zero]; rfl)))
  · intro A hAU hAsub
    let A' : Submodule (AlgebraicClosure ℚ_[p]) (Fin (n / ℓ) → AlgebraicClosure ℚ_[p]) :=
      (A.comap (U i).subtype).comap f.toLinearMap
    have hA'_sub : IsSubrep (ρ_sub i).toGL ⊤ A' := by
      intro h _ x hx
      change (f (Matrix.mulVec ((ρ_sub i).toGL h).val x)).1 ∈ A
      rw [hf h x]
      exact hAsub ((Field.absoluteGaloisGroup.map (algebraMap F L)).toMonoidHom h) ⟨h, rfl⟩ _ hx
    rcases (hirr_sub i).2 A' hA'_sub with hbot | htop
    · left
      rw [Submodule.eq_bot_iff]
      intro v hv
      let u : U i := ⟨v, hAU hv⟩
      have hmem : f.symm u ∈ A' := by
        change (f (f.symm u)).1 ∈ A
        simpa [u] using hv
      rw [hbot, Submodule.mem_bot] at hmem
      have hu0 : u = 0 := by
        have := congrArg f hmem; simpa using this
      exact congrArg Subtype.val hu0
    · right
      refine le_antisymm hAU fun v hv => ?_
      let u : U i := ⟨v, hv⟩
      have hmem : f.symm u ∈ A' := htop ▸ trivial
      change (f (f.symm u)).1 ∈ A at hmem
      simpa [u] using hmem

/-- Pure-Mathlib lemma: for a `4 × 4` matrix `A` over a field `K`, `charpoly (-A) = (charpoly A).comp (-X)`. -/
theorem charpoly_neg_fin4 {K : Type*} [Field K] (A : Matrix (Fin 4) (Fin 4) K) :
    Matrix.charpoly (-A) = (Matrix.charpoly A).comp (-Polynomial.X) := by
  let φ : Polynomial K →+* Polynomial K := Polynomial.compRingHom (-Polynomial.X)
  have hφ : ∀ p : Polynomial K, φ p = p.comp (-Polynomial.X) := fun _ => rfl
  have h1 : Matrix.charmatrix (-A) = (-1 : Polynomial K) • φ.mapMatrix (Matrix.charmatrix A) := by
    apply Matrix.ext; intro i j
    simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, hφ,
      Matrix.neg_apply, map_neg]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
      ring
    · simp only [hij, ↓reduceIte, zero_sub, Polynomial.neg_comp, Polynomial.C_comp]
      ring
  change (Matrix.charmatrix (-A)).det = φ (Matrix.charmatrix A).det
  rw [h1, Matrix.det_smul, Fintype.card_fin]
  have hpow : (-1 : Polynomial K) ^ 4 = 1 := by norm_num
  rw [hpow, one_mul, RingHom.map_det]

/-- The paper, Section 5.3 (proved in Lean via CFT + `charpoly` matching + `[Co]` GSMO):
a finite-index nontrivial quadratic Galois self-twist `U ≃ η_gal ⊗ U` on a rank-4 attached member `U`
of a unitary cuspidal `P` transfers to a quadratic automorphic self-twist `P ⊗ η_quad ≃ P`! -/
theorem quad_selftwist_automorphic_of_galois
    (hL : AutomorphicLInputs) (hG : GaloisAttachmentInputs)
    {F : Type} [Field F] [NumberField F]
    {V_P W_P : Submodule ℂ (AdelicGL F 4 → ℂ)} {t₄ : ℝ}
    (hP_cusp : IsCuspidalAutomorphicRep F 4 V_P W_P)
    (hP_unit : IsUnitaryAutomorphicRep F 4 V_P W_P)
    {p : ℕ} [Fact p.Prime] {ι : AlgebraicClosure ℚ_[p] ≃+* ℂ}
    {U : AlgClGaloisRep F p 4}
    (hU_att : IsAttachedMember F 4 V_P W_P t₄ p ι U)
    {η_gal : AbsGal F →* (AlgebraicClosure ℚ_[p])ˣ}
    (hquad : ∀ g : AbsGal F, η_gal g = 1 ∨ η_gal g = -1)
    (hnt : ∃ g : AbsGal F, η_gal g = -1)
    (hopen : IsOpen (η_gal.ker : Set (AbsGal F)))
    (hfin : η_gal.ker.FiniteIndex)
    (P_mat : GL (Fin 4) (AlgebraicClosure ℚ_[p]))
    (hP_int : ∀ g : AbsGal F,
      P_mat.val * (U.toGL g).val = ((η_gal g : AlgebraicClosure ℚ_[p]) • (U.toGL g).val) * P_mat.val) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (η_quad : HeckeChar F),
      IsPrimeCyclicExtension F L 2 η_quad ∧
      IsAutomorphicIso F 4 (twistSubmodule η_quad V_P) (twistSubmodule η_quad W_P) V_P W_P := by
  classical
  obtain ⟨L, _, _, _, η_quad, hcyc, hη_unit, _, _, S_η, _, hS_η⟩ :=
    hG.galois_cft_and_dual_bridge.2.1 F p ι η_gal hquad hnt hopen hfin
  obtain ⟨_, S_P, α_P, _, _, hαP_sat, _⟩ :=
    hL.cuspidal_satake_basics.1 F 4 V_P W_P hP_cusp hP_unit
  rcases hU_att with ⟨_, S_U, _, hS_U⟩
  let S : Finset (HeightOneSpectrum (𝓞 F)) := S_P ∪ S_U ∪ S_η
  have hPtw := (hL.twist_dual_compat.2.2.1 F 4 V_P W_P hP_cusp hP_unit).2.2.2 η_quad hη_unit
  let α_tw : SatakeFamily F 4 := fun v i => heckeLocalVal F η_quad v * α_P v i
  have hα_tw_sat : IsSatakeFamilyOf F 4 (twistSubmodule η_quad V_P) (twistSubmodule η_quad W_P) S α_tw := by
    intro v hv
    have hvP : v ∉ S_P := fun h => hv (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hvη : v ∉ S_η := fun h => hv (Finset.mem_union_right _ h)
    exact hPtw.2.2 v (α_P v) (hS_η v hvη).1 (hαP_sat v hvP)
  have hα_P_sat' : IsSatakeFamilyOf F 4 V_P W_P S α_P := fun v hv =>
    hαP_sat v (fun h => hv (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
  refine ⟨L, ‹_›, ‹_›, ‹_›, η_quad, hcyc,
    hL.isobaric_uniqueness.1 F 4 (twistSubmodule η_quad V_P) (twistSubmodule η_quad W_P) V_P W_P
      S α_tw α_P hPtw.1 hPtw.2.1 hP_cusp hP_unit hα_tw_sat hα_P_sat' ?_⟩
  intro v hv
  have hvP : v ∉ S_P := fun h => hv (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hvU : v ∉ S_U := fun h => hv (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hvη : v ∉ S_η := fun h => hv (Finset.mem_union_right _ h)
  obtain ⟨w, σ, hw, hσ⟩ := hG.galois_cft_and_dual_bridge.2.2 F v
  have hηv : ι (η_gal σ : AlgebraicClosure ℚ_[p]) = heckeLocalVal F η_quad v :=
    ((hS_η v hvη).2 w hw).2 σ hσ
  rcases hquad σ with h1 | hm1
  · have hv1 : heckeLocalVal F η_quad v = 1 := by
      rw [← hηv, h1, Units.val_one, map_one]
    simp [α_tw, hv1]
  · have hvm1 : heckeLocalVal F η_quad v = -1 := by
      rw [← hηv, hm1, Units.val_neg, Units.val_one, map_neg, map_one]
    -- `A` and `-A` are conjugate by `P_mat`, so `A.charpoly = (-A).charpoly = (A.charpoly).comp (-X)`!
    let A := (U.toGL σ).val
    have hconj : P_mat.val * A * P_mat⁻¹.val = -A := by
      have h0 := hP_int σ
      rw [hm1, Units.val_neg, Units.val_one, neg_smul, one_smul] at h0
      calc P_mat.val * A * P_mat⁻¹.val
          = (-A * P_mat.val) * P_mat⁻¹.val := by rw [h0]
        _ = -A := by rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    have hcp_eq : Matrix.charpoly A = (Matrix.charpoly A).comp (-Polynomial.X) := by
      rw [← charpoly_neg_fin4 A, ← hconj]
      calc Matrix.charpoly A
          = Matrix.charpoly (P_mat⁻¹.val * (P_mat.val * A)) := by
              rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
        _ = Matrix.charpoly (P_mat.val * A * P_mat⁻¹.val) := Matrix.charpoly_mul_comm _ _
    have hcp_map := (hS_U v hvU).2.2 (α_P v) (hαP_sat v hvP) w hw σ hσ
    let h_sh : ℝ := t₄ + (1 - ((4 : ℕ) : ℝ)) / 2
    let qh : ℂ := (placeNorm F v : ℂ) ^ (-h_sh : ℂ)
    have hq_pos : 0 < (placeNorm F v : ℝ) := by
      have hram := (hL.ramanujan_fin F 4 V_P W_P hP_cusp hP_unit v (α_P v) (hαP_sat v hvP)).1
      linarith
    have hqh0 : qh ≠ 0 := by
      change (placeNorm F v : ℂ) ^ (-h_sh : ℂ) ≠ 0
      rw [Ne, Complex.cpow_eq_zero_iff]
      intro h0
      exact (ne_of_gt hq_pos) (by exact_mod_cast h0.1)
    -- Map `hcp_eq` under `ι`: `∏ (X - qh * α_i) = (∏ (X - qh * α_i)).comp (-X) = ∏ (X - qh * (-α_i))`!
    have hpoly_eq : (∏ i : Fin 4, (Polynomial.X - Polynomial.C (qh * α_P v i))) =
        ∏ i : Fin 4, (Polynomial.X - Polynomial.C (qh * (-α_P v i))) := by
      have hmap_comp : ((Matrix.charpoly A).comp (-Polynomial.X)).map ι.toRingHom =
          ((Matrix.charpoly A).map ι.toRingHom).comp (-Polynomial.X) := by
        rw [Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X]
      have h1 : (∏ i : Fin 4, (Polynomial.X - Polynomial.C (qh * α_P v i))) =
          (∏ i : Fin 4, (Polynomial.X - Polynomial.C (qh * α_P v i))).comp (-Polynomial.X) := by
        rw [← hcp_map, ← hmap_comp, ← hcp_eq]
      rw [h1, Polynomial.prod_comp]
      have hterm : ∀ i : Fin 4,
          (Polynomial.X - Polynomial.C (qh * α_P v i)).comp (-Polynomial.X) =
            (-1 : Polynomial ℂ) * (Polynomial.X - Polynomial.C (qh * (-α_P v i))) := fun i => by
        simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, mul_neg, map_neg]
        ring
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have h4 : (-1 : Polynomial ℂ) ^ 4 = 1 := by norm_num
      rw [h4, one_mul]
    -- Compare `Polynomial.roots` on both sides and cancel `qh ≠ 0`!
    have hroots : ∀ f : Fin 4 → ℂ,
        (∏ i : Fin 4, (Polynomial.X - Polynomial.C (f i))).roots = stdSpectrum f := fun f => by
      have hne : (∏ i : Fin 4, (Polynomial.X - Polynomial.C (f i))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero (f i)
      rw [Polynomial.roots_prod _ _ hne]
      simp_rw [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
      unfold stdSpectrum
      have huniv : (Finset.univ : Finset (Fin 4)).val =
          (0 : Fin 4) ::ₘ (1 : Fin 4) ::ₘ (2 : Fin 4) ::ₘ (3 : Fin 4) ::ₘ 0 := by decide
      rw [huniv]
      simp only [Multiset.map_cons, Multiset.map_zero, List.ofFn_succ, List.ofFn_zero,
        Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc]
      rfl
    have hspec_qh : stdSpectrum (fun i => qh * α_P v i) = stdSpectrum (fun i => qh * (-α_P v i)) := by
      rw [← hroots, ← hroots, hpoly_eq]
    have hmap_qh : ∀ f : Fin 4 → ℂ,
        stdSpectrum (fun i => qh * f i) = (stdSpectrum f).map (qh * ·) := fun f => by
      unfold stdSpectrum; rw [Multiset.map_coe, List.map_ofFn]; rfl
    rw [hmap_qh, hmap_qh] at hspec_qh
    have hstd_neg : stdSpectrum (α_P v) = stdSpectrum (fun i => -α_P v i) :=
      Multiset.map_injective (mul_right_injective₀ hqh0) hspec_qh
    have hα_tw_eq : α_tw v = fun i => -α_P v i := funext fun i => by simp [α_tw, hvm1]
    rw [hα_tw_eq, hstd_neg]

end P102_1D.TheoremBHelpers
