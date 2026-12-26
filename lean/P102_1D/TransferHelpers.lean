-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import P102_1D.AutomorphicGL
public import P102_1D.PartialLFunctions
public import P102_1D.GaloisReps
public import P102_1D.GSpin6AndTransfers

@[expose] public section

/-!
# Pure-Mathlib Structural Helpers for Stage 1 (Theorems B and C)

Unconditional lemmas (completely proved, no custom axioms):
- Equivalence relation properties of `IsAutomorphicIso`;
- Semisimple dimension-splitting lemmas in ranks `2`, `3`, and `4`:
  - reducible semisimple 2D or 3D representation has a `1`-dimensional line (`HasLineOn ρ ⊤`);
  - reducible semisimple 4D representation with no line splits as two complementary planes `W ⊕ B`;
- Powering identities `stdSpectrum_pow`, `ext2Spectrum_pow`, `twistSpectrum_pow` (used for
  base-change persistence of `IsTwistedExtSquareTransfer` in Theorem B §5.4);
- Exact `s ↦ s + e` Euler-factor shift identity for real norm twists (`localEulerFactor_shift`,
  used for modulus-exponent elimination in Prop 3.2, §7.1, §8.1).
-/

noncomputable section

open Finset Multiset IsDedekindDomain NumberField
open P102_1D.Automorphic P102_1D.LFunctions P102_1D.Galois P102_1D.GSpin6

namespace P102_1D.Transfer

/-! ### 1. Equivalence Relation Properties of `IsAutomorphicIso` -/

theorem isAutomorphicIso_symm {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {V₁ W₁ V₂ W₂ : Submodule ℂ (AdelicGL F n → ℂ)}
    (h : IsAutomorphicIso F n V₁ W₁ V₂ W₂) :
    IsAutomorphicIso F n V₂ W₂ V₁ W₁ := by
  rcases h with ⟨hV₁, hW₁, hle₁, hV₂, hW₂, hle₂, f, hfin, hinf, hlie⟩
  refine ⟨hV₂, hW₂, hle₂, hV₁, hW₁, hle₁, f.symm, ?_, ?_, ?_⟩
  · intro g φ hφ ψ hψ heq
    have h1 : f (Submodule.Quotient.mk ψ) = Submodule.Quotient.mk φ :=
      (f.symm_apply_eq.mp heq).symm
    exact f.symm_apply_eq.mpr (hfin g ψ hψ φ hφ h1).symm
  · intro k hk φ hφ ψ hψ heq
    have h1 : f (Submodule.Quotient.mk ψ) = Submodule.Quotient.mk φ :=
      (f.symm_apply_eq.mp heq).symm
    exact f.symm_apply_eq.mpr (hinf k hk ψ hψ φ hφ h1).symm
  · intro v X φ hφ ψ hψ heq
    have h1 : f (Submodule.Quotient.mk ψ) = Submodule.Quotient.mk φ :=
      (f.symm_apply_eq.mp heq).symm
    exact f.symm_apply_eq.mpr (hlie v X ψ hψ φ hφ h1).symm

/-! ### 2. Semisimple Dimension-Splitting Lemmas in Ranks 2, 3, and 4 -/

/-- A reducible 2-dimensional Galois representation has a 1-dimensional subrepresentation. -/
theorem hasLineOn_of_not_irreducible_two {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    (ρ : AlgClGaloisRep F p 2) (hred : ¬ IsIrreducible ρ) :
    HasLineOn ρ ⊤ := by
  have h1 : ¬ ∀ W : Submodule (AlgebraicClosure ℚ_[p]) (Fin 2 → AlgebraicClosure ℚ_[p]),
      IsSubrep ρ.toGL ⊤ W → W = ⊥ ∨ W = ⊤ := fun hall => hred ⟨by omega, hall⟩
  push Not at h1
  obtain ⟨W, hWsub, hWbot, hWtop⟩ := h1
  have hdim_tot : Module.finrank (AlgebraicClosure ℚ_[p])
      (Fin 2 → AlgebraicClosure ℚ_[p]) = 2 := by simp
  have hpos : 0 < Module.finrank (AlgebraicClosure ℚ_[p]) W := by
    by_contra h0
    have hz : Module.finrank (AlgebraicClosure ℚ_[p]) W = 0 := by omega
    exact hWbot (Submodule.finrank_eq_zero.mp hz)
  have hlt : Module.finrank (AlgebraicClosure ℚ_[p]) W < 2 := by
    have hle : Module.finrank (AlgebraicClosure ℚ_[p]) W ≤ 2 :=
      (Submodule.finrank_le W).trans_eq hdim_tot
    by_contra hge
    have heq : Module.finrank (AlgebraicClosure ℚ_[p]) W = 2 := by omega
    exact hWtop (Submodule.eq_top_of_finrank_eq (heq.trans hdim_tot.symm))
  exact ⟨W, hWsub, by omega⟩

/-- A reducible semisimple 3-dimensional Galois representation has a 1-dimensional subrepresentation. -/
theorem hasLineOn_of_not_irreducible_three {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    (ρ : AlgClGaloisRep F p 3) (hss : IsSemisimple ρ) (hred : ¬ IsIrreducible ρ) :
    HasLineOn ρ ⊤ := by
  have h1 : ¬ ∀ W : Submodule (AlgebraicClosure ℚ_[p]) (Fin 3 → AlgebraicClosure ℚ_[p]),
      IsSubrep ρ.toGL ⊤ W → W = ⊥ ∨ W = ⊤ := fun hall => hred ⟨by omega, hall⟩
  push Not at h1
  obtain ⟨W, hWsub, hWbot, hWtop⟩ := h1
  have hdim_tot : Module.finrank (AlgebraicClosure ℚ_[p])
      (Fin 3 → AlgebraicClosure ℚ_[p]) = 3 := by simp
  have hpos : 0 < Module.finrank (AlgebraicClosure ℚ_[p]) W := by
    by_contra h0
    exact hWbot (Submodule.finrank_eq_zero.mp (by omega))
  have hlt : Module.finrank (AlgebraicClosure ℚ_[p]) W < 3 := by
    have hle : Module.finrank (AlgebraicClosure ℚ_[p]) W ≤ 3 :=
      (Submodule.finrank_le W).trans_eq hdim_tot
    by_contra hge
    exact hWtop (Submodule.eq_top_of_finrank_eq ((by omega : _ = 3).trans hdim_tot.symm))
  by_cases hdim1 : Module.finrank (AlgebraicClosure ℚ_[p]) W = 1
  · exact ⟨W, hWsub, hdim1⟩
  · obtain ⟨W', hW'sub, hcompl⟩ := hss W hWsub
    have hadd := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [hdim_tot] at hadd
    exact ⟨W', hW'sub, by omega⟩

/-- A reducible semisimple 4-dimensional Galois representation with no 1-dimensional subrep
splits as a direct sum of two complementary 2-dimensional subrepresentations `W ⊕ B`. -/
theorem split_two_planes_of_rank4_no_line {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    (ρ : AlgClGaloisRep F p 4) (hss : IsSemisimple ρ)
    (hred : ¬ IsIrreducible ρ) (hnoline : ¬ HasLineOn ρ ⊤) :
    ∃ W B : Submodule (AlgebraicClosure ℚ_[p]) (Fin 4 → AlgebraicClosure ℚ_[p]),
      IsSubrep ρ.toGL ⊤ W ∧ IsSubrep ρ.toGL ⊤ B ∧ IsCompl W B ∧
      Module.finrank (AlgebraicClosure ℚ_[p]) W = 2 ∧
      Module.finrank (AlgebraicClosure ℚ_[p]) B = 2 := by
  have h1 : ¬ ∀ W : Submodule (AlgebraicClosure ℚ_[p]) (Fin 4 → AlgebraicClosure ℚ_[p]),
      IsSubrep ρ.toGL ⊤ W → W = ⊥ ∨ W = ⊤ := fun hall => hred ⟨by omega, hall⟩
  push Not at h1
  obtain ⟨W, hWsub, hWbot, hWtop⟩ := h1
  have hdim_tot : Module.finrank (AlgebraicClosure ℚ_[p])
      (Fin 4 → AlgebraicClosure ℚ_[p]) = 4 := by simp
  have hpos : 0 < Module.finrank (AlgebraicClosure ℚ_[p]) W := by
    by_contra h0
    exact hWbot (Submodule.finrank_eq_zero.mp (by omega))
  have hlt : Module.finrank (AlgebraicClosure ℚ_[p]) W < 4 := by
    have hle : Module.finrank (AlgebraicClosure ℚ_[p]) W ≤ 4 :=
      (Submodule.finrank_le W).trans_eq hdim_tot
    by_contra hge
    exact hWtop (Submodule.eq_top_of_finrank_eq ((by omega : _ = 4).trans hdim_tot.symm))
  obtain ⟨B, hBsub, hcompl⟩ := hss W hWsub
  have hadd := Submodule.finrank_add_eq_of_isCompl hcompl
  rw [hdim_tot] at hadd
  have hW_ne1 : Module.finrank (AlgebraicClosure ℚ_[p]) W ≠ 1 :=
    fun h => hnoline ⟨W, hWsub, h⟩
  have hB_ne1 : Module.finrank (AlgebraicClosure ℚ_[p]) B ≠ 1 :=
    fun h => hnoline ⟨B, hBsub, h⟩
  exact ⟨W, B, hWsub, hBsub, hcompl, by omega, by omega⟩

/-! ### 3. Powering Identities for Satake Spectra (Base-Change Persistence) -/

theorem stdSpectrum_pow {n : ℕ} (α : Fin n → ℂ) (f : ℕ) :
    stdSpectrum (fun i => (α i) ^ f) = (stdSpectrum α).map (· ^ f) := by
  unfold stdSpectrum
  change Multiset.ofList (List.ofFn fun i => α i ^ f) = Multiset.map (· ^ f) (Multiset.ofList (List.ofFn α))
  rw [Multiset.map_coe, List.map_ofFn]
  rfl

theorem ext2Spectrum_pow {n : ℕ} (β : Fin n → ℂ) (f : ℕ) :
    ext2Spectrum (fun i => (β i) ^ f) = (ext2Spectrum β).map (· ^ f) := by
  unfold ext2Spectrum
  rw [Multiset.map_map]
  congr 1; ext p; simp [mul_pow]

theorem twistSpectrum_pow (c : ℂ) (U : Multiset ℂ) (f : ℕ) :
    twistSpectrum (c ^ f) (U.map (· ^ f)) = (twistSpectrum c U).map (· ^ f) := by
  unfold twistSpectrum
  rw [Multiset.map_map, Multiset.map_map]
  congr 1; ext a; simp [mul_pow]

/-! ### 4. Euler-Factor Shift Identity for Real Norm Twists (`s ↦ s + e`) -/

/-- Multiplying every Satake parameter by `q^{-e}` shifts the local Euler factor from `s` to
`s + e` (the paper §2.3, §3.2, §7.1, §8.1). -/
theorem localEulerFactor_shift (U : Multiset ℂ) (c : ℂ) (q : ℕ) (hq : 0 < q) (e : ℝ) (s : ℂ) :
    localEulerFactor (twistSpectrum (c * (q : ℂ) ^ (-e : ℂ)) U) q s =
      localEulerFactor (twistSpectrum c U) q (s + (e : ℂ)) := by
  unfold localEulerFactor twistSpectrum
  rw [Multiset.map_map, Multiset.map_map]
  congr 1
  congr 1
  ext a
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  have hpow : (q : ℂ) ^ (-e : ℂ) * (q : ℂ) ^ (-s) = (q : ℂ) ^ (-(s + (e : ℂ))) := by
    rw [← Complex.cpow_add _ _ hq0]
    congr 1; ring
  simp only [Function.comp_apply]
  congr 1; congr 1
  calc c * (q : ℂ) ^ (-e : ℂ) * a * (q : ℂ) ^ (-s)
      = (c * a) * ((q : ℂ) ^ (-e : ℂ) * (q : ℂ) ^ (-s)) := by ring
    _ = (c * a) * (q : ℂ) ^ (-(s + (e : ℂ))) := by rw [hpow]

end P102_1D.Transfer
