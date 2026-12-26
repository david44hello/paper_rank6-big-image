-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import P102_1D.Section678_AnalyticTests
public import P102_1D.Perm4AndWeights
public import P102_1D.Stage2Algebra
public import Rank6BigImage.Paper.Statements

@[expose] public section

/-!
# Complete Proofs of Proposition 6.1 and Theorem C(2), C(3), C(4) (Sections 4.4, 6, 7, 8)

Proves `sec4_4_ternary_is_sl3`, `sec6_1_irred_is_strongly_irred`, `prop6_1_full`,
`sec6_3_sym5_sl2_forces_all_irred`, `sec8_2_cyclic_descent_multiplier`, `tower_descend_multiplier`,
`theoremC2_full`, `theoremC3_full`, `theoremC4_full`, and `theoremC_full : TheoremC_Statement`
with complete proofs and no custom axioms.
-/

noncomputable section

open Finset IsDedekindDomain NumberField
open P102_1D.Automorphic P102_1D.LFunctions P102_1D.Galois P102_1D.External
  P102_1D.Helpers P102_1D.Transfer P102_1D.AutoHelpers P102_1D.Weights
  P102_1D.Stage2Algebra P102_1D.TheoremBHelpers P102_1D.TheoremC P102_1D.Section4
  P102_1D.Section678 Rank6BigImage

namespace P102_1D.Section678

/-! ### 1. Pure-Mathlib Partition Classification & Subrepresentation Extraction -/

/-- Any `G_F`-subrepresentation of a semisimple representation `ρ` has a `G_F`-stable complement
inside any larger `G_F`-subrepresentation `B`. -/
theorem semisimple_subrep_compl {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] {n : ℕ}
    {ρ : AlgClGaloisRep F p n} (hss : IsSemisimple ρ)
    {U B : Submodule (AlgebraicClosure ℚ_[p]) (Fin n → AlgebraicClosure ℚ_[p])}
    (hUB : U ≤ B) (hU : IsSubrep ρ.toGL ⊤ U) (hB : IsSubrep ρ.toGL ⊤ B) :
    ∃ C : Submodule (AlgebraicClosure ℚ_[p]) (Fin n → AlgebraicClosure ℚ_[p]),
      C ≤ B ∧ IsSubrep ρ.toGL ⊤ C ∧ Disjoint U C ∧ U ⊔ C = B := by
  obtain ⟨U', hU', hcompl⟩ := hss U hU
  refine ⟨B ⊓ U', inf_le_left, ?_, ?_, ?_⟩
  · intro g hg v hv
    exact ⟨hB g hg v hv.1, hU' g hg v hv.2⟩
  · exact hcompl.disjoint.mono_right inf_le_right
  · rw [inf_comm B U', ← sup_inf_assoc_of_le U' hUB, hcompl.sup_eq_top, top_inf_eq]

/-- Every nonzero `G_F`-subrepresentation `B` of `ρ` contains an irreducible `G_F`-subrepresentation. -/
theorem exists_irred_subrep_le {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] {n : ℕ}
    {ρ : AlgClGaloisRep F p n}
    {B : Submodule (AlgebraicClosure ℚ_[p]) (Fin n → AlgebraicClosure ℚ_[p])}
    (hB : IsSubrep ρ.toGL ⊤ B) (hBne : B ≠ ⊥) :
    ∃ A : Submodule (AlgebraicClosure ℚ_[p]) (Fin n → AlgebraicClosure ℚ_[p]),
      A ≤ B ∧ TheoremC.IsIrreducibleSubrep ρ.toGL ⊤ A := by
  classical
  have hex : ∃ d : ℕ, 0 < d ∧ ∃ A : Submodule (AlgebraicClosure ℚ_[p]) (Fin n → AlgebraicClosure ℚ_[p]),
      A ≤ B ∧ IsSubrep ρ.toGL ⊤ A ∧ Module.finrank (AlgebraicClosure ℚ_[p]) A = d := by
    refine ⟨Module.finrank (AlgebraicClosure ℚ_[p]) B, ?_, B, le_rfl, hB, rfl⟩
    by_contra h0
    exact hBne (Submodule.finrank_eq_zero.mp (by omega))
  let d := Nat.find hex
  obtain ⟨hd_pos, A, hAB, hAsub, hAdim⟩ := Nat.find_spec hex
  refine ⟨A, hAB, hAsub, fun hbot => by rw [hbot, finrank_bot] at hAdim; omega, fun U hUA hUsub => ?_⟩
  by_cases hUbot : U = ⊥
  · exact Or.inl hUbot
  · right
    have hUpos : 0 < Module.finrank (AlgebraicClosure ℚ_[p]) U := by
      by_contra h0; exact hUbot (Submodule.finrank_eq_zero.mp (by omega))
    have hUle : Module.finrank (AlgebraicClosure ℚ_[p]) U ≤ d :=
      (Submodule.finrank_mono hUA).trans_eq hAdim
    have hUge : d ≤ Module.finrank (AlgebraicClosure ℚ_[p]) U :=
      Nat.find_min' hex ⟨hUpos, U, hUA.trans hAB, hUsub, rfl⟩
    exact Submodule.eq_of_le_of_finrank_eq hUA (by omega)

/-- Extract a concrete matrix representation `ρW : AbsGal F →* GL (Fin d) K` on any
`d`-dimensional `G_F`-subrepresentation `W ≤ K^n`. -/
theorem subrep_matrix_rep {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] {n d : ℕ}
    (ρ : AlgClGaloisRep F p n)
    (W : Submodule (AlgebraicClosure ℚ_[p]) (Fin n → AlgebraicClosure ℚ_[p]))
    (hW : IsSubrep ρ.toGL ⊤ W) (hdim : Module.finrank (AlgebraicClosure ℚ_[p]) W = d) :
    ∃ (ρW : AbsGal F →* GL (Fin d) (AlgebraicClosure ℚ_[p]))
      (e : (Fin d → AlgebraicClosure ℚ_[p]) ≃ₗ[AlgebraicClosure ℚ_[p]] W),
      ∀ (g : AbsGal F) (x : Fin d → AlgebraicClosure ℚ_[p]),
        (e (Matrix.mulVec (ρW g).val x)).1 = Matrix.mulVec (ρ.toGL g).val (e x).1 := by
  let K := AlgebraicClosure ℚ_[p]
  let bW : Module.Basis (Fin d) K W := (Module.finBasisOfFinrankEq K W hdim)
  let e : (Fin d → K) ≃ₗ[K] W := bW.equivFun.symm
  let act (g : AbsGal F) : W →ₗ[K] W :=
    LinearMap.restrict (Matrix.mulVecLin (ρ.toGL g).val) (fun v hv => hW g trivial v hv)
  let toMat (g : AbsGal F) : Matrix (Fin d) (Fin d) K :=
    LinearMap.toMatrix' (e.symm.toLinearMap.comp ((act g).comp e.toLinearMap))
  have hact_mul : ∀ g₁ g₂ : AbsGal F, act (g₁ * g₂) = (act g₁).comp (act g₂) := by
    intro g₁ g₂
    refine LinearMap.ext fun ⟨v, hv⟩ => Subtype.ext ?_
    change Matrix.mulVec (ρ.toGL (g₁ * g₂)).val v =
      Matrix.mulVec (ρ.toGL g₁).val (Matrix.mulVec (ρ.toGL g₂).val v)
    rw [map_mul, Units.val_mul, Matrix.mulVec_mulVec]
  have hact_one : act 1 = LinearMap.id := by
    refine LinearMap.ext fun ⟨v, hv⟩ => Subtype.ext ?_
    change Matrix.mulVec (ρ.toGL 1).val v = v; rw [map_one]; simp
  have htoMat_mul : ∀ g₁ g₂ : AbsGal F, toMat (g₁ * g₂) = toMat g₁ * toMat g₂ := by
    intro g₁ g₂
    simp only [toMat, ← LinearMap.toMatrix'_comp]
    congr 1; ext x
    simp [hact_mul]
  have htoMat_one : toMat 1 = 1 := by
    simp only [toMat, hact_one, LinearMap.id_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]
  let ρW : AbsGal F →* GL (Fin d) K :=
    { toFun := fun g =>
        ⟨toMat g, toMat g⁻¹,
         by rw [← htoMat_mul, mul_inv_cancel, htoMat_one],
         by rw [← htoMat_mul, inv_mul_cancel, htoMat_one]⟩
      map_one' := Units.ext htoMat_one
      map_mul' := fun g₁ g₂ => Units.ext (htoMat_mul g₁ g₂) }
  refine ⟨ρW, e, fun g x => ?_⟩
  have hmv : Matrix.mulVec (ρW g).val x = e.symm (act g (e x)) := by
    change Matrix.mulVecLin (toMat g) x = _
    simp [toMat]
  rw [hmv, e.apply_symm_apply]
  rfl

/-- Every semisimple 6-dimensional Galois representation without a 1D subrepresentation realizes
one of the four partitions `{irred, 3+3, 2+4, 2+2+2}`. -/
theorem semisimple_no_line_partition6 {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    (ρ : AlgClGaloisRep F p 6) (hss : IsSemisimple ρ) (hnoline : ¬ HasLineOn ρ ⊤) :
    ∃ part : Partition6, HasPartition6 ρ part := by
  have hdim_tot : Module.finrank (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]) = 6 := by simp
  have hne1 : ∀ W : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]),
      IsSubrep ρ.toGL ⊤ W → Module.finrank (AlgebraicClosure ℚ_[p]) W ≠ 1 :=
    fun W hW h1 => hnoline ⟨W, hW, h1⟩
  have hdim_of_compl : ∀ U V : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]),
      Disjoint U V →
      Module.finrank (AlgebraicClosure ℚ_[p]) (U ⊔ V : Submodule _ _) =
        Module.finrank (AlgebraicClosure ℚ_[p]) U + Module.finrank (AlgebraicClosure ℚ_[p]) V := by
    intro U V hdisj
    have h := Submodule.finrank_sup_add_finrank_inf_eq U V
    rw [hdisj.eq_bot, finrank_bot, add_zero] at h
    exact h
  by_cases hirr : IsIrreducible ρ
  · exact ⟨.irred, hirr⟩
  · have hnot : ¬ ∀ W : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]),
        IsSubrep ρ.toGL ⊤ W → W = ⊥ ∨ W = ⊤ := fun hall => hirr ⟨by omega, hall⟩
    push Not at hnot
    obtain ⟨W₀, hW₀sub, hW₀bot, hW₀top⟩ := hnot
    obtain ⟨A, hAW₀, hAirr⟩ := exists_irred_subrep_le hW₀sub hW₀bot
    have hA_ne_top : A ≠ ⊤ := fun ht => hW₀top (top_unique (ht ▸ hAW₀))
    have hA_pos : 0 < Module.finrank (AlgebraicClosure ℚ_[p]) A := by
      by_contra h0; exact hAirr.2.1 (Submodule.finrank_eq_zero.mp (by omega))
    have hA_lt6 : Module.finrank (AlgebraicClosure ℚ_[p]) A < 6 := by
      have hle : Module.finrank (AlgebraicClosure ℚ_[p]) A ≤ 6 := (Submodule.finrank_le A).trans_eq hdim_tot
      by_contra hge
      exact hA_ne_top (Submodule.eq_top_of_finrank_eq ((by omega : _ = 6).trans hdim_tot.symm))
    obtain ⟨B, hBsub, hAB_compl⟩ := hss A hAirr.1
    have haddAB : Module.finrank (AlgebraicClosure ℚ_[p]) A + Module.finrank (AlgebraicClosure ℚ_[p]) B = 6 := by
      rw [Submodule.finrank_add_eq_of_isCompl hAB_compl, hdim_tot]
    have hA_ne1 := hne1 A hAirr.1
    have hB_ne1 := hne1 B hBsub
    have hcases : Module.finrank (AlgebraicClosure ℚ_[p]) A = 2 ∨
        Module.finrank (AlgebraicClosure ℚ_[p]) A = 3 ∨
        Module.finrank (AlgebraicClosure ℚ_[p]) A = 4 := by omega
    rcases hcases with hA2 | hA3 | hA4
    · have hB4 : Module.finrank (AlgebraicClosure ℚ_[p]) B = 4 := by omega
      have hBne : B ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hB4; omega
      by_cases hBirr : TheoremC.IsIrreducibleSubrep ρ.toGL ⊤ B
      · exact ⟨.p24, A, B, hAirr, hBirr, hAB_compl, hA2, hB4⟩
      · obtain ⟨A₂, hA₂B, hA₂irr⟩ := exists_irred_subrep_le hBsub hBne
        have hA₂_ne_B : A₂ ≠ B := fun h => hBirr (h ▸ hA₂irr)
        obtain ⟨A₃, hA₃B, hA₃sub, hdisj23, hsup23⟩ := semisimple_subrep_compl hss hA₂B hA₂irr.1 hBsub
        have hadd23 : Module.finrank (AlgebraicClosure ℚ_[p]) A₂ + Module.finrank (AlgebraicClosure ℚ_[p]) A₃ = 4 := by
          rw [← hdim_of_compl A₂ A₃ hdisj23, hsup23, hB4]
        have hA₂_pos : 0 < Module.finrank (AlgebraicClosure ℚ_[p]) A₂ := by
          by_contra h0; exact hA₂irr.2.1 (Submodule.finrank_eq_zero.mp (by omega))
        have hA₃_pos : 0 < Module.finrank (AlgebraicClosure ℚ_[p]) A₃ := by
          by_contra h0
          have hz : A₃ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
          rw [hz, sup_bot_eq] at hsup23; exact hA₂_ne_B hsup23
        have hA₂_ne1 := hne1 A₂ hA₂irr.1
        have hA₃_ne1 := hne1 A₃ hA₃sub
        have hA₂2 : Module.finrank (AlgebraicClosure ℚ_[p]) A₂ = 2 := by omega
        have hA₃2 : Module.finrank (AlgebraicClosure ℚ_[p]) A₃ = 2 := by omega
        have hA₃irr : TheoremC.IsIrreducibleSubrep ρ.toGL ⊤ A₃ := by
          refine ⟨hA₃sub, fun h0 => by rw [h0, finrank_bot] at hA₃2; omega, fun U hUA₃ hUsub => ?_⟩
          by_cases hUb : U = ⊥
          · exact Or.inl hUb
          · right
            have hUp : 0 < Module.finrank (AlgebraicClosure ℚ_[p]) U := by
              by_contra h0; exact hUb (Submodule.finrank_eq_zero.mp (by omega))
            have hUle : Module.finrank (AlgebraicClosure ℚ_[p]) U ≤ 2 := hA₃2 ▸ Submodule.finrank_mono hUA₃
            have hUne1 := hne1 U hUsub
            exact Submodule.eq_of_le_of_finrank_eq hUA₃ (by omega)
        refine ⟨.p222, A, A₂, A₃, hAirr, hA₂irr, hA₃irr,
          hAB_compl.disjoint.mono_right hA₂B, ?_, ?_, hA2, hA₂2, hA₃2⟩
        · rw [Submodule.disjoint_def]
          intro x hx1 hx3
          rw [Submodule.mem_sup] at hx1
          rcases hx1 with ⟨a, ha, a₂, ha₂, rfl⟩
          have ha_B : a ∈ B := by
            have hsub : a + a₂ ∈ B := hA₃B hx3
            have := B.sub_mem hsub (hA₂B ha₂)
            simpa using this
          have ha0 : a = 0 := Submodule.disjoint_def.mp hAB_compl.disjoint a ha ha_B
          subst ha0; simp only [zero_add] at hx3 ⊢
          exact Submodule.disjoint_def.mp hdisj23 a₂ ha₂ hx3
        · rw [sup_assoc, hsup23, hAB_compl.sup_eq_top]
    · have hB3 : Module.finrank (AlgebraicClosure ℚ_[p]) B = 3 := by omega
      have hBirr : TheoremC.IsIrreducibleSubrep ρ.toGL ⊤ B := by
        refine ⟨hBsub, fun h0 => by rw [h0, finrank_bot] at hB3; omega, fun U hUB hUsub => ?_⟩
        by_cases hUb : U = ⊥
        · exact Or.inl hUb
        · right
          obtain ⟨C, _, hCsub, hdisjUC, hsupUC⟩ := semisimple_subrep_compl hss hUB hUsub hBsub
          have haddUC : Module.finrank (AlgebraicClosure ℚ_[p]) U + Module.finrank (AlgebraicClosure ℚ_[p]) C = 3 := by
            rw [← hdim_of_compl U C hdisjUC, hsupUC, hB3]
          have hUp : 0 < Module.finrank (AlgebraicClosure ℚ_[p]) U := by
            by_contra h0; exact hUb (Submodule.finrank_eq_zero.mp (by omega))
          have hUne1 := hne1 U hUsub
          have hCne1 := hne1 C hCsub
          exact Submodule.eq_of_le_of_finrank_eq hUB (by omega)
      exact ⟨.p33, A, B, hAirr, hBirr, hAB_compl, hA3, hB3⟩
    · have hB2 : Module.finrank (AlgebraicClosure ℚ_[p]) B = 2 := by omega
      have hBirr : TheoremC.IsIrreducibleSubrep ρ.toGL ⊤ B := by
        refine ⟨hBsub, fun h0 => by rw [h0, finrank_bot] at hB2; omega, fun U hUB hUsub => ?_⟩
        by_cases hUb : U = ⊥
        · exact Or.inl hUb
        · right
          have hUp : 0 < Module.finrank (AlgebraicClosure ℚ_[p]) U := by
            by_contra h0; exact hUb (Submodule.finrank_eq_zero.mp (by omega))
          have hUle : Module.finrank (AlgebraicClosure ℚ_[p]) U ≤ 2 := hB2 ▸ Submodule.finrank_mono hUB
          have hUne1 := hne1 U hUsub
          exact Submodule.eq_of_le_of_finrank_eq hUB (by omega)
      exact ⟨.p24, B, A, hBirr, hAirr, hAB_compl.symm, hB2, hA4⟩

/-- Helper: any partition `3+3`, `2+4`, or `2+2+2` implies `¬ IsIrreducible ρ`. -/
theorem not_irred_of_p33 {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] {ρ : AlgClGaloisRep F p 6}
    (h : HasPartition33 ρ) : ¬ IsIrreducible ρ := by
  intro hirr; rcases h with ⟨A, _, hAirr, _, _, hA3, _⟩
  rcases hirr.2 A hAirr.1 with hbot | htop
  · rw [hbot, finrank_bot] at hA3; omega
  · rw [htop, finrank_top] at hA3; simp at hA3

theorem not_irred_of_p24 {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] {ρ : AlgClGaloisRep F p 6}
    (h : HasPartition24 ρ) : ¬ IsIrreducible ρ := by
  intro hirr; rcases h with ⟨A, _, hAirr, _, _, hA2, _⟩
  rcases hirr.2 A hAirr.1 with hbot | htop
  · rw [hbot, finrank_bot] at hA2; omega
  · rw [htop, finrank_top] at hA2; simp at hA2

theorem not_irred_of_p222 {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] {ρ : AlgClGaloisRep F p 6}
    (h : HasPartition222 ρ) : ¬ IsIrreducible ρ := by
  intro hirr; rcases h with ⟨A₁, _, _, hA₁irr, _, _, _, _, _, hA₁2, _, _⟩
  rcases hirr.2 A₁ hA₁irr.1 with hbot | htop
  · rw [hbot, finrank_bot] at hA₁2; omega
  · rw [htop, finrank_top] at hA₁2; simp at hA₁2

/-! ### 2. Section 4.4: Every 3D Constituent in a Reducible Member is Strongly Irreducible `SL_3` -/

/-- The paper, Section 4.4: every 3D irreducible constituent `T` of a reducible member `ρ` is
strongly irreducible and has NO potential bilinear form (`SL_3`, NOT `SO_3` — proved in Lean via
`so3_det_sub_one_eq_zero` + Proposition 4.1 + Theorem C(1)!). -/
theorem sec4_4_ternary_is_sl3
    (hL : AutomorphicLInputs) (hBC : BaseChangeInputs) (hG : GaloisAttachmentInputs)
    (hB : TheoremBTransferInputs) (hC1 : TheoremC1Inputs) (hTW : TorusAndWeylInputs)
    {F : Type} [Field F] [NumberField F] (hF : IsTotallyRealOrCM F)
    {V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)} {t : ℝ}
    (hcusp : IsCuspidalAutomorphicRep F 6 V_pi W_pi)
    (hreg : IsRegularAlgebraic F 6 V_pi W_pi)
    (hunit : IsUnitaryNormalization F 6 V_pi W_pi V_R W_R t)
    {p : ℕ} [Fact p.Prime] {ι : AlgebraicClosure ℚ_[p] ≃+* ℂ} {ρ : AlgClGaloisRep F p 6}
    (hatt : IsAttachedMember F 6 V_R W_R t p ι ρ)
    (hred : ¬ IsIrreducible ρ)
    (T : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]))
    (hTirr : TheoremC.IsIrreducibleSubrep ρ.toGL ⊤ T)
    (hT3 : Module.finrank (AlgebraicClosure ℚ_[p]) T = 3) :
    IsStronglyIrreducibleSubrep ρ.toGL T ∧
    ∃ (ρT : AbsGal F →* GL (Fin 3) (AlgebraicClosure ℚ_[p]))
      (eT : (Fin 3 → AlgebraicClosure ℚ_[p]) ≃ₗ[AlgebraicClosure ℚ_[p]] T),
      (∀ g x, (eT (Matrix.mulVec (ρT g).val x)).1 = Matrix.mulVec (ρ.toGL g).val (eT x).1) ∧
      ¬ HasPotentialBilinearForm ρT := by
  obtain ⟨hno_pot, htw_props⟩ :=
    (theoremC1_full hL hBC hG hB hC1 F hF V_pi W_pi V_R W_R t hcusp hreg hunit).2 p ι ρ hatt hred
  have hstrong : IsStronglyIrreducibleSubrep ρ.toGL T := by
    by_contra hnot
    obtain ⟨H, hH, hline⟩ := hTW.clifford_imprimitive_blocks.2.1 F ρ T hTirr (Or.inr hT3) hnot
    exact hno_pot H hH hline
  obtain ⟨ρT, eT, heT⟩ := subrep_matrix_rep ρ T hTirr.1 hT3
  refine ⟨hstrong, ρT, eT, heT, ?_⟩
  rcases hTW.weyl_dim346_classification.1 F V_pi W_pi V_R W_R t p ι ρ T ρT
      hcusp hreg hunit hatt hstrong hT3 ⟨eT, heT⟩ with hno_bil | ⟨c, S, α, hc_u, hα_sat, hSO3⟩
  · exact hno_bil
  · -- `SO_3` case: every `M_v ∈ SO_3(ℂ)` has eigenvalue `1` (`so3_det_sub_one_eq_zero`), so `c` is a
    -- unitary Hecke root of `R`, contradicting Prop 4.1 + Theorem C(1)!
    exfalso
    have hR_cusp : IsCuspidalAutomorphicRep F 6 V_R W_R :=
      hL.cuspidal_satake_basics.2.1 F 6 V_pi W_pi V_R W_R t hcusp hunit
    obtain ⟨ω_R, _, _, hω_u, hω_cc, _, _⟩ :=
      hL.cuspidal_satake_basics.1 F 6 V_R W_R hR_cusp hunit.1
    have hc_root : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
        IsHeckeCharUnramifiedAt c v ∧ heckeLocalVal F c v ∈ stdSpectrum (α v) := fun v hv => by
      obtain ⟨hunr, M_v, horth, hdet, heig⟩ := hSO3 v hv
      refine ⟨hunr, ?_⟩
      have hdet0 : (M_v - (1 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det = 0 := by
        simpa using so3_det_sub_one_eq_zero (by norm_num : (2 : ℂ) ≠ 0) M_v horth hdet
      simpa using heig 1 hdet0
    obtain ⟨hδq, hδst⟩ :=
      prop4_1_hecke_root_forces_quad_selftwist hL hBC hC1 hR_cusp hunit.1 hω_cc hω_u hc_u hα_sat hc_root
    have hδ_u : IsUnitaryHeckeChar (ω_R.mul (c.inv.npow 6)) :=
      heckeChar_mul_unitary hω_u (heckeChar_npow_unitary (heckeChar_inv_unitary hc_u) 6)
    have hno_st_F := (htw_props F V_pi W_pi V_R W_R (IsPrimeCyclicTower.refl F V_pi W_pi V_R W_R t)).1
    exact hno_st_F (ω_R.mul (c.inv.npow 6)) hδq.1 hδst

/-! ### 3. Section 6.1: When a Reducible Member Coexists With an Irreducible One -/

/-- The paper, Section 6.1: if a regular algebraic `GL_6` cusp has a reducible member `ρ₂`,
then EVERY irreducible member `ρ₁` is strongly irreducible! -/
theorem sec6_1_irred_is_strongly_irred
    (hL : AutomorphicLInputs) (hBC : BaseChangeInputs) (hG : GaloisAttachmentInputs)
    (hB : TheoremBTransferInputs) (hC1 : TheoremC1Inputs) (hTW : TorusAndWeylInputs)
    {F : Type} [Field F] [NumberField F] (hF : IsTotallyRealOrCM F)
    {V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)} {t : ℝ}
    (hcusp : IsCuspidalAutomorphicRep F 6 V_pi W_pi)
    (hreg : IsRegularAlgebraic F 6 V_pi W_pi)
    (hunit : IsUnitaryNormalization F 6 V_pi W_pi V_R W_R t)
    {p₁ : ℕ} [Fact p₁.Prime] {ι₁ : AlgebraicClosure ℚ_[p₁] ≃+* ℂ} {ρ₁ : AlgClGaloisRep F p₁ 6}
    {p₂ : ℕ} [Fact p₂.Prime] {ι₂ : AlgebraicClosure ℚ_[p₂] ≃+* ℂ} {ρ₂ : AlgClGaloisRep F p₂ 6}
    (hatt₁ : IsAttachedMember F 6 V_R W_R t p₁ ι₁ ρ₁)
    (hatt₂ : IsAttachedMember F 6 V_R W_R t p₂ ι₂ ρ₂)
    (hirr₁ : IsIrreducible ρ₁) (hred₂ : ¬ IsIrreducible ρ₂) :
    IsStronglyIrreducibleSubrep ρ₁.toGL ⊤ := by
  by_contra hnot_strong
  obtain ⟨hno_pot₂, htw_props⟩ :=
    (theoremC1_full hL hBC hG hB hC1 F hF V_pi W_pi V_R W_R t hcusp hreg hunit).2 p₂ ι₂ ρ₂ hatt₂ hred₂
  have htw_F := htw_props F V_pi W_pi V_R W_R (IsPrimeCyclicTower.refl F V_pi W_pi V_R W_R t)
  rcases hTW.clifford_imprimitive_blocks.1 F V_pi W_pi V_R W_R t p₁ ι₁ ρ₁ p₂ ι₂ ρ₂
      hcusp hreg hunit hatt₁ hatt₂ hirr₁ hnot_strong with
      ⟨η, hη_u, hη_nt, _, hη_st⟩ | ⟨G, hG_trans, hG_cyc⟩ | ⟨H, hH_fin, hH_line⟩
  · -- `k = 2`: quadratic self-twist on `F` contradicts Theorem C(1) (§4.3)!
    exact htw_F.1 η hη_nt hη_st
  · -- `k = 3`: `H = G ⊓ A_3` has index `≤ 2` and is cyclic of order 3 (`s3_transitive_index_le_two_cyclic3`)!
    obtain ⟨hrel, ⟨g₀, hg₀H, hg₀ne, hg₀3, hH_elts⟩, _⟩ := s3_transitive_index_le_two_cyclic3 G hG_trans
    have hcyc3 := hG_cyc (G ⊓ alternatingGroup (Fin 3)) inf_le_left hrel
      ⟨g₀, hg₀H, hg₀ne, hg₀3, hH_elts⟩
    have hrel_pos : 0 < (G ⊓ alternatingGroup (Fin 3)).relIndex G :=
      Nat.pos_of_ne_zero (by rw [Subgroup.relIndex]; exact Subgroup.index_ne_zero_of_finite)
    have hcases : (G ⊓ alternatingGroup (Fin 3)).relIndex G = 1 ∨
        (G ⊓ alternatingGroup (Fin 3)).relIndex G = 2 := by omega
    rcases hcases with h1 | h2
    · obtain ⟨χ, _, hχ_nt, _, hχ_st⟩ := hcyc3.1 h1
      exact htw_F.1 χ hχ_nt hχ_st
    · obtain ⟨D, _, _, _, η, hcyc, hD_st⟩ := hcyc3.2 h2
      obtain ⟨V_piD, W_piD, V_RD, W_RD, hcD, hrD, huD, hbcD⟩ := htw_F.2 D 2 η hcyc
      have htwD : IsPrimeCyclicTower F V_pi W_pi V_R W_R t D V_piD W_piD V_RD W_RD :=
        IsPrimeCyclicTower.step F V_pi W_pi V_R W_R t F V_pi W_pi V_R W_R D 2 η
          V_piD W_piD V_RD W_RD (IsPrimeCyclicTower.refl F V_pi W_pi V_R W_R t)
          hcyc hcD hrD huD hbcD
      obtain ⟨χ, _, hχ_nt, _, hχ_st⟩ := hD_st V_piD W_piD V_RD W_RD hcD hrD huD hbcD
      exact (htw_props D V_piD W_piD V_RD W_RD htwD).1 χ hχ_nt hχ_st
  · -- `k = 6`: 6 algebraic Hecke characters give a line on `ρ₂` on a finite-index subgroup, contradicting §4.2!
    exact hno_pot₂ H hH_fin hH_line

/-! ### 4. Proposition 6.1 (Both Sentences) & Section 6.3 (`Sym⁵ SL₂`) -/

/-- Helper: strong irreducibility propagates across attached members when there is no ordinary
multiplier (Paper Proposition 6.1, second sentence). -/
theorem prop6_1_no_mult_strong_irred_propagates
    (hTW : TorusAndWeylInputs)
    {F : Type} [Field F] [NumberField F]
    {V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)} {t : ℝ}
    (hcusp : IsCuspidalAutomorphicRep F 6 V_pi W_pi)
    (hreg : IsRegularAlgebraic F 6 V_pi W_pi)
    (hunit : IsUnitaryNormalization F 6 V_pi W_pi V_R W_R t)
    (hno_mult : ¬ ∃ d : HeckeChar F, IsOrdinaryMultiplier F 6 V_R W_R d)
    {p₁ : ℕ} [Fact p₁.Prime] {ι₁ : AlgebraicClosure ℚ_[p₁] ≃+* ℂ} {ρ₁ : AlgClGaloisRep F p₁ 6}
    {p₂ : ℕ} [Fact p₂.Prime] {ι₂ : AlgebraicClosure ℚ_[p₂] ≃+* ℂ} {ρ₂ : AlgClGaloisRep F p₂ 6}
    (hatt₁ : IsAttachedMember F 6 V_R W_R t p₁ ι₁ ρ₁)
    (hatt₂ : IsAttachedMember F 6 V_R W_R t p₂ ι₂ ρ₂)
    (hstrong₁ : IsStronglyIrreducibleSubrep ρ₁.toGL ⊤) :
    IsStronglyIrreducibleSubrep ρ₂.toGL ⊤ := by
  by_contra hnot_strong₂
  obtain ⟨act, hact_has⟩ :=
    hTW.weyl_dim346_classification.2.2.1 F V_pi W_pi V_R W_R t p₁ ι₁ ρ₁ hcusp hreg hunit hatt₁ hstrong₁
  obtain ⟨hact_mult, hact_cmp⟩ :=
    hTW.weyl_dim346_classification.2.2.2 F V_pi W_pi V_R W_R t p₁ ι₁ ρ₁ act
      hcusp hreg hunit hatt₁ hstrong₁ hact_has
  have hcmp := hact_cmp p₂ ι₂ ρ₂ hatt₂ hnot_strong₂
  cases act with
  | sp6 => exact hno_mult (hact_mult (Or.inl rfl))
  | so6 => exact hno_mult (hact_mult (Or.inr (Or.inl rfl)))
  | sym5Sl2 => exact hno_mult (hact_mult (Or.inr (Or.inr (Or.inl rfl))))
  | sl2TensorSo3 => exact hno_mult (hact_mult (Or.inr (Or.inr (Or.inr rfl))))
  | sl6 =>
    obtain ⟨S, hSne, hSprop, hzero⟩ := hcmp.1 rfl
    exact sl6_no_proper_zero_sum S hSne hSprop hzero
  | sl2TensorSl3 =>
    obtain ⟨S, hSne, hSprop, hzero⟩ := hcmp.2.1 rfl
    exact sl2_tensor_sl3_no_proper_zero_sum S hSne hSprop hzero
  | sym2Sl3 =>
    obtain ⟨S, hSne, hSprop, hzero, htri⟩ := hcmp.2.2.1 rfl
    have hS_tri := sym2_sl3_zero_sum_triangles S hSne hSprop hzero
    obtain ⟨s, hs, hmult_eq⟩ := htri hS_tri
    have htest := hmult_eq ![1, 0, -1] (by decide)
    have h2mem : (2 : ℤ) ∈ Multiset.ofList [2 * (![1, 0, -1] : Fin 3 → ℤ) 0,
        2 * (![1, 0, -1] : Fin 3 → ℤ) 1, 2 * (![1, 0, -1] : Fin 3 → ℤ) 2] := by simp
    rw [htest] at h2mem
    rcases hs with rfl | rfl <;> simp at h2mem

/-- Helper: without an ordinary multiplier, one irreducible attached member forces every attached
member to be irreducible (Paper Proposition 6.1, first sentence). -/
theorem prop6_1_no_mult_irred_propagates
    (hL : AutomorphicLInputs) (hBC : BaseChangeInputs) (hG : GaloisAttachmentInputs)
    (hB : TheoremBTransferInputs) (hC1 : TheoremC1Inputs) (hTW : TorusAndWeylInputs)
    {F : Type} [Field F] [NumberField F] (hF : IsTotallyRealOrCM F)
    {V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)} {t : ℝ}
    (hcusp : IsCuspidalAutomorphicRep F 6 V_pi W_pi)
    (hreg : IsRegularAlgebraic F 6 V_pi W_pi)
    (hunit : IsUnitaryNormalization F 6 V_pi W_pi V_R W_R t)
    (hno_mult : ¬ ∃ d : HeckeChar F, IsOrdinaryMultiplier F 6 V_R W_R d)
    {p₁ : ℕ} [Fact p₁.Prime] {ι₁ : AlgebraicClosure ℚ_[p₁] ≃+* ℂ} {ρ₁ : AlgClGaloisRep F p₁ 6}
    {p₂ : ℕ} [Fact p₂.Prime] {ι₂ : AlgebraicClosure ℚ_[p₂] ≃+* ℂ} {ρ₂ : AlgClGaloisRep F p₂ 6}
    (hatt₁ : IsAttachedMember F 6 V_R W_R t p₁ ι₁ ρ₁)
    (hatt₂ : IsAttachedMember F 6 V_R W_R t p₂ ι₂ ρ₂)
    (hirr₁ : IsIrreducible ρ₁) :
    IsIrreducible ρ₂ := by
  by_contra hred₂
  have hstrong₁ : IsStronglyIrreducibleSubrep ρ₁.toGL ⊤ :=
    sec6_1_irred_is_strongly_irred hL hBC hG hB hC1 hTW hF hcusp hreg hunit hatt₁ hatt₂ hirr₁ hred₂
  have hstrong₂ : IsStronglyIrreducibleSubrep ρ₂.toGL ⊤ :=
    prop6_1_no_mult_strong_irred_propagates hTW hcusp hreg hunit hno_mult hatt₁ hatt₂ hstrong₁
  exact hred₂ ⟨by omega, fun W hW => (hstrong₂ ⊤ inferInstance).2.2 W le_top hW⟩

/-- **The paper, Proposition 6.1 (complete — both sentences, §6.3):**
Without an ordinary multiplier, if one member is irreducible, all are irreducible; and if one
member is strongly irreducible, all are strongly irreducible. -/
theorem prop6_1_full
    (hL : AutomorphicLInputs) (hBC : BaseChangeInputs) (hG : GaloisAttachmentInputs)
    (hB : TheoremBTransferInputs) (hC1 : TheoremC1Inputs) (hTW : TorusAndWeylInputs) :
    Prop61_Statement :=
  fun _ _ _ hF _ _ _ _ _ hcusp hreg hunit hno_mult _ _ _ _ _ _ _ _ hatt₁ hatt₂ =>
    ⟨prop6_1_no_mult_irred_propagates hL hBC hG hB hC1 hTW hF hcusp hreg hunit hno_mult hatt₁ hatt₂,
     prop6_1_no_mult_strong_irred_propagates hTW hcusp hreg hunit hno_mult hatt₁ hatt₂⟩

/-- The paper, Section 6.3 (`Sym⁵ SL₂`, no duality condition):
If one strongly irreducible member has connected derived action `Sym⁵ SL₂`
(`HasDerivedAction6 ρ₁ .sym5Sl2`), then EVERY attached member is strongly irreducible
(proved unconditionally via `Perm4AndWeights.sym5_sl2_indecomposable`). -/
theorem sec6_3_sym5_sl2_forces_all_irred
    (hTW : TorusAndWeylInputs)
    {F : Type} [Field F] [NumberField F]
    {V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)} {t : ℝ}
    (hcusp : IsCuspidalAutomorphicRep F 6 V_pi W_pi)
    (hreg : IsRegularAlgebraic F 6 V_pi W_pi)
    (hunit : IsUnitaryNormalization F 6 V_pi W_pi V_R W_R t)
    {p₁ : ℕ} [Fact p₁.Prime] {ι₁ : AlgebraicClosure ℚ_[p₁] ≃+* ℂ} {ρ₁ : AlgClGaloisRep F p₁ 6}
    {p₂ : ℕ} [Fact p₂.Prime] {ι₂ : AlgebraicClosure ℚ_[p₂] ≃+* ℂ} {ρ₂ : AlgClGaloisRep F p₂ 6}
    (hatt₁ : IsAttachedMember F 6 V_R W_R t p₁ ι₁ ρ₁)
    (hatt₂ : IsAttachedMember F 6 V_R W_R t p₂ ι₂ ρ₂)
    (hstrong₁ : IsStronglyIrreducibleSubrep ρ₁.toGL ⊤)
    (hsym5 : HasDerivedAction6 ρ₁ .sym5Sl2) :
    IsStronglyIrreducibleSubrep ρ₂.toGL ⊤ := by
  by_contra hnot_strong₂
  have hact_cmp :=
    (hTW.weyl_dim346_classification.2.2.2 F V_pi W_pi V_R W_R t p₁ ι₁ ρ₁ .sym5Sl2
      hcusp hreg hunit hatt₁ hstrong₁ hsym5).2
  obtain ⟨dims, hpos, hsum⟩ := (hact_cmp p₂ ι₂ ρ₂ hatt₂ hnot_strong₂).2.2.2 rfl
  exact sym5_sl2_indecomposable dims hpos hsum

/-! ### 5. Cyclic Descent of Ordinary Multiplier Down `IsPrimeCyclicTower` (§8.2, Proved in Lean!) -/

/-- The paper, Section 8.2 (proved in Lean from `[AC]` rank-1 cyclic descent and `[AC]` fiber
theorem): if `R_L` on a prime-cyclic extension `L / F` has no nontrivial unitary self-twist and
admits a unitary ordinary multiplier `d_L`, then `R` on `F` admits a unitary ordinary multiplier `d`! -/
theorem sec8_2_cyclic_descent_multiplier
    (hL : AutomorphicLInputs) (hTW : TorusAndWeylInputs)
    {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    {ℓ : ℕ} {η : HeckeChar F}
    {V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)}
    {V_RL W_RL : Submodule ℂ (AdelicGL L 6 → ℂ)}
    (hcyc : IsPrimeCyclicExtension F L ℓ η)
    (hF_cusp : IsCuspidalAutomorphicRep F 6 V_R W_R)
    (hF_unit : IsUnitaryAutomorphicRep F 6 V_R W_R)
    (hL_cusp : IsCuspidalAutomorphicRep L 6 V_RL W_RL)
    (hL_unit : IsUnitaryAutomorphicRep L 6 V_RL W_RL)
    (hbc : IsBaseChange F L 6 V_RL W_RL V_R W_R)
    (hno_st_L : ∀ χ : HeckeChar L, ¬ χ.IsTrivial →
      ¬ IsAutomorphicIso L 6 (twistSubmodule χ V_RL) (twistSubmodule χ W_RL) V_RL W_RL)
    {d_L : HeckeChar L} (hdL_u : IsUnitaryHeckeChar d_L)
    (hdL : IsOrdinaryMultiplier L 6 V_RL W_RL d_L) :
    ∃ d : HeckeChar F, IsUnitaryHeckeChar d ∧ IsOrdinaryMultiplier F 6 V_R W_R d := by
  have htw_comp : ∀ {K : Type} [Field K] [NumberField K] (χ₁ χ₂ : HeckeChar K)
      (U : Submodule ℂ (AdelicGL K 6 → ℂ)),
      twistSubmodule χ₁ (twistSubmodule χ₂ U) = twistSubmodule (χ₁.mul χ₂) U := by
    intro K _ _ χ₁ χ₂ U
    unfold twistSubmodule
    ext φ
    simp only [Submodule.mem_map, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩
      refine ⟨ψ, hψ, ?_⟩
      ext g; simp only [twistForm, HeckeChar.mul, MonoidHom.mul_apply, Units.val_mul]; ring
    · rintro ⟨ψ, hψ, rfl⟩
      refine ⟨twistForm χ₂ ψ, ⟨ψ, hψ, rfl⟩, ?_⟩
      ext g; simp only [twistForm, HeckeChar.mul, MonoidHom.mul_apply, Units.val_mul]; ring
  have hRd_F := hL.twist_dual_compat.2.2.1 F 6 V_R W_R hF_cusp hF_unit
  have hRd_L := hL.twist_dual_compat.2.2.1 L 6 V_RL W_RL hL_cusp hL_unit
  have hdesc := hTW.cyclic_descent_and_fiber F L ℓ 6 (by omega) η V_R W_R V_RL W_RL
    hcyc hF_cusp hF_unit hL_cusp hL_unit hbc
  -- Step 1: Uniqueness of `d_L` from `hno_st_L` (any other unitary multiplier `d_L'` gives a
  -- unitary self-twist `d_L' · d_L⁻¹` of `R_L`, hence `d_L' · d_L⁻¹ = 1`!).
  have huniq : ∀ d_L' : HeckeChar L, IsUnitaryHeckeChar d_L' →
      IsOrdinaryMultiplier L 6 V_RL W_RL d_L' → (d_L'.mul d_L.inv).IsTrivial := by
    intro d_L' hdL'_u hdL'
    by_contra hnt
    have hRtw'_L := (hL.twist_dual_compat.2.2.1 L 6 (contragredientSubmodule V_RL)
      (contragredientSubmodule W_RL) hRd_L.1 hRd_L.2.1).2.2.2 d_L' hdL'_u
    have hst : IsAutomorphicIso L 6 (twistSubmodule (d_L'.mul d_L.inv) V_RL)
        (twistSubmodule (d_L'.mul d_L.inv) W_RL) V_RL W_RL := by
      have h1 : IsAutomorphicIso L 6
          (twistSubmodule (d_L'.mul d_L.inv) (twistSubmodule d_L (contragredientSubmodule V_RL)))
          (twistSubmodule (d_L'.mul d_L.inv) (twistSubmodule d_L (contragredientSubmodule W_RL)))
          (twistSubmodule (d_L'.mul d_L.inv) V_RL)
          (twistSubmodule (d_L'.mul d_L.inv) W_RL) :=
        (hL.twist_dual_compat.2.2.2 L 6 _ _ _ _).2.2.2 (d_L'.mul d_L.inv)
          ((hL.twist_dual_compat.2.2.2 L 6 _ _ ⊥ ⊥).2.2.1 d_L hRd_L.1.1) hL_cusp.1 hdL
      have htw_eq : ∀ U : Submodule ℂ (AdelicGL L 6 → ℂ),
          twistSubmodule (d_L'.mul d_L.inv) (twistSubmodule d_L U) = twistSubmodule d_L' U := fun U => by
        rw [htw_comp]
        have heq : (d_L'.mul d_L.inv).mul d_L = d_L' := heckeChar_ext fun x => by
          change (d_L' x * (d_L x)⁻¹) * d_L x = d_L' x; group
        rw [heq]
      rw [htw_eq, htw_eq] at h1
      exact isAutomorphicIso_trans hRtw'_L.1.1.2.1 (isAutomorphicIso_symm h1) hdL'
    exact hno_st_L (d_L'.mul d_L.inv) hnt hst
  -- Step 2: `[AC]` rank-1 descent gives unitary `d₀` on `F` with `BC(R^∨ ⊗ d₀) = R_L^∨ ⊗ d_L`:
  obtain ⟨d₀, hd₀_u, hbc_tw⟩ := hdesc.1 d_L hdL_u hdL huniq
  -- Step 3: `[AC]` fiber theorem on `R^∨ ⊗ d₀` and `R` (whose base changes are isomorphic via `hdL`):
  have hRtw_F := (hL.twist_dual_compat.2.2.1 F 6 (contragredientSubmodule V_R)
    (contragredientSubmodule W_R) hRd_F.1 hRd_F.2.1).2.2.2 d₀ hd₀_u
  have hRtw_L := (hL.twist_dual_compat.2.2.1 L 6 (contragredientSubmodule V_RL)
    (contragredientSubmodule W_RL) hRd_L.1 hRd_L.2.1).2.2.2 d_L hdL_u
  obtain ⟨k, _, hfib⟩ := hdesc.2
    (twistSubmodule d₀ (contragredientSubmodule V_R))
    (twistSubmodule d₀ (contragredientSubmodule W_R))
    V_R W_R
    (twistSubmodule d_L (contragredientSubmodule V_RL))
    (twistSubmodule d_L (contragredientSubmodule W_RL))
    V_RL W_RL
    hRtw_F.1 hRtw_F.2.1 hF_cusp hF_unit
    hRtw_L.1 hRtw_L.2.1 hL_cusp hL_unit
    hbc_tw hbc hdL
  -- Step 4: `d := η^k · d₀` is a unitary ordinary multiplier of `R`!
  have hη_u : IsUnitaryHeckeChar η := fun x => by
    have hℓ_pos : 0 < ℓ := hcyc.1.pos
    have hpow := congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) (hcyc.2.2.2.2.1 x)
    have hnorm_pow : ∀ m : ℕ, ‖((η.npow m) x : ℂ)‖ = ‖(η x : ℂ)‖ ^ m := fun m => by
      induction m with
      | zero => simp [HeckeChar.npow, trivialHeckeChar]
      | succ m ih =>
        change ‖((η.npow m) x : ℂ) * (η x : ℂ)‖ = ‖(η x : ℂ)‖ ^ (m + 1)
        rw [norm_mul, ih, pow_succ]
    simp only [Units.val_one, norm_one] at hpow
    rw [hnorm_pow] at hpow
    by_contra hne1
    have hpos : 0 < ‖(η x : ℂ)‖ := norm_pos_iff.mpr (η x).ne_zero
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · have : ‖(η x : ℂ)‖ ^ ℓ < 1 := by
        calc ‖(η x : ℂ)‖ ^ ℓ ≤ ‖(η x : ℂ)‖ ^ 1 := pow_le_pow_of_le_one (le_of_lt hpos) (le_of_lt hlt) hℓ_pos
          _ < 1 := by simpa using hlt
      linarith
    · have : 1 < ‖(η x : ℂ)‖ ^ ℓ := one_lt_pow₀ hgt (by omega)
      linarith
  refine ⟨(η.npow k).mul d₀, heckeChar_mul_unitary (heckeChar_npow_unitary hη_u k) hd₀_u, ?_⟩
  unfold IsOrdinaryMultiplier
  rwa [← htw_comp, ← htw_comp]

theorem tower_descend_multiplier
    (hL : AutomorphicLInputs) (hTW : TorusAndWeylInputs)
    {F : Type} [Field F] [NumberField F]
    {V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)} {t : ℝ}
    {D : Type} [Field D] [NumberField D]
    {V_piD W_piD V_RD W_RD : Submodule ℂ (AdelicGL D 6 → ℂ)}
    (htw : IsPrimeCyclicTower F V_pi W_pi V_R W_R t D V_piD W_piD V_RD W_RD)
    (hF_cusp : IsCuspidalAutomorphicRep F 6 V_pi W_pi)
    (hF_unit : IsUnitaryNormalization F 6 V_pi W_pi V_R W_R t)
    (hno_st_all : ∀ (K : Type) [Field K] [NumberField K]
      (V_piK W_piK V_RK W_RK : Submodule ℂ (AdelicGL K 6 → ℂ)),
      IsPrimeCyclicTower F V_pi W_pi V_R W_R t K V_piK W_piK V_RK W_RK →
      ∀ χ : HeckeChar K, ¬ χ.IsTrivial →
        ¬ IsAutomorphicIso K 6 (twistSubmodule χ V_RK) (twistSubmodule χ W_RK) V_RK W_RK)
    (hmultD : ∃ d_D : HeckeChar D, IsUnitaryHeckeChar d_D ∧ IsOrdinaryMultiplier D 6 V_RD W_RD d_D) :
    ∃ d : HeckeChar F, IsUnitaryHeckeChar d ∧ IsOrdinaryMultiplier F 6 V_R W_R d := by
  have haux : ∀ (K : Type) [Field K] [NumberField K]
      (V_piK W_piK V_RK W_RK : Submodule ℂ (AdelicGL K 6 → ℂ)),
      IsPrimeCyclicTower F V_pi W_pi V_R W_R t K V_piK W_piK V_RK W_RK →
      IsCuspidalAutomorphicRep K 6 V_RK W_RK ∧ IsUnitaryAutomorphicRep K 6 V_RK W_RK ∧
      ((∃ d_K : HeckeChar K, IsUnitaryHeckeChar d_K ∧ IsOrdinaryMultiplier K 6 V_RK W_RK d_K) →
        ∃ d : HeckeChar F, IsUnitaryHeckeChar d ∧ IsOrdinaryMultiplier F 6 V_R W_R d) := by
    intro K _ _ V_piK W_piK V_RK W_RK htw'
    induction htw' with
    | refl =>
      exact ⟨hL.cuspidal_satake_basics.2.1 F 6 V_pi W_pi V_R W_R t hF_cusp hF_unit, hF_unit.1, id⟩
    | step D₁ V_pi1 W_pi1 V_R1 W_R1 D₂ ℓ η V_pi2 W_pi2 V_R2 W_R2 htw1 hcyc hc2 hr2 hu2 hbc2 ih =>
      have hR2_cusp : IsCuspidalAutomorphicRep D₂ 6 V_R2 W_R2 :=
        hL.cuspidal_satake_basics.2.1 D₂ 6 V_pi2 W_pi2 V_R2 W_R2 t hc2 hu2
      have htw2 : IsPrimeCyclicTower F V_pi W_pi V_R W_R t D₂ V_pi2 W_pi2 V_R2 W_R2 :=
        IsPrimeCyclicTower.step F V_pi W_pi V_R W_R t D₁ V_pi1 W_pi1 V_R1 W_R1 D₂ ℓ η
          V_pi2 W_pi2 V_R2 W_R2 htw1 hcyc hc2 hr2 hu2 hbc2
      refine ⟨hR2_cusp, hu2.1, fun ⟨d_2, hd2_u, hd2⟩ => ih.2.2 ?_⟩
      exact sec8_2_cyclic_descent_multiplier hL hTW hcyc
        ih.1 ih.2.1 hR2_cusp hu2.1 hbc2 (hno_st_all D₂ V_pi2 W_pi2 V_R2 W_R2 htw2) hd2_u hd2
  exact (haux D V_piD W_piD V_RD W_RD htw).2.2 hmultD

/-! ### 6. Complete Proof of Theorem C(2) (Section 7) -/

/-- **The paper, Theorem C(2) (complete, §7):**
If one member has partition `3 + 3`, every member has partition `3 + 3` with the exact same
unordered pair of algebraic determinant Hecke characters `{a, b}`, and uniformly across all
members the connected derived action is either `SL_3 × SL_3` or dual `SL_3` (with `b / a` of
infinite order). -/
theorem theoremC2_full
    (hL : AutomorphicLInputs) (hBC : BaseChangeInputs) (hG : GaloisAttachmentInputs)
    (hB : TheoremBTransferInputs) (hC1 : TheoremC1Inputs) (hTW : TorusAndWeylInputs) :
    TheoremC2_Statement := by
  intro F _ _ hF V_pi W_pi V_R W_R t hcusp hreg hunit ⟨p₀, _, ι₀, ρ₀, hatt₀, h33₀⟩
  have hR_cusp : IsCuspidalAutomorphicRep F 6 V_R W_R :=
    hL.cuspidal_satake_basics.2.1 F 6 V_pi W_pi V_R W_R t hcusp hunit
  obtain ⟨ω_R, _, _, hω_u, hω_cc, _, _⟩ :=
    hL.cuspidal_satake_basics.1 F 6 V_R W_R hR_cusp hunit.1
  have hred₀ : ¬ IsIrreducible ρ₀ := not_irred_of_p33 h33₀
  have hC1_all := theoremC1_full hL hBC hG hB hC1 F hF V_pi W_pi V_R W_R t hcusp hreg hunit
  obtain ⟨_, htw_props⟩ := hC1_all.2 p₀ ι₀ ρ₀ hatt₀ hred₀
  have hno_st_F := (htw_props F V_pi W_pi V_R W_R (IsPrimeCyclicTower.refl F V_pi W_pi V_R W_R t)).1
  -- §4.4: Both 3-blocks of `ρ₀` are strongly irreducible `SL_3`!
  rcases h33₀ with ⟨A₀, B₀, hA₀irr, hB₀irr, hAB₀_compl, hA₀3, hB₀3⟩
  obtain ⟨hA₀_str, ρA₀, eA₀, heA₀, hA₀_nobil⟩ :=
    sec4_4_ternary_is_sl3 hL hBC hG hB hC1 hTW hF hcusp hreg hunit hatt₀ hred₀ A₀ hA₀irr hA₀3
  obtain ⟨hB₀_str, ρB₀, eB₀, heB₀, hB₀_nobil⟩ :=
    sec4_4_ternary_is_sl3 hL hBC hG hB hC1 hTW hF hcusp hreg hunit hatt₀ hred₀ B₀ hB₀irr hB₀3
  -- Goursat + §7.1 (7.1) & (7.2): rule out parallel graph & finite-order dual ratio!
  obtain ⟨a, b, ha_alg, hb_alg, ha₀, hb₀, _, hgoursat⟩ :=
    hTW.goursat_pair_of_blocks.1 F V_pi W_pi V_R W_R t ω_R p₀ ι₀ ρ₀ A₀ B₀ ρA₀ ρB₀
      hcusp hreg hunit hω_cc hatt₀ hA₀_str hB₀_str hAB₀_compl hA₀3 hB₀3
      ⟨eA₀, heA₀⟩ ⟨eB₀, heB₀⟩ hA₀_nobil hB₀_nobil
  have hact₀ : HasDerivedAction6 ρ₀ .sl3ProdSl3 ∨
      (HasDerivedAction6 ρ₀ .sl3Dual ∧ HasInfiniteOrder (b.mul a.inv)) := by
    rcases hgoursat with ⟨hprod, _⟩ | ⟨u, S, α, hu_inf, hα_sat, hω_eq, hsplit⟩ |
        ⟨hdual, m, _, _, _, hfin_contra⟩
    · exact Or.inl hprod
    · exact absurd (sec7_1_exclude_parallel_triples hL hR_cusp hunit.1 hω_cc hω_u hα_sat
        hω_eq hu_inf (fun χ _ hnt => hno_st_F χ hnt) hsplit) False.elim
    · right
      refine ⟨hdual, fun k hk htriv => ?_⟩
      obtain ⟨D, _, _, _, V_piD, W_piD, V_RD, W_RD, a_D, m_D, S_D, α_D, _, hcD, huD,
          haD_u, hmD_u, hccD, hdetD, hαD_sat, hsplitD⟩ := hfin_contra ⟨k, hk, htriv⟩
      have hRD_cusp : IsCuspidalAutomorphicRep D 6 V_RD W_RD :=
        hL.cuspidal_satake_basics.2.1 D 6 V_piD W_piD V_RD W_RD t hcD huD
      exact sec7_1_dual_triples_contra hL hRD_cusp huD.1 haD_u hmD_u hccD hdetD hαD_sat hsplitD
  -- Helper proving `3 + 3`, `{a, b}`, and uniform derived-action transfer for every attached member:
  have hper_member : ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ)
      (ρ : AlgClGaloisRep F p 6), IsAttachedMember F 6 V_R W_R t p ι ρ →
      HasPartition33 ρ ∧
      (∃ A B : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]),
        IsStronglyIrreducibleSubrep ρ.toGL A ∧ IsStronglyIrreducibleSubrep ρ.toGL B ∧
        IsCompl A B ∧
        Module.finrank (AlgebraicClosure ℚ_[p]) A = 3 ∧
        Module.finrank (AlgebraicClosure ℚ_[p]) B = 3 ∧
        ((IsBlockDetHeckeChar F ι ρ A t a ∧ IsBlockDetHeckeChar F ι ρ B t b) ∨
         (IsBlockDetHeckeChar F ι ρ A t b ∧ IsBlockDetHeckeChar F ι ρ B t a))) ∧
      (HasDerivedAction6 ρ₀ .sl3ProdSl3 → HasDerivedAction6 ρ .sl3ProdSl3) ∧
      (HasDerivedAction6 ρ₀ .sl3Dual → HasDerivedAction6 ρ .sl3Dual) := by
    intro p _ ι ρ hatt
    have htr := hTW.chebotarev_torus_transfer.1 F V_pi W_pi V_R W_R t p₀ ι₀ ρ₀ a b p ι ρ
      hcusp hreg hunit hatt₀ hatt hact₀ ⟨A₀, B₀, hA₀_str, hB₀_str, hAB₀_compl, hA₀3, hB₀3, ha₀, hb₀⟩
    have hnoline : ¬ HasLineOn ρ ⊤ := hC1_all.1 p ι ρ hatt
    obtain ⟨part, hpart⟩ := semisimple_no_line_partition6 ρ hatt.1 hnoline
    have h33 : HasPartition33 ρ := by
      cases part with
      | p33 => exact hpart
      | p222 =>
        exfalso
        obtain ⟨S, hS3, hzero⟩ := htr.1 hpart
        exact opposite_pairs_no_zero_triple S hS3 hzero
      | p24 =>
        exfalso
        rcases htr.2.1 hpart with ⟨S, hS3, hx, h4⟩ | ⟨S, w4, hS3, hx, hodd4, h4⟩ | ⟨S, w, hS3, hodd, hz⟩
        · exact plane_plus_four_no_zero_triple_indep S hS3 hx h4
        · exact plane_plus_four_indep_odd_no_zero_triple S hS3 hx w4 hodd4 h4
        · exact odd_coroot_no_zero_triple S hS3 w hodd hz
      | irred =>
        exfalso
        have hstr : IsStronglyIrreducibleSubrep ρ.toGL ⊤ :=
          sec6_1_irred_is_strongly_irred hL hBC hG hB hC1 hTW hF hcusp hreg hunit hatt hatt₀ hpart hred₀
        have hirr_tr := htr.2.2.1 hstr
        rcases hact₀ with hprod | ⟨hdual, hinf⟩
        · rcases hirr_tr.2 hprod with ⟨S, hS3, hz⟩ | ⟨S, hS3, hz⟩ | ⟨S, hS3, hz⟩ | ⟨S, hS3, hz⟩
          · exact sl6_no_proper_zero_sum S (Finset.card_pos.mp (by omega))
              (fun h => by rw [h] at hS3; simp at hS3) hz
          · exact opposite_pairs_no_zero_triple S hS3 hz
          · exact sl2_tensor_sl3_no_proper_zero_sum S (Finset.card_pos.mp (by omega))
              (fun h => by rw [h] at hS3; simp at hS3) hz
          · have hev := sl2_tensor_so3_even_zero_sum S hz
            rw [hS3] at hev; exact absurd hev (by decide)
        · exact hirr_tr.1 hdual hinf
    obtain ⟨hdet, hprod_imp, hdual_imp⟩ :=
      htr.2.2.2 h33 sl3_prod_sl3_only_pure_zero_triples sl3_dual_only_pure_zero_triples
    exact ⟨h33, hdet, hprod_imp, hdual_imp⟩
  refine ⟨a, b, ha_alg, hb_alg, fun p _ ι ρ hatt =>
    ⟨(hper_member p ι ρ hatt).1, (hper_member p ι ρ hatt).2.1⟩, ?_⟩
  rcases hact₀ with hprod | ⟨hdual, hinf⟩
  · exact Or.inl fun p _ ι ρ hatt => (hper_member p ι ρ hatt).2.2.1 hprod
  · exact Or.inr ⟨hinf, fun p _ ι ρ hatt => (hper_member p ι ρ hatt).2.2.2 hdual⟩

/-! ### 7. Helper Lemmas for §8.1–8.2 (`2 + 4` ⇒ `SL_2 × SL_4` and `2 + 2 + 2` ⇒ `SL_2³`) -/

/-- Section 8.1–8.2: without an ordinary multiplier, any `2 + 4` member has derived action
`SL_2 × SL_4` (rules out imprimitive 4-block via our exact §8.1 coset virtual-list identity, and
rules out `Sp_4` / `Sym³ SL_2` / `SL_2 ⊗ SL_2` via Prop 3.2 in rank 6!). -/
theorem sec8_2_p24_has_sl2ProdSl4
    (hL : AutomorphicLInputs) (hBC : BaseChangeInputs) (hG : GaloisAttachmentInputs)
    (hB : TheoremBTransferInputs) (hC1 : TheoremC1Inputs) (hTW : TorusAndWeylInputs)
    {F : Type} [Field F] [NumberField F] (hF : IsTotallyRealOrCM F)
    {V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)} {t : ℝ}
    (hcusp : IsCuspidalAutomorphicRep F 6 V_pi W_pi)
    (hreg : IsRegularAlgebraic F 6 V_pi W_pi)
    (hunit : IsUnitaryNormalization F 6 V_pi W_pi V_R W_R t)
    (hno_mult : ¬ ∃ d : HeckeChar F, IsOrdinaryMultiplier F 6 V_R W_R d)
    {p : ℕ} [Fact p.Prime] {ι : AlgebraicClosure ℚ_[p] ≃+* ℂ} {ρ : AlgClGaloisRep F p 6}
    (hatt : IsAttachedMember F 6 V_R W_R t p ι ρ)
    (h24 : HasPartition24 ρ) :
    HasDerivedAction6 ρ .sl2ProdSl4 := by
  have hR_cusp : IsCuspidalAutomorphicRep F 6 V_R W_R :=
    hL.cuspidal_satake_basics.2.1 F 6 V_pi W_pi V_R W_R t hcusp hunit
  obtain ⟨ω_R, _, _, hω_u, hω_cc, _, _⟩ :=
    hL.cuspidal_satake_basics.1 F 6 V_R W_R hR_cusp hunit.1
  have hred : ¬ IsIrreducible ρ := not_irred_of_p24 h24
  obtain ⟨hno_pot, htw_props⟩ :=
    (theoremC1_full hL hBC hG hB hC1 F hF V_pi W_pi V_R W_R t hcusp hreg hunit).2 p ι ρ hatt hred
  have hno_st_F := (htw_props F V_pi W_pi V_R W_R (IsPrimeCyclicTower.refl F V_pi W_pi V_R W_R t)).1
  rcases h24 with ⟨A, B, hAirr, hBirr, hAB_compl, hA2, hB4⟩
  have hA_str : IsStronglyIrreducibleSubrep ρ.toGL A := by
    by_contra hnot
    obtain ⟨H, hH, hline⟩ := hTW.clifford_imprimitive_blocks.2.1 F ρ A hAirr (Or.inl hA2) hnot
    exact hno_pot H hH hline
  have hB_str : IsStronglyIrreducibleSubrep ρ.toGL B := by
    by_contra hnot
    obtain ⟨η, a, S, α, hη_u, hη_nt, hη2, hα_sat, hcos⟩ :=
      hTW.clifford_imprimitive_blocks.2.2 F V_pi W_pi V_R W_R t p ι ρ A B
        hcusp hreg hunit hatt hno_pot hAirr hBirr hAB_compl hA2 hB4 hnot
    exact hno_mult (sec8_1_coset_trace_forces_multiplier hL hR_cusp hunit.1 hη_u hη_nt hη2
      (hno_st_F η hη_nt) hα_sat hcos)
  obtain ⟨ρB, eB, heB⟩ := subrep_matrix_rep ρ B hBirr.1 hB4
  rcases hTW.weyl_dim346_classification.2.1 F V_pi W_pi V_R W_R t ω_R p ι ρ A B ρB
      hcusp hreg hunit hω_cc hatt hA_str hB_str hAB_compl hA2 hB4 ⟨eB, heB⟩ with
      hsl24 | ⟨b, m, S, α, hα_sat, hdet, hsplit⟩
  · exact hsl24
  · exact absurd (prop3_2_rank6_ordinary_multiplier hL hR_cusp hunit.1 hω_cc hω_u hα_sat hdet hsplit) hno_mult

/-- Section 8.2: without an ordinary multiplier, any `2 + 2 + 2` member forces `¬ IsTotallyReal F`
(proved in Lean from finite-order plane determinants over totally real fields),
`HasDerivedAction6 ρ .sl2Cubed`, and a full three-plane decomposition witness with algebraic
determinants of pairwise infinite-order ratios. -/
theorem sec8_2_p222_has_sl2Cubed
    (hL : AutomorphicLInputs) (hBC : BaseChangeInputs) (hG : GaloisAttachmentInputs)
    (hB : TheoremBTransferInputs) (hC1 : TheoremC1Inputs) (hTW : TorusAndWeylInputs)
    {F : Type} [Field F] [NumberField F] (hF : IsTotallyRealOrCM F)
    {V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)} {t : ℝ}
    (hcusp : IsCuspidalAutomorphicRep F 6 V_pi W_pi)
    (hreg : IsRegularAlgebraic F 6 V_pi W_pi)
    (hunit : IsUnitaryNormalization F 6 V_pi W_pi V_R W_R t)
    (hno_mult : ¬ ∃ d : HeckeChar F, IsOrdinaryMultiplier F 6 V_R W_R d)
    {p : ℕ} [Fact p.Prime] {ι : AlgebraicClosure ℚ_[p] ≃+* ℂ} {ρ : AlgClGaloisRep F p 6}
    (hatt : IsAttachedMember F 6 V_R W_R t p ι ρ)
    (h222 : HasPartition222 ρ) :
    (¬ NumberField.IsTotallyReal F) ∧ HasDerivedAction6 ρ .sl2Cubed ∧
    ∃ (A₁ A₂ A₃ : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]))
      (a₁ a₂ a₃ : HeckeChar F),
      IsStronglyIrreducibleSubrep ρ.toGL A₁ ∧
      IsStronglyIrreducibleSubrep ρ.toGL A₂ ∧
      IsStronglyIrreducibleSubrep ρ.toGL A₃ ∧
      Disjoint A₁ A₂ ∧ Disjoint (A₁ ⊔ A₂) A₃ ∧ A₁ ⊔ A₂ ⊔ A₃ = ⊤ ∧
      Module.finrank (AlgebraicClosure ℚ_[p]) A₁ = 2 ∧
      Module.finrank (AlgebraicClosure ℚ_[p]) A₂ = 2 ∧
      Module.finrank (AlgebraicClosure ℚ_[p]) A₃ = 2 ∧
      IsAlgebraicInGaloisNorm F 2 t a₁ ∧
      IsAlgebraicInGaloisNorm F 2 t a₂ ∧
      IsAlgebraicInGaloisNorm F 2 t a₃ ∧
      IsBlockDetHeckeChar F ι ρ A₁ t a₁ ∧
      IsBlockDetHeckeChar F ι ρ A₂ t a₂ ∧
      IsBlockDetHeckeChar F ι ρ A₃ t a₃ ∧
      HasInfiniteOrder (a₁.mul a₂.inv) ∧
      HasInfiniteOrder (a₁.mul a₃.inv) ∧
      HasInfiniteOrder (a₂.mul a₃.inv) := by
  have hR_cusp : IsCuspidalAutomorphicRep F 6 V_R W_R :=
    hL.cuspidal_satake_basics.2.1 F 6 V_pi W_pi V_R W_R t hcusp hunit
  have hred : ¬ IsIrreducible ρ := not_irred_of_p222 h222
  obtain ⟨hno_pot, htw_props⟩ :=
    (theoremC1_full hL hBC hG hB hC1 F hF V_pi W_pi V_R W_R t hcusp hreg hunit).2 p ι ρ hatt hred
  rcases h222 with ⟨A₁, A₂, A₃, hA₁irr, hA₂irr, hA₃irr, hd12, hd123, hsup, hA₁2, hA₂2, hA₃2⟩
  have hstr : ∀ A, TheoremC.IsIrreducibleSubrep ρ.toGL ⊤ A →
      Module.finrank (AlgebraicClosure ℚ_[p]) A = 2 → IsStronglyIrreducibleSubrep ρ.toGL A := by
    intro A hAirr hA2
    by_contra hnot
    obtain ⟨H, hH, hline⟩ := hTW.clifford_imprimitive_blocks.2.1 F ρ A hAirr (Or.inl hA2) hnot
    exact hno_pot H hH hline
  have hA₁s := hstr A₁ hA₁irr hA₁2
  have hA₂s := hstr A₂ hA₂irr hA₂2
  have hA₃s := hstr A₃ hA₃irr hA₃2
  rcases hTW.goursat_pair_of_blocks.2.1 F V_pi W_pi V_R W_R t p ι ρ A₁ A₂ A₃
      hcusp hreg hunit hno_mult hatt hA₁s hA₂s hA₃s hd12 hd123 hsup hA₁2 hA₂2 hA₃2 with
      ⟨ω_F, b, m, S_F, α_F, hccF, hωF_u, hαF_sat, hdetF, hsplitF⟩ |
      ⟨hcubed, a₁, a₂, a₃, ha₁_alg, ha₂_alg, ha₃_alg, ha₁, ha₂, ha₃, hfin_tower⟩
  · exact absurd (prop3_2_rank6_ordinary_multiplier hL hR_cusp hunit.1 hccF hωF_u hαF_sat hdetF hsplitF) hno_mult
  · -- Prove in Lean that NO pair `a_i / a_j` can have finite order (via `tower_descend_multiplier`!):
    have hno_fin : ¬ ((∃ k : ℕ, 1 ≤ k ∧ ((a₁.mul a₂.inv).npow k).IsTrivial) ∨
        (∃ k : ℕ, 1 ≤ k ∧ ((a₁.mul a₃.inv).npow k).IsTrivial) ∨
        (∃ k : ℕ, 1 ≤ k ∧ ((a₂.mul a₃.inv).npow k).IsTrivial)) := by
      intro hfin
      obtain ⟨D, _, _, V_piD, W_piD, V_RD, W_RD, ω_D, b, m, S_D, α_D,
        htwD, hcD, huD, hccD, hωD_u, hαD_sat, hdetD, hsplitD⟩ := hfin_tower hfin
      have hRD_cusp : IsCuspidalAutomorphicRep D 6 V_RD W_RD :=
        hL.cuspidal_satake_basics.2.1 D 6 V_piD W_piD V_RD W_RD t hcD huD
      have hmultD := prop3_2_rank6_unitary_ordinary_multiplier hL hRD_cusp huD.1 hccD hωD_u hαD_sat hdetD hsplitD
      obtain ⟨d, _, hd⟩ := tower_descend_multiplier hL hTW htwD hcusp hunit
        (fun K _ _ V_piK W_piK V_RK W_RK htwK => (htw_props K V_piK W_piK V_RK W_RK htwK).1) hmultD
      exact hno_mult ⟨d, hd⟩
    have h12 : HasInfiniteOrder (a₁.mul a₂.inv) := fun k hk htr => hno_fin (Or.inl ⟨k, hk, htr⟩)
    have h13 : HasInfiniteOrder (a₁.mul a₃.inv) := fun k hk htr => hno_fin (Or.inr (Or.inl ⟨k, hk, htr⟩))
    have h23 : HasInfiniteOrder (a₂.mul a₃.inv) := fun k hk htr => hno_fin (Or.inr (Or.inr ⟨k, hk, htr⟩))
    -- Paper §8.2 (proved in Lean!): `F` cannot be totally real, since over a totally real field
    -- `a₁^{m₁} = 1` and `a₂^{m₂} = 1` force `(a₁ / a₂)^{m₁ m₂} = 1`!
    have hnotTR : ¬ NumberField.IsTotallyReal F := by
      intro hTR
      obtain ⟨m₁, hm₁, htr₁⟩ :=
        hTW.goursat_pair_of_blocks.2.2 F hTR V_pi W_pi V_R W_R t p ι ρ A₁ a₁
          hcusp hreg hunit hatt hA₁2 ha₁_alg ha₁
      obtain ⟨m₂, hm₂, htr₂⟩ :=
        hTW.goursat_pair_of_blocks.2.2 F hTR V_pi W_pi V_R W_R t p ι ρ A₂ a₂
          hcusp hreg hunit hatt hA₂2 ha₂_alg ha₂
      have hpow_mul : ∀ (χ₁ χ₂ : HeckeChar F) (k : ℕ) (x : IdeleGroup F),
          ((χ₁.mul χ₂).npow k) x = ((χ₁.npow k) x) * ((χ₂.npow k) x) := fun χ₁ χ₂ k x => by
        induction k with
        | zero => simp [HeckeChar.npow, trivialHeckeChar]
        | succ k ih =>
          change (((χ₁.mul χ₂).npow k) x) * (χ₁ x * χ₂ x) =
            ((χ₁.npow k) x * χ₁ x) * ((χ₂.npow k) x * χ₂ x)
          rw [ih]; ac_rfl
      have hpow_pow : ∀ (χ : HeckeChar F) (r s : ℕ) (x : IdeleGroup F),
          ((χ.npow (r * s)) x) = (((χ.npow r).npow s) x) := fun χ r s x => by
        induction s with
        | zero => simp [HeckeChar.npow, trivialHeckeChar]
        | succ s ih =>
          rw [Nat.mul_succ]
          have hadd : ∀ a b : ℕ, ((χ.npow (a + b)) x) = ((χ.npow a) x) * ((χ.npow b) x) := fun a b => by
            induction b with
            | zero => simp [HeckeChar.npow, trivialHeckeChar]
            | succ b ihb =>
              rw [Nat.add_succ]
              change ((χ.npow (a + b)) x) * χ x = ((χ.npow a) x) * (((χ.npow b) x) * χ x)
              rw [ihb, mul_assoc]
          rw [hadd, ih]; rfl
      have hpow_inv : ∀ (χ : HeckeChar F) (k : ℕ) (x : IdeleGroup F),
          ((χ.inv.npow k) x) = ((χ.npow k) x)⁻¹ := fun χ k x => by
        induction k with
        | zero => simp [HeckeChar.npow, trivialHeckeChar]
        | succ k ih =>
          change ((χ.inv.npow k) x) * (χ x)⁻¹ = (((χ.npow k) x) * χ x)⁻¹
          rw [ih, mul_inv]
      have htr12 : ((a₁.mul a₂.inv).npow (m₁ * m₂)).IsTrivial := fun x => by
        rw [hpow_mul, hpow_inv, hpow_pow a₁ m₁ m₂ x, mul_comm m₁ m₂, hpow_pow a₂ m₂ m₁ x]
        have h1 : ∀ s : ℕ, ((a₁.npow m₁).npow s) x = 1 := fun s => by
          induction s with
          | zero => simp [HeckeChar.npow, trivialHeckeChar]
          | succ s ih => change ((a₁.npow m₁).npow s) x * (a₁.npow m₁) x = 1; rw [ih, htr₁ x, mul_one]
        have h2 : ∀ s : ℕ, ((a₂.npow m₂).npow s) x = 1 := fun s => by
          induction s with
          | zero => simp [HeckeChar.npow, trivialHeckeChar]
          | succ s ih => change ((a₂.npow m₂).npow s) x * (a₂.npow m₂) x = 1; rw [ih, htr₂ x, mul_one]
        rw [h1 m₂, h2 m₁]; simp
      exact h12 (m₁ * m₂) (Nat.mul_pos hm₁ hm₂) htr12
    exact ⟨hnotTR, hcubed, A₁, A₂, A₃, a₁, a₂, a₃, hA₁s, hA₂s, hA₃s, hd12, hd123, hsup,
      hA₁2, hA₂2, hA₃2, ha₁_alg, ha₂_alg, ha₃_alg, ha₁, ha₂, ha₃, h12, h13, h23⟩

/-! ### 8. Complete Proof of Theorem C(3) (Sections 6 & 8.1–8.3) -/

/-- **The paper, Theorem C(3) (complete, §§6, 8.1–8.3):**
Includes partition constancy, product special linear derived groups, algebraic member-independent
plane determinants, unitarity of the `2 + 4` plane determinant (proved in Lean from `a = 1 / ā`!),
pairwise infinite-order ratios and impossibility over totally real fields in `2 + 2 + 2`, and
common individual plane polynomials on a Dirichlet density-1 set. -/
theorem theoremC3_full
    (hL : AutomorphicLInputs) (hBC : BaseChangeInputs) (hG : GaloisAttachmentInputs)
    (hB : TheoremBTransferInputs) (hC1 : TheoremC1Inputs) (hTW : TorusAndWeylInputs) :
    TheoremC3_Statement := by
  intro F _ _ hF V_pi W_pi V_R W_R t hcusp hreg hunit hno_mult
  have hC1_all := theoremC1_full hL hBC hG hB hC1 F hF V_pi W_pi V_R W_R t hcusp hreg hunit
  by_cases hex : ∃ (p₀ : ℕ) (_ : Fact p₀.Prime) (ι₀ : AlgebraicClosure ℚ_[p₀] ≃+* ℂ)
      (ρ₀ : AlgClGaloisRep F p₀ 6), IsAttachedMember F 6 V_R W_R t p₀ ι₀ ρ₀
  · rcases hex with ⟨p₀, _, ι₀, ρ₀, hatt₀⟩
    have hnoline₀ : ¬ HasLineOn ρ₀ ⊤ := hC1_all.1 p₀ ι₀ ρ₀ hatt₀
    obtain ⟨part₀, hpart₀⟩ := semisimple_no_line_partition6 ρ₀ hatt₀.1 hnoline₀
    cases part₀ with
    | irred =>
      refine ⟨.irred, fun p _ ι ρ hatt => ⟨prop6_1_no_mult_irred_propagates hL hBC hG hB hC1 hTW
        hF hcusp hreg hunit hno_mult hatt₀ hatt hpart₀,
        (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩,
        (fun h => by cases h), (fun h => by cases h)⟩
    | p33 =>
      -- Without an ordinary multiplier, Goursat on `ρ₀` gives `HasDerivedAction6 ρ₀ .sl3ProdSl3`,
      -- and `chebotarev_torus_transfer` propagates `3 + 3` and `sl3ProdSl3` to EVERY member!
      have hR_cusp : IsCuspidalAutomorphicRep F 6 V_R W_R :=
        hL.cuspidal_satake_basics.2.1 F 6 V_pi W_pi V_R W_R t hcusp hunit
      obtain ⟨ω_R, _, _, hω_u, hω_cc, _, _⟩ :=
        hL.cuspidal_satake_basics.1 F 6 V_R W_R hR_cusp hunit.1
      have hred₀ : ¬ IsIrreducible ρ₀ := not_irred_of_p33 hpart₀
      have hno_st_F := ((hC1_all.2 p₀ ι₀ ρ₀ hatt₀ hred₀).2 F V_pi W_pi V_R W_R
        (IsPrimeCyclicTower.refl F V_pi W_pi V_R W_R t)).1
      rcases hpart₀ with ⟨A₀, B₀, hA₀irr, hB₀irr, hAB₀_compl, hA₀3, hB₀3⟩
      obtain ⟨hA₀s, ρA₀, eA₀, heA₀, hA₀nb⟩ :=
        sec4_4_ternary_is_sl3 hL hBC hG hB hC1 hTW hF hcusp hreg hunit hatt₀ hred₀ A₀ hA₀irr hA₀3
      obtain ⟨hB₀s, ρB₀, eB₀, heB₀, hB₀nb⟩ :=
        sec4_4_ternary_is_sl3 hL hBC hG hB hC1 hTW hF hcusp hreg hunit hatt₀ hred₀ B₀ hB₀irr hB₀3
      obtain ⟨a, b, _, _, ha₀, hb₀, _, hg⟩ :=
        hTW.goursat_pair_of_blocks.1 F V_pi W_pi V_R W_R t ω_R p₀ ι₀ ρ₀ A₀ B₀ ρA₀ ρB₀
          hcusp hreg hunit hω_cc hatt₀ hA₀s hB₀s hAB₀_compl hA₀3 hB₀3
          ⟨eA₀, heA₀⟩ ⟨eB₀, heB₀⟩ hA₀nb hB₀nb
      have hprod₀ : HasDerivedAction6 ρ₀ .sl3ProdSl3 := by
        rcases hg with ⟨hp, _⟩ | ⟨u, S, α, hu_inf, hα_sat, hω_eq, hsplit⟩ | ⟨_, m, _, hm_mult, _, _⟩
        · exact hp
        · exact absurd (sec7_1_exclude_parallel_triples hL hR_cusp hunit.1 hω_cc hω_u hα_sat
            hω_eq hu_inf (fun χ _ hnt => hno_st_F χ hnt) hsplit) False.elim
        · exact absurd ⟨m, hm_mult⟩ hno_mult
      obtain ⟨_, _, _, _, hall33, _⟩ :=
        theoremC2_full hL hBC hG hB hC1 hTW F hF V_pi W_pi V_R W_R t hcusp hreg hunit
          ⟨p₀, ‹_›, ι₀, ρ₀, hatt₀, ⟨A₀, B₀, hA₀irr, hB₀irr, hAB₀_compl, hA₀3, hB₀3⟩⟩
      refine ⟨.p33, fun p _ ι ρ hatt => ?_, (fun h => by cases h), (fun h => by cases h)⟩
      obtain ⟨h33, A, B, hAs, hBs, hABc, hA3, hB3, _⟩ := hall33 p ι ρ hatt
      have htr := hTW.chebotarev_torus_transfer.1 F V_pi W_pi V_R W_R t p₀ ι₀ ρ₀ a b p ι ρ
        hcusp hreg hunit hatt₀ hatt (Or.inl hprod₀)
        ⟨A₀, B₀, hA₀s, hB₀s, hAB₀_compl, hA₀3, hB₀3, ha₀, hb₀⟩
      have hprod := (htr.2.2.2 h33 sl3_prod_sl3_only_pure_zero_triples sl3_dual_only_pure_zero_triples).2.1 hprod₀
      exact ⟨h33, (fun _ => ⟨hprod, A, B, hAs, hBs, hABc, hA3, hB3⟩), (fun h => by cases h), (fun h => by cases h)⟩
    | p24 =>
      have hact₀ : HasDerivedAction6 ρ₀ .sl2ProdSl4 :=
        sec8_2_p24_has_sl2ProdSl4 hL hBC hG hB hC1 hTW hF hcusp hreg hunit hno_mult hatt₀ hpart₀
      have hall_p24 : ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ)
          (ρ : AlgClGaloisRep F p 6), IsAttachedMember F 6 V_R W_R t p ι ρ →
          HasPartition24 ρ ∧ HasDerivedAction6 ρ .sl2ProdSl4 := by
        intro p _ ι ρ hatt
        obtain ⟨part, hpart⟩ := semisimple_no_line_partition6 ρ hatt.1 (hC1_all.1 p ι ρ hatt)
        cases part with
        | p24 => exact ⟨hpart, sec8_2_p24_has_sl2ProdSl4 hL hBC hG hB hC1 hTW hF hcusp hreg hunit hno_mult hatt hpart⟩
        | irred =>
          exact absurd (prop6_1_no_mult_irred_propagates hL hBC hG hB hC1 hTW hF hcusp hreg hunit
            hno_mult hatt hatt₀ hpart) (not_irred_of_p24 hpart₀)
        | p33 =>
          exfalso
          obtain ⟨a, b, _, _, hall33, hact_unif⟩ :=
            theoremC2_full hL hBC hG hB hC1 hTW F hF V_pi W_pi V_R W_R t hcusp hreg hunit
              ⟨p, ‹_›, ι, ρ, hatt, hpart⟩
          obtain ⟨_, ⟨A, B, hAs, hBs, hcompl, hA3, hB3, hdet⟩⟩ := hall33 p ι ρ hatt
          have hact33 : HasDerivedAction6 ρ .sl3ProdSl3 ∨
              (HasDerivedAction6 ρ .sl3Dual ∧ HasInfiniteOrder (b.mul a.inv)) := by
            rcases hact_unif with hp | ⟨hinf, hd⟩
            · exact Or.inl (hp p ι ρ hatt)
            · exact Or.inr ⟨hd p ι ρ hatt, hinf⟩
          rcases hdet with ⟨haA, hbB⟩ | ⟨hbA, haB⟩
          · have h24_contra := (hTW.chebotarev_torus_transfer.1 F V_pi W_pi V_R W_R t p ι ρ a b
              p₀ ι₀ ρ₀ hcusp hreg hunit hatt hatt₀ hact33
              ⟨A, B, hAs, hBs, hcompl, hA3, hB3, haA, hbB⟩).2.1 hpart₀
            rcases h24_contra with ⟨S, hS3, hx, h4⟩ | ⟨S, w4, hS3, hx, hodd4, h4⟩ | ⟨S, w, hS3, hodd, hz⟩
            · exact plane_plus_four_no_zero_triple_indep S hS3 hx h4
            · exact plane_plus_four_indep_odd_no_zero_triple S hS3 hx w4 hodd4 h4
            · exact odd_coroot_no_zero_triple S hS3 w hodd hz
          · have hact33' : HasDerivedAction6 ρ .sl3ProdSl3 ∨
                (HasDerivedAction6 ρ .sl3Dual ∧ HasInfiniteOrder (a.mul b.inv)) := by
              rcases hact33 with hp | ⟨hd, hinf⟩
              · exact Or.inl hp
              · refine Or.inr ⟨hd, fun k hk htriv => hinf k hk fun x => ?_⟩
                have hinv := congrArg Inv.inv (htriv x)
                have hba : ((b.mul a.inv).npow k) x = (((a.mul b.inv).npow k) x)⁻¹ := by
                  have h1 : ∀ m : ℕ, ((b.mul a.inv).npow m) x = (((a.mul b.inv).npow m) x)⁻¹ := fun m => by
                    induction m with
                    | zero => simp [HeckeChar.npow, trivialHeckeChar]
                    | succ m ih =>
                      change ((b.mul a.inv).npow m) x * (b x * (a x)⁻¹) =
                        (((a.mul b.inv).npow m) x * (a x * (b x)⁻¹))⁻¹
                      rw [ih, mul_inv, mul_inv, inv_inv, mul_comm (b x) (a x)⁻¹,
                        mul_comm (((a.mul b.inv).npow m) x)⁻¹]
                  exact h1 k
                rw [hba, hinv]; simp
            have h24_contra := (hTW.chebotarev_torus_transfer.1 F V_pi W_pi V_R W_R t p ι ρ b a
              p₀ ι₀ ρ₀ hcusp hreg hunit hatt hatt₀ hact33'
              ⟨A, B, hAs, hBs, hcompl, hA3, hB3, hbA, haB⟩).2.1 hpart₀
            rcases h24_contra with ⟨S, hS3, hx, h4⟩ | ⟨S, w4, hS3, hx, hodd4, h4⟩ | ⟨S, w, hS3, hodd, hz⟩
            · exact plane_plus_four_no_zero_triple_indep S hS3 hx h4
            · exact plane_plus_four_indep_odd_no_zero_triple S hS3 hx w4 hodd4 h4
            · exact odd_coroot_no_zero_triple S hS3 w hodd hz
        | p222 =>
          exfalso
          have hcub := (sec8_2_p222_has_sl2Cubed hL hBC hG hB hC1 hTW hF hcusp hreg hunit hno_mult hatt hpart).2.1
          obtain ⟨S₁, S₂, hne, h1, h2, hz1, hz2⟩ :=
            (hTW.chebotarev_torus_transfer.2.1 F V_pi W_pi V_R W_R t p ι ρ p₀ ι₀ ρ₀
              hcusp hreg hunit hatt hatt₀ hno_mult).1 hcub hact₀
          exact hne ((sl2_sl4_unique_zero_pair S₁ h1 hz1).trans (sl2_sl4_unique_zero_pair S₂ h2 hz2).symm)
      obtain ⟨a, S_bad, T, P_A, P_B, ha_alg, ha_conj, hT_dens, ha_all⟩ :=
        (hTW.chebotarev_torus_transfer.2.1 F V_pi W_pi V_R W_R t p₀ ι₀ ρ₀ p₀ ι₀ ρ₀
          hcusp hreg hunit hatt₀ hatt₀ hno_mult).2.1 hact₀ sl2_sl4_unique_zero_pair
      -- Paper §8.3 (proved in Lean!): `a = 1 / ā` forces `‖a x‖ = 1` (`IsUnitaryHeckeChar a`)!
      have ha_u : IsUnitaryHeckeChar a := fun x => by
        have h1 := congrArg (fun z : ℂ => ‖z‖) (ha_conj x)
        rw [norm_inv, Complex.norm_conj] at h1
        have hpos : 0 < ‖(a x : ℂ)‖ := norm_pos_iff.mpr (a x).ne_zero
        have hsq : ‖(a x : ℂ)‖ ^ 2 = 1 := by
          have := congrArg (· * ‖(a x : ℂ)‖) h1
          rwa [inv_mul_cancel₀ (ne_of_gt hpos), ← pow_two] at this
        nlinarith
      refine ⟨.p24, fun p _ ι ρ hatt => ?_, ?_, (fun h => by cases h)⟩
      · have hact := hall_p24 p ι ρ hatt
        exact ⟨hact.1, (fun h => by cases h), (fun _ => hact.2), (fun h => by cases h)⟩
      · intro _
        exact ⟨a, S_bad, T, P_A, P_B, ha_alg, ha_u, hT_dens,
          fun p _ ι ρ hatt => ha_all p ι ρ hatt (hall_p24 p ι ρ hatt).2⟩
    | p222 =>
      obtain ⟨hnotTR, hcub₀, A₁₀, A₂₀, A₃₀, a₁, a₂, a₃, hA₁s, hA₂s, hA₃s, hd12, hd123, hsup,
          hA₁2, hA₂2, hA₃2, ha₁_alg, ha₂_alg, ha₃_alg, ha₁₀, ha₂₀, ha₃₀, h12, h13, h23⟩ :=
        sec8_2_p222_has_sl2Cubed hL hBC hG hB hC1 hTW hF hcusp hreg hunit hno_mult hatt₀ hpart₀
      have hall_p222 : ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ)
          (ρ : AlgClGaloisRep F p 6), IsAttachedMember F 6 V_R W_R t p ι ρ →
          HasPartition222 ρ ∧ HasDerivedAction6 ρ .sl2Cubed := by
        intro p _ ι ρ hatt
        obtain ⟨part, hpart⟩ := semisimple_no_line_partition6 ρ hatt.1 (hC1_all.1 p ι ρ hatt)
        cases part with
        | p222 =>
          exact ⟨hpart, (sec8_2_p222_has_sl2Cubed hL hBC hG hB hC1 hTW hF hcusp hreg hunit hno_mult hatt hpart).2.1⟩
        | irred =>
          exact absurd (prop6_1_no_mult_irred_propagates hL hBC hG hB hC1 hTW hF hcusp hreg hunit
            hno_mult hatt hatt₀ hpart) (not_irred_of_p222 hpart₀)
        | p24 =>
          exfalso
          have h24 := sec8_2_p24_has_sl2ProdSl4 hL hBC hG hB hC1 hTW hF hcusp hreg hunit hno_mult hatt hpart
          obtain ⟨S₁, S₂, hne, h1, h2, hz1, hz2⟩ :=
            (hTW.chebotarev_torus_transfer.2.1 F V_pi W_pi V_R W_R t p₀ ι₀ ρ₀ p ι ρ
              hcusp hreg hunit hatt₀ hatt hno_mult).1 hcub₀ h24
          exact hne ((sl2_sl4_unique_zero_pair S₁ h1 hz1).trans (sl2_sl4_unique_zero_pair S₂ h2 hz2).symm)
        | p33 =>
          exfalso
          obtain ⟨a, b, _, _, hall33, hact_unif⟩ :=
            theoremC2_full hL hBC hG hB hC1 hTW F hF V_pi W_pi V_R W_R t hcusp hreg hunit
              ⟨p, ‹_›, ι, ρ, hatt, hpart⟩
          obtain ⟨_, ⟨A, B, hAs, hBs, hcompl, hA3, hB3, hdet⟩⟩ := hall33 p ι ρ hatt
          have hact33 : HasDerivedAction6 ρ .sl3ProdSl3 ∨
              (HasDerivedAction6 ρ .sl3Dual ∧ HasInfiniteOrder (b.mul a.inv)) := by
            rcases hact_unif with hp | ⟨hinf, hd⟩
            · exact Or.inl (hp p ι ρ hatt)
            · exact Or.inr ⟨hd p ι ρ hatt, hinf⟩
          rcases hdet with ⟨haA, hbB⟩ | ⟨hbA, haB⟩
          · obtain ⟨S, hS3, hz⟩ := (hTW.chebotarev_torus_transfer.1 F V_pi W_pi V_R W_R t p ι ρ a b
              p₀ ι₀ ρ₀ hcusp hreg hunit hatt hatt₀ hact33
              ⟨A, B, hAs, hBs, hcompl, hA3, hB3, haA, hbB⟩).1 hpart₀
            exact opposite_pairs_no_zero_triple S hS3 hz
          · have hact33' : HasDerivedAction6 ρ .sl3ProdSl3 ∨
                (HasDerivedAction6 ρ .sl3Dual ∧ HasInfiniteOrder (a.mul b.inv)) := by
              rcases hact33 with hp | ⟨hd, hinf⟩
              · exact Or.inl hp
              · refine Or.inr ⟨hd, fun k hk htriv => hinf k hk fun x => ?_⟩
                have hinv := congrArg Inv.inv (htriv x)
                have hba : ((b.mul a.inv).npow k) x = (((a.mul b.inv).npow k) x)⁻¹ := by
                  have h1 : ∀ m : ℕ, ((b.mul a.inv).npow m) x = (((a.mul b.inv).npow m) x)⁻¹ := fun m => by
                    induction m with
                    | zero => simp [HeckeChar.npow, trivialHeckeChar]
                    | succ m ih =>
                      change ((b.mul a.inv).npow m) x * (b x * (a x)⁻¹) =
                        (((a.mul b.inv).npow m) x * (a x * (b x)⁻¹))⁻¹
                      rw [ih, mul_inv, mul_inv, inv_inv, mul_comm (b x) (a x)⁻¹,
                        mul_comm (((a.mul b.inv).npow m) x)⁻¹]
                  exact h1 k
                rw [hba, hinv]; simp
            obtain ⟨S, hS3, hz⟩ := (hTW.chebotarev_torus_transfer.1 F V_pi W_pi V_R W_R t p ι ρ b a
              p₀ ι₀ ρ₀ hcusp hreg hunit hatt hatt₀ hact33'
              ⟨A, B, hAs, hBs, hcompl, hA3, hB3, hbA, haB⟩).1 hpart₀
            exact opposite_pairs_no_zero_triple S hS3 hz
      obtain ⟨S_bad, T, P_plane, hT_dens, hplane_all⟩ :=
        (hTW.chebotarev_torus_transfer.2.1 F V_pi W_pi V_R W_R t p₀ ι₀ ρ₀ p₀ ι₀ ρ₀
          hcusp hreg hunit hatt₀ hatt₀ hno_mult).2.2 a₁ a₂ a₃ A₁₀ A₂₀ A₃₀
          hcub₀ hA₁s hA₂s hA₃s hd12 hd123 hsup hA₁2 hA₂2 hA₃2 ha₁₀ ha₂₀ ha₃₀ h12 h13 h23
          sl2_cubed_zero_pairs
      refine ⟨.p222, fun p _ ι ρ hatt => ?_, (fun h => by cases h), ?_⟩
      · have hact := hall_p222 p ι ρ hatt
        exact ⟨hact.1, (fun h => by cases h), (fun h => by cases h), (fun _ => hact.2)⟩
      · intro _
        exact ⟨hnotTR, a₁, a₂, a₃, S_bad, T, P_plane, ha₁_alg, ha₂_alg, ha₃_alg, h12, h13, h23, hT_dens,
          fun p _ ι ρ hatt => hplane_all p ι ρ hatt (hall_p222 p ι ρ hatt).2⟩
  · refine ⟨.irred, fun p _ ι ρ hatt => absurd ⟨p, ‹_›, ι, ρ, hatt⟩ hex,
      (fun h => by cases h), (fun h => by cases h)⟩

/-! ### 9. Complete Proof of Theorem C(4) & Combined Theorem C (Sections 8.4–8.5) -/

/-- **The paper, Theorem C(4) (complete, §§8.4–8.5).** -/
theorem theoremC4_full
    (hL : AutomorphicLInputs) (hBC : BaseChangeInputs) (hG : GaloisAttachmentInputs)
    (hB : TheoremBTransferInputs) (hC1 : TheoremC1Inputs) (hTW : TorusAndWeylInputs) :
    TheoremC4_Statement := by
  intro F _ _ hF V_pi W_pi V_R W_R t hcusp hreg hunit E K _ _ _ _ _ σ_K S_good α_good v₀ P_E r
    hα_good hgood_E hv₀ hdegP hr_inj hr_ne0 hroot hmatch hcond
  let Γ : Subgroup (K ≃+* K) := galoisGroupOver E K
  have hΓ : ∀ g : K ≃ₐ[E] K, g.toRingEquiv ∈ Γ := fun g => ⟨g, rfl⟩
  have hgrp : (∃ σ ∈ Rank6BigImage.inducedPerms r Γ, σ.cycleType = {5}) ∨
      ∃ G : Subgroup (Equiv.Perm (Fin 6)),
        (G : Set (Equiv.Perm (Fin 6))) ⊆ Rank6BigImage.inducedPerms r Γ ∧
        MulAction.IsPreprimitive G (Fin 6) := by
    rcases hcond with h5 | hprim | ⟨q, hqdeg, hqirr, hqdiv⟩
    · exact Or.inl h5
    · exact Or.inr hprim
    · exact Or.inl (Rank6BigImage.sec8_4_irreducible_quintic P_E q hdegP hqdeg hqirr hqdiv
        r hr_inj hroot Γ hΓ)
  let Reducible : Prop :=
    ∃ (p : ℕ) (_ : Fact p.Prime) (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (ρ : AlgClGaloisRep F p 6),
      IsAttachedMember F 6 V_R W_R t p ι ρ ∧ ¬ IsIrreducible ρ
  have hspec := hTW.chebotarev_torus_transfer.2.2 F hF V_pi W_pi V_R W_R t
    E K σ_K S_good α_good v₀ P_E r hcusp hreg hunit hα_good hgood_E hv₀ hdegP hr_inj hr_ne0 hroot hmatch
  have hnot_red : ¬ Reducible :=
    Rank6BigImage.theoremC4_given_reduction r hr_inj hr_ne0 Γ hgrp Reducible fun hred => by
      by_cases hmult : ∃ d : HeckeChar F, IsOrdinaryMultiplier F 6 V_R W_R d
      · exact Or.inl (hspec.1 hmult)
      · obtain ⟨part, hall, _, _⟩ :=
          theoremC3_full hL hBC hG hB hC1 hTW F hF V_pi W_pi V_R W_R t hcusp hreg hunit hmult
        have hpart_ne : part ≠ .irred := by
          intro hEq
          subst hEq
          rcases hred with ⟨p, _, ι, ρ, hatt, hnot_irr⟩
          exact hnot_irr (hall p ι ρ hatt).1
        obtain ⟨H, hHne, hHcard, hHsz, hHinv⟩ :=
          hspec.2 hmult part hpart_ne fun p _ ι ρ hatt => (hall p ι ρ hatt).1
        exact Or.inr ⟨H, hHne, hHcard, hHsz, fun g hg => by
          rcases hg with ⟨σ, rfl⟩
          exact hHinv σ⟩
  intro p _ ι ρ hatt
  by_contra hred
  exact hnot_red ⟨p, ‹_›, ι, ρ, hatt, hred⟩

/-- **The paper, Theorem C (complete, parts (1)–(4)).** -/
theorem theoremC_full
    (hL : AutomorphicLInputs) (hBC : BaseChangeInputs) (hG : GaloisAttachmentInputs)
    (hB : TheoremBTransferInputs) (hC1 : TheoremC1Inputs) (hTW : TorusAndWeylInputs) :
    TheoremC_Statement :=
  ⟨theoremC1_full hL hBC hG hB hC1,
   theoremC2_full hL hBC hG hB hC1 hTW,
   theoremC3_full hL hBC hG hB hC1 hTW,
   theoremC4_full hL hBC hG hB hC1 hTW⟩

end P102_1D.Section678
