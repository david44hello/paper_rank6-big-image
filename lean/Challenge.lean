-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import P102_1D.TheoremB_Statements
public import P102_1D.TheoremC_Statements
public import P102_1D.TheoremC_Inputs
public import Rank6BigImage.Defs.Spectra
public import Rank6BigImage.Defs.Groups
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.FieldTheory.Normal.Basic

/-!
# Comparator Challenge: Theorem B, Theorem C(1), Sections 3–4, Analytic Tests, and Algebraic Core

States every compared theorem of the formalization with its proof left open, for verification
against `Solution` by `lake comparator`.
-/

public section

open NumberField IsDedekindDomain
open P102_1D.Automorphic P102_1D.LFunctions P102_1D.Galois P102_1D.GSpin6 P102_1D.External
open P102_1D.TheoremB P102_1D.TheoremC

namespace P102_1D.Section3

/-- Section 3.1: every de Rham attached member of a regular algebraic binary cusp is irreducible. -/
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
  sorry

/-- Lemma 3.1: every attached member of a regular algebraic ternary cusp over a totally real
or CM field is irreducible. -/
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
  sorry

/-- Proposition 3.2 (rank 4): cancellation of a self-dual block forces an ordinary multiplier. -/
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
          Rank6BigImage.vl (Rank6BigImage.dualL W_v) * Rank6BigImage.ch m_u = Rank6BigImage.vl W_v ∧
          stdSpectrum (α v) = (W_v + B_v).map Units.val) :
    ∃ d : HeckeChar F, IsOrdinaryMultiplier F 4 V_R W_R d := by
  sorry

/-- Corollary 3.3: every de Rham attached member of a regular algebraic `GL_4` cusp without an
ordinary multiplier is irreducible. -/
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
  sorry

end P102_1D.Section3

namespace P102_1D.Section4

/-- Proposition 4.1: a unitary Hecke character root at almost all places of a unitary cuspidal
`GL_6` representation forces `δ = ω_R c⁻⁶` to be nontrivial quadratic with `R ⊗ δ ≃ R`. -/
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
  sorry

/-- Corollary 4.2: no de Rham attached member of a regular algebraic `GL_6` cusp has a line. -/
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
  sorry

/-- Theorem C(1) (complete). -/
theorem theoremC1_full
    (hL : AutomorphicLInputs) (hBC : BaseChangeInputs)
    (hG : GaloisAttachmentInputs) (hB : TheoremBTransferInputs) (hC1 : TheoremC1Inputs) :
    TheoremC1_Statement := by
  sorry

end P102_1D.Section4

namespace P102_1D.Section5

/-- Theorem B (complete: Part 1 orthogonal `Sym²` pole and Part 2 twisted exterior-square
transfer from `GL_4`). -/
theorem theoremB_full
    (hL : AutomorphicLInputs) (hBC : BaseChangeInputs)
    (hG : GaloisAttachmentInputs) (hB : TheoremBTransferInputs) (hA : AlgebraicGroupInputs) :
    TheoremB_Statement := by
  sorry

end P102_1D.Section5

namespace P102_1D.Section678

/-- Proposition 3.2 (rank 6): cancellation of a self-dual block forces an ordinary multiplier. -/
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
        Rank6BigImage.vl (Rank6BigImage.dualL W_v) * Rank6BigImage.ch m_u = Rank6BigImage.vl W_v ∧
        stdSpectrum (α v) = (W_v + B_v).map Units.val) :
    ∃ d : HeckeChar F, IsOrdinaryMultiplier F 6 V_R W_R d := by
  sorry

/-- Section 7.1, eq. (7.1): exclusion of parallel triples `R = A + u A` with `u` of infinite
order when `R` has no nontrivial unitary self-twist. -/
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
  sorry

/-- Section 7.1, eq. (7.2): dual triples `R = A + m A^∨` with `a^2 = m^3` are impossible. -/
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
        stdSpectrum (α w) = (A_w + (Rank6BigImage.dualL A_w).map (m_w * ·)).map Units.val) :
    False := by
  sorry

end P102_1D.Section678

namespace Rank6BigImage

open Multiset

theorem lemma3_1_identity {M : Type*} [CommGroup M] (B : Multiset M) (hB : card B = 2) :
    vl (1 ::ₘ B) - ch B.prod * vl (dualL (1 ::ₘ B)) = ch 1 - ch B.prod := by
  sorry

theorem corollary3_3_identity {M : Type*} [CommGroup M] (B : Multiset M) (hB : card B = 3) :
    vl (1 ::ₘ B) + ch B.prod * vl (dualL (1 ::ₘ B)) - vl (wedge 2 (1 ::ₘ B))
      = ch 1 + ch B.prod := by
  sorry

theorem prop3_2_identities {M : Type*} [CommGroup M] (W B : Multiset M) (m : M)
    (hB : card B = 2) (hW : vl (dualL W) * ch m = vl W) :
    let R := W + B
    let x := B.prod / m
    let D := vl R * vl (dualL R)
    let T := vl B * vl (dualL B)
    let S := ch m⁻¹ * vl (sym2L R)
    let S' := ch m * vl (sym2L (dualL R))
    let X := ch m⁻¹ * vl (wedge 2 R)
    let X' := ch m * vl (wedge 2 (dualL R))
    (S + X' - D = (ch x - 1) * T + ch x⁻¹ - ch x) ∧
      (S' + X - D = (ch x⁻¹ - 1) * T + ch x - ch x⁻¹) := by
  sorry

theorem prop3_2_eq3_1 {M : Type*} [CommGroup M] (W B : Multiset M) (m : M)
    (hB : card B = 2) (hW : vl (dualL W) * ch m = vl W) :
    let R := W + B
    let x := B.prod / m
    let D := vl R * vl (dualL R)
    let S := ch m⁻¹ * vl (sym2L R)
    let S' := ch m * vl (sym2L (dualL R))
    let X := ch m⁻¹ * vl (wedge 2 R)
    let X' := ch m * vl (wedge 2 (dualL R))
    ch x * S + ch x * X' + ch (x ^ 2) * S' + ch (x ^ 2) * X - (ch x + ch (x ^ 2)) * D
      = (1 - ch x) * (1 - ch (x ^ 2)) := by
  sorry

theorem prop3_2_finite_order {G : Type*} [Group G] (x : G) (n j : ℤ) (hn : 3 ≤ n)
    (hj : j = -1 ∨ j = 1 ∨ j = 2 ∨ j = -2) (hx : x ^ (n * j - 2) = 1) : IsOfFinOrder x := by
  sorry

theorem prop4_1_eq4_1 {M : Type*} [CommGroup M] (B : Multiset M) (hB : card B = 5) :
    vl (wedge 3 (1 ::ₘ B))
      = vl (wedge 2 (1 ::ₘ B)) + ch B.prod * vl (wedge 2 (dualL (1 ::ₘ B)))
        - vl (1 ::ₘ B) - ch B.prod * vl (dualL (1 ::ₘ B)) + ch 1 + ch B.prod := by
  sorry

theorem sec8_4_no_fixed_small_product {K : Type*} [Field K] (r : Fin 6 → K)
    (hr : Function.Injective r) (h0 : ∀ i, r i ≠ 0) (σ : Equiv.Perm (Fin 6))
    (hσ : σ.cycleType = {5}) (g : K ≃+* K) (hg : ∀ i, g (r i) = r (σ i))
    (S : Finset (Fin 6)) (hS : S.card = 2 ∨ S.card = 3) :
    g (∏ i ∈ S, r i) ≠ ∏ i ∈ S, r i := by
  sorry

theorem sec8_4_no_multiplier {K : Type*} [Field K] (r : Fin 6 → K)
    (hr : Function.Injective r) (h0 : ∀ i, r i ≠ 0) (σ : Equiv.Perm (Fin 6))
    (hσ : σ.cycleType = {5}) (g : K ≃+* K) (hg : ∀ i, g (r i) = r (σ i)) (d : K)
    (hd : (Finset.univ.val.map fun i => d / r i) = Finset.univ.val.map r) : False := by
  sorry

theorem sec8_4_no_invariant_list {K : Type*} [Field K] (r : Fin 6 → K)
    (hr : Function.Injective r) (h0 : ∀ i, r i ≠ 0) (σ : Equiv.Perm (Fin 6))
    (hσ : σ.cycleType = {5}) (g : K ≃+* K) (hg : ∀ i, g (r i) = r (σ i))
    (H : Multiset (Finset (Fin 6))) (hne : H ≠ 0) (hcard : card H ≤ 3)
    (hsize : ∀ S ∈ H, S.card = 2 ∨ S.card = 3)
    (hinv : H.map (fun S => g (∏ i ∈ S, r i)) = H.map (fun S => ∏ i ∈ S, r i)) : False := by
  sorry

theorem sec8_4_quintic_five_cycle (G : Subgroup (Equiv.Perm (Fin 6))) (T : Finset (Fin 6))
    (hT : T.card = 5) (hstab : ∀ g ∈ G, ∀ a ∈ T, g a ∈ T)
    (htrans : ∀ a ∈ T, ∀ b ∈ T, ∃ g ∈ G, g a = b) :
    ∃ σ ∈ G, σ.cycleType = {5} := by
  sorry

theorem sec8_4_irreducible_quintic {E K : Type*} [Field E] [Field K] [Algebra E K]
    [Normal E K] (p q : Polynomial E) (hp : p.natDegree = 6) (hq : q.natDegree = 5)
    (hirr : Irreducible q) (hdiv : q ∣ p) (r : Fin 6 → K) (hr : Function.Injective r)
    (hroot : ∀ i, Polynomial.aeval (r i) p = 0) (Γ : Subgroup (K ≃+* K))
    (hΓ : ∀ g : K ≃ₐ[E] K, g.toRingEquiv ∈ Γ) :
    ∃ σ ∈ inducedPerms r Γ, σ.cycleType = {5} := by
  sorry

theorem sec8_5_primitive_pair_transitive (G : Subgroup (Equiv.Perm (Fin 6)))
    [MulAction.IsPreprimitive G (Fin 6)] (S T : Finset (Fin 6)) (hS : S.card = 2)
    (hT : T.card = 2) : ∃ g ∈ G, S.map (g : Equiv.Perm (Fin 6)).toEmbedding = T := by
  sorry

theorem sec8_5_primitive_five_cycle (G : Subgroup (Equiv.Perm (Fin 6)))
    [MulAction.IsPreprimitive G (Fin 6)] : ∃ σ ∈ G, σ.cycleType = {5} := by
  sorry

theorem theoremC4_given_reduction {K : Type*} [Field K] (r : Fin 6 → K) (hr : Function.Injective r)
    (h0 : ∀ i, r i ≠ 0) (Γ : Subgroup (K ≃+* K))
    (hgrp : (∃ σ ∈ inducedPerms r Γ, σ.cycleType = {5}) ∨
      ∃ G : Subgroup (Equiv.Perm (Fin 6)),
        (G : Set (Equiv.Perm (Fin 6))) ⊆ inducedPerms r Γ ∧ MulAction.IsPreprimitive G (Fin 6))
    (Reducible : Prop)
    (hpaper : Reducible →
      (∃ d : K, (Finset.univ.val.map fun i => d / r i) = Finset.univ.val.map r) ∨
      ∃ H : Multiset (Finset (Fin 6)), H ≠ 0 ∧ card H ≤ 3 ∧
        (∀ S ∈ H, S.card = 2 ∨ S.card = 3) ∧
        ∀ g ∈ Γ, H.map (fun S => g (∏ i ∈ S, r i)) = H.map (fun S => ∏ i ∈ S, r i)) :
    ¬ Reducible := by
  sorry

theorem theoremD_adjoint_trace {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K)
    (hA : A.det ≠ 0) : adTrace A = A.trace ^ 2 / A.det - 1 := by
  sorry

theorem theoremD_tower_degree {F L : Type*} [Field F] [Field L] [Algebra F L] (t : ℕ → L)
    (r : ℕ)
    (h3 : ∀ k < r, (minpoly (IntermediateField.adjoin F (t '' Set.Iio k)) (t k)).natDegree = 3) :
    Module.finrank F (IntermediateField.adjoin F (t '' Set.Iio r)) = 3 ^ r := by
  sorry

theorem theoremD_infinite_degree {F L : Type*} [Field F] [Field L] [Algebra F L] (t : ℕ → L)
    (h3 : ∀ k, (minpoly (IntermediateField.adjoin F (t '' Set.Iio k)) (t k)).natDegree = 3) :
    ¬ FiniteDimensional F (IntermediateField.adjoin F (Set.range t)) := by
  sorry

theorem theoremD_from_cubic_tests {F L : Type*} [Field F] [Field L] [Algebra F L] (S : Set L)
    (supply : ∀ E : IntermediateField F L, FiniteDimensional F E →
      ∃ x ∈ S, ∃ p : Polynomial E, p.natDegree = 3 ∧
        (∀ y : E, p.eval y ≠ 0) ∧ Polynomial.aeval x p = 0) :
    (∃ t : ℕ → L, (∀ n, t n ∈ S) ∧
      (∀ n, (minpoly (IntermediateField.adjoin F (t '' Set.Iio n)) (t n)).natDegree = 3) ∧
      (∀ n, Module.finrank F (IntermediateField.adjoin F (t '' Set.Iio n)) = 3 ^ n)) ∧
    ¬ FiniteDimensional F (IntermediateField.adjoin F S) := by
  sorry

end Rank6BigImage
