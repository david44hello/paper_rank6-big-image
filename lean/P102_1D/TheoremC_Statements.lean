-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import P102_1D.TheoremC_Defs
public import Rank6BigImage.Defs.Groups

@[expose] public section

/-!
# Statements of Proposition 6.1 and Theorem C(1)–(4) on the Five Real Objects

Exact formalizations of Proposition 6.1 and all four parts of Theorem C of *Exterior Cubes Break
the Rank-Six Galois Irreducibility Barrier* (version 1, §1.1 and §§4, 6–8) directly on the five
real foundational objects of `P102_1D`:
- `Prop61_Statement`: without an ordinary multiplier, if one member is irreducible, every member is
  irreducible; and if one member is strongly irreducible, every member is strongly irreducible.
- `TheoremC1_Statement`: no member has a line; if a member is reducible, it has no line on any
  finite-index subgroup, and every prime-cyclic base-change tower stays cuspidal with no
  nontrivial self-twist.
- `TheoremC2_Statement`: if one member has partition `3 + 3`, every member does; the unordered
  pair of algebraic determinant Hecke characters `{a, b}` is independent of the member; and
  uniformly across all members the connected derived action is either independent `SL_3 × SL_3`
  or dual `SL_3` (with `b / a` of infinite order).
- `TheoremC3_Statement`: without an ordinary multiplier, the partition `part ∈ {irred, 3+3, 2+4,
  2+2+2}` is constant across all members; in proper partitions all summands are strongly
  irreducible with joint connected derived group the product of the indicated `SL` groups; in
  `2 + 4` and `2 + 2 + 2` the unordered algebraic plane determinants are independent of the member
  and the individual polynomials selected by these labels are common on a Dirichlet density-1 set;
  in `2 + 4` the plane determinant is unitary; in `2 + 2 + 2` the plane determinant ratios have
  infinite order and `F` cannot be totally real.
- `TheoremC4_Statement`: let `E` be a number field containing the common good polynomial
  coefficients in Galois normalization; if `Gal(K/E)` on the six distinct nonzero roots of one
  good polynomial (at a good place `v₀ ∉ S_good`) contains a 5-cycle or acts primitively (in
  particular, if the polynomial has an irreducible degree-5 factor over `E`), then every attached
  member at every prime `p` (including the residue characteristic of `v₀`) is irreducible.
-/

noncomputable section

open NumberField IsDedekindDomain
open P102_1D.Automorphic P102_1D.LFunctions P102_1D.Galois P102_1D.External P102_1D.TheoremC

namespace P102_1D.TheoremC

/-- Exact statement of Proposition 6.1 of the paper (§6.3): both sentences (irreducibility and
strong irreducibility propagate across all attached members when there is no ordinary multiplier). -/
def Prop61_Statement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    IsTotallyRealOrCM F →
    ∀ (V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)) (t : ℝ),
      IsCuspidalAutomorphicRep F 6 V_pi W_pi →
      IsRegularAlgebraic F 6 V_pi W_pi →
      IsUnitaryNormalization F 6 V_pi W_pi V_R W_R t →
      (¬ ∃ d : HeckeChar F, IsOrdinaryMultiplier F 6 V_R W_R d) →
      ∀ (p₁ : ℕ) [Fact p₁.Prime] (ι₁ : AlgebraicClosure ℚ_[p₁] ≃+* ℂ) (ρ₁ : AlgClGaloisRep F p₁ 6)
        (p₂ : ℕ) [Fact p₂.Prime] (ι₂ : AlgebraicClosure ℚ_[p₂] ≃+* ℂ) (ρ₂ : AlgClGaloisRep F p₂ 6),
        IsAttachedMember F 6 V_R W_R t p₁ ι₁ ρ₁ →
        IsAttachedMember F 6 V_R W_R t p₂ ι₂ ρ₂ →
        (IsIrreducible ρ₁ → IsIrreducible ρ₂) ∧
        (IsStronglyIrreducibleSubrep ρ₁.toGL ⊤ → IsStronglyIrreducibleSubrep ρ₂.toGL ⊤)

/-- Exact statement of The paper, Theorem C(1) (§1.1 & §4). -/
def TheoremC1_Statement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    IsTotallyRealOrCM F →
    ∀ (V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)) (t : ℝ),
      IsCuspidalAutomorphicRep F 6 V_pi W_pi →
      IsRegularAlgebraic F 6 V_pi W_pi →
      IsUnitaryNormalization F 6 V_pi W_pi V_R W_R t →
      (∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (ρ : AlgClGaloisRep F p 6),
        IsAttachedMember F 6 V_R W_R t p ι ρ → ¬ HasLineOn ρ ⊤) ∧
      (∀ (p₀ : ℕ) [Fact p₀.Prime] (ι₀ : AlgebraicClosure ℚ_[p₀] ≃+* ℂ) (ρ₀ : AlgClGaloisRep F p₀ 6),
        IsAttachedMember F 6 V_R W_R t p₀ ι₀ ρ₀ →
        ¬ IsIrreducible ρ₀ →
        (∀ H : Subgroup (AbsGal F), H.FiniteIndex → ¬ HasLineOn ρ₀ H) ∧
        (∀ (D : Type) [Field D] [NumberField D]
           (V_piD W_piD V_RD W_RD : Submodule ℂ (AdelicGL D 6 → ℂ)),
          IsPrimeCyclicTower F V_pi W_pi V_R W_R t D V_piD W_piD V_RD W_RD →
          (∀ χ : HeckeChar D, ¬ χ.IsTrivial →
            ¬ IsAutomorphicIso D 6 (twistSubmodule χ V_RD) (twistSubmodule χ W_RD) V_RD W_RD) ∧
          (∀ (D' : Type) [Field D'] [NumberField D'] [Algebra D D'] (ℓ : ℕ) (η : HeckeChar D),
            IsPrimeCyclicExtension D D' ℓ η →
            ∃ V_piD' W_piD' V_RD' W_RD' : Submodule ℂ (AdelicGL D' 6 → ℂ),
              IsCuspidalAutomorphicRep D' 6 V_piD' W_piD' ∧
              IsRegularAlgebraic D' 6 V_piD' W_piD' ∧
              IsUnitaryNormalization D' 6 V_piD' W_piD' V_RD' W_RD' t ∧
              IsBaseChange D D' 6 V_RD' W_RD' V_RD W_RD)))

/-- Exact statement of The paper, Theorem C(2) (§1.1 & §7): uniform derived-action dichotomy
(`SL_3 × SL_3` vs. dual `SL_3` with infinite-order `b / a`) pulled outside `∀ p ι ρ`, and
algebraicity of the unordered pair `{a, b}` in Galois normalization. -/
def TheoremC2_Statement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    IsTotallyRealOrCM F →
    ∀ (V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)) (t : ℝ),
      IsCuspidalAutomorphicRep F 6 V_pi W_pi →
      IsRegularAlgebraic F 6 V_pi W_pi →
      IsUnitaryNormalization F 6 V_pi W_pi V_R W_R t →
      (∃ (p₀ : ℕ) (_ : Fact p₀.Prime) (ι₀ : AlgebraicClosure ℚ_[p₀] ≃+* ℂ)
         (ρ₀ : AlgClGaloisRep F p₀ 6),
        IsAttachedMember F 6 V_R W_R t p₀ ι₀ ρ₀ ∧ HasPartition33 ρ₀) →
      ∃ a b : HeckeChar F,
        IsAlgebraicInGaloisNorm F 3 t a ∧ IsAlgebraicInGaloisNorm F 3 t b ∧
        (∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (ρ : AlgClGaloisRep F p 6),
          IsAttachedMember F 6 V_R W_R t p ι ρ →
          HasPartition33 ρ ∧
          ∃ A B : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]),
            IsStronglyIrreducibleSubrep ρ.toGL A ∧ IsStronglyIrreducibleSubrep ρ.toGL B ∧
            IsCompl A B ∧
            Module.finrank (AlgebraicClosure ℚ_[p]) A = 3 ∧
            Module.finrank (AlgebraicClosure ℚ_[p]) B = 3 ∧
            ((IsBlockDetHeckeChar F ι ρ A t a ∧ IsBlockDetHeckeChar F ι ρ B t b) ∨
             (IsBlockDetHeckeChar F ι ρ A t b ∧ IsBlockDetHeckeChar F ι ρ B t a))) ∧
        ((∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (ρ : AlgClGaloisRep F p 6),
            IsAttachedMember F 6 V_R W_R t p ι ρ → HasDerivedAction6 ρ .sl3ProdSl3) ∨
         (HasInfiniteOrder (b.mul a.inv) ∧
          ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (ρ : AlgClGaloisRep F p 6),
            IsAttachedMember F 6 V_R W_R t p ι ρ → HasDerivedAction6 ρ .sl3Dual))

/-- Exact statement of The paper, Theorem C(3) (§1.1, §6 & §§8.1–8.3), including the §8.3
density-one common individual plane-polynomial conclusion in `2 + 4` and `2 + 2 + 2`. -/
def TheoremC3_Statement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    IsTotallyRealOrCM F →
    ∀ (V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)) (t : ℝ),
      IsCuspidalAutomorphicRep F 6 V_pi W_pi →
      IsRegularAlgebraic F 6 V_pi W_pi →
      IsUnitaryNormalization F 6 V_pi W_pi V_R W_R t →
      (¬ ∃ d : HeckeChar F, IsOrdinaryMultiplier F 6 V_R W_R d) →
      ∃ part : Partition6,
        (∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (ρ : AlgClGaloisRep F p 6),
          IsAttachedMember F 6 V_R W_R t p ι ρ →
          HasPartition6 ρ part ∧
          (part = .p33 →
            HasDerivedAction6 ρ .sl3ProdSl3 ∧
            ∃ A B : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]),
              IsStronglyIrreducibleSubrep ρ.toGL A ∧ IsStronglyIrreducibleSubrep ρ.toGL B ∧
              IsCompl A B ∧
              Module.finrank (AlgebraicClosure ℚ_[p]) A = 3 ∧
              Module.finrank (AlgebraicClosure ℚ_[p]) B = 3) ∧
          (part = .p24 → HasDerivedAction6 ρ .sl2ProdSl4) ∧
          (part = .p222 → HasDerivedAction6 ρ .sl2Cubed)) ∧
        (part = .p24 →
          ∃ (a : HeckeChar F) (S_bad : Finset (HeightOneSpectrum (𝓞 F)))
            (T : Set (HeightOneSpectrum (𝓞 F)))
            (P_A P_B : HeightOneSpectrum (𝓞 F) → Polynomial ℂ),
            IsAlgebraicInGaloisNorm F 2 t a ∧
            IsUnitaryHeckeChar a ∧
            HasDirichletDensityOne F T ∧
            ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (ρ : AlgClGaloisRep F p 6),
              IsAttachedMember F 6 V_R W_R t p ι ρ →
              ∃ (A B : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]))
                (hA_sub : IsSubrep ρ.toGL ⊤ A) (hB_sub : IsSubrep ρ.toGL ⊤ B),
                IsStronglyIrreducibleSubrep ρ.toGL A ∧ IsStronglyIrreducibleSubrep ρ.toGL B ∧
                IsCompl A B ∧
                Module.finrank (AlgebraicClosure ℚ_[p]) A = 2 ∧
                Module.finrank (AlgebraicClosure ℚ_[p]) B = 4 ∧
                IsBlockDetHeckeChar F ι ρ A t a ∧
                ∀ v ∈ T, v ∉ S_bad → ((p : 𝓞 F) ∉ v.asIdeal) →
                  IsUnramifiedAt ρ v ∧
                  ∀ (w : Ideal (AlgClosureIntegers F)) (frob : AbsGal F),
                    LiesOverPlace F v w → IsGeomFrobenius F v w frob →
                    blockCharPoly ι ρ A hA_sub frob = P_A v ∧
                    blockCharPoly ι ρ B hB_sub frob = P_B v) ∧
        (part = .p222 →
          (¬ NumberField.IsTotallyReal F) ∧
          ∃ (a₁ a₂ a₃ : HeckeChar F) (S_bad : Finset (HeightOneSpectrum (𝓞 F)))
            (T : Set (HeightOneSpectrum (𝓞 F)))
            (P_plane : Fin 3 → HeightOneSpectrum (𝓞 F) → Polynomial ℂ),
            IsAlgebraicInGaloisNorm F 2 t a₁ ∧
            IsAlgebraicInGaloisNorm F 2 t a₂ ∧
            IsAlgebraicInGaloisNorm F 2 t a₃ ∧
            HasInfiniteOrder (a₁.mul a₂.inv) ∧
            HasInfiniteOrder (a₁.mul a₃.inv) ∧
            HasInfiniteOrder (a₂.mul a₃.inv) ∧
            HasDirichletDensityOne F T ∧
            ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (ρ : AlgClGaloisRep F p 6),
              IsAttachedMember F 6 V_R W_R t p ι ρ →
              ∃ (A₁ A₂ A₃ : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]))
                (hA₁_sub : IsSubrep ρ.toGL ⊤ A₁) (hA₂_sub : IsSubrep ρ.toGL ⊤ A₂)
                (hA₃_sub : IsSubrep ρ.toGL ⊤ A₃),
                IsStronglyIrreducibleSubrep ρ.toGL A₁ ∧
                IsStronglyIrreducibleSubrep ρ.toGL A₂ ∧
                IsStronglyIrreducibleSubrep ρ.toGL A₃ ∧
                Disjoint A₁ A₂ ∧ Disjoint (A₁ ⊔ A₂) A₃ ∧ A₁ ⊔ A₂ ⊔ A₃ = ⊤ ∧
                Module.finrank (AlgebraicClosure ℚ_[p]) A₁ = 2 ∧
                Module.finrank (AlgebraicClosure ℚ_[p]) A₂ = 2 ∧
                Module.finrank (AlgebraicClosure ℚ_[p]) A₃ = 2 ∧
                ∃ π_perm : Equiv.Perm (Fin 3),
                  IsBlockDetHeckeChar F ι ρ A₁ t (![a₁, a₂, a₃] (π_perm 0)) ∧
                  IsBlockDetHeckeChar F ι ρ A₂ t (![a₁, a₂, a₃] (π_perm 1)) ∧
                  IsBlockDetHeckeChar F ι ρ A₃ t (![a₁, a₂, a₃] (π_perm 2)) ∧
                  ∀ v ∈ T, v ∉ S_bad → ((p : 𝓞 F) ∉ v.asIdeal) →
                    IsUnramifiedAt ρ v ∧
                    ∀ (w : Ideal (AlgClosureIntegers F)) (frob : AbsGal F),
                      LiesOverPlace F v w → IsGeomFrobenius F v w frob →
                      blockCharPoly ι ρ A₁ hA₁_sub frob = P_plane (π_perm 0) v ∧
                      blockCharPoly ι ρ A₂ hA₂_sub frob = P_plane (π_perm 1) v ∧
                      blockCharPoly ι ρ A₃ hA₃_sub frob = P_plane (π_perm 2) v)

/-- The Galois group `Gal(K/E)` viewed as a subgroup of `K ≃+* K` (all `E`-algebra automorphisms
of `K`). -/
def galoisGroupOver (E K : Type*) [Field E] [Field K] [Algebra E K] : Subgroup (K ≃+* K) where
  carrier := {g | ∃ σ : K ≃ₐ[E] K, g = σ.toRingEquiv}
  one_mem' := ⟨AlgEquiv.refl, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨σ₁, rfl⟩ ⟨σ₂, rfl⟩
    exact ⟨σ₂.trans σ₁, by ext x; rfl⟩
  inv_mem' := by
    rintro _ ⟨σ, rfl⟩
    exact ⟨σ.symm, by ext x; rfl⟩

/-- Exact statement of The paper, Theorem C(4) (§1.1 & §§8.4–8.5). -/
def TheoremC4_Statement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    IsTotallyRealOrCM F →
    ∀ (V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)) (t : ℝ),
      IsCuspidalAutomorphicRep F 6 V_pi W_pi →
      IsRegularAlgebraic F 6 V_pi W_pi →
      IsUnitaryNormalization F 6 V_pi W_pi V_R W_R t →
      ∀ (E K : Type) [Field E] [NumberField E] [Field K] [Algebra E K] [Normal E K]
        (σ_K : K →+* ℂ) (S_good : Finset (HeightOneSpectrum (𝓞 F))) (α_good : SatakeFamily F 6)
        (v₀ : HeightOneSpectrum (𝓞 F)) (P_E : Polynomial E) (r : Fin 6 → K),
        -- `E` contains the common good polynomial coefficients in Galois normalization outside `S_good`,
        -- and `v₀ ∉ S_good` is a good place:
        IsSatakeFamilyOf F 6 V_R W_R S_good α_good →
        (∀ v : HeightOneSpectrum (𝓞 F), v ∉ S_good →
          ∃ P_v : Polynomial E,
            P_v.map (σ_K.comp (algebraMap E K)) =
              ∏ i : Fin 6, (Polynomial.X - Polynomial.C
                (((placeNorm F v : ℂ) ^ (-(t - (5 / 2 : ℝ)) : ℂ)) * α_good v i))) →
        v₀ ∉ S_good →
        P_E.natDegree = 6 →
        Function.Injective r →
        (∀ i : Fin 6, r i ≠ 0) →
        (∀ i : Fin 6, Polynomial.aeval (r i) P_E = 0) →
        -- The six roots `r i` map under `σ_K` to the Galois-normalized Satake roots at `v₀`:
        Multiset.ofList (List.ofFn fun i => σ_K (r i)) =
          Multiset.ofList (List.ofFn fun i =>
            ((placeNorm F v₀ : ℂ) ^ (-(t - (5 / 2 : ℝ)) : ℂ)) * α_good v₀ i) →
        -- `Gal(K/E)` on the 6 roots contains a 5-cycle, acts primitively, or `P_E` has an
        -- irreducible quintic factor over `E`:
        ((∃ σ ∈ Rank6BigImage.inducedPerms r (galoisGroupOver E K), σ.cycleType = {5}) ∨
         (∃ G : Subgroup (Equiv.Perm (Fin 6)),
            (G : Set (Equiv.Perm (Fin 6))) ⊆ Rank6BigImage.inducedPerms r (galoisGroupOver E K) ∧
            MulAction.IsPreprimitive G (Fin 6)) ∨
         (∃ q : Polynomial E, q.natDegree = 5 ∧ Irreducible q ∧ q ∣ P_E)) →
        ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (ρ : AlgClGaloisRep F p 6),
          IsAttachedMember F 6 V_R W_R t p ι ρ → IsIrreducible ρ

/-- Combined statement of The paper, Theorem C (parts (1)–(4)). -/
def TheoremC_Statement : Prop :=
  TheoremC1_Statement ∧ TheoremC2_Statement ∧ TheoremC3_Statement ∧ TheoremC4_Statement

end P102_1D.TheoremC
