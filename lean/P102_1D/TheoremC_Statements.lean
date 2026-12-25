-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import P102_1D.TheoremC_Defs
public import Rank6BigImage.Defs.Groups

@[expose] public section

/-!
# Statement of Theorem C(1)–(4) of the paper on the Five Real Objects

States all four parts of Theorem C of *Exterior Cubes Break the Rank-Six Galois Irreducibility
Barrier* (version 1, Section 1.1 and §§4, 6–8) directly on the five real foundational objects of
`P102_1D`:
- `TheoremC1_Statement`: no member has a line; if a member is reducible, it has no line on any
  finite-index subgroup, and every prime-cyclic base-change tower stays cuspidal with no
  nontrivial unitary self-twist.
- `TheoremC2_Statement`: if one member has partition `3 + 3`, every member does; the unordered
  pair of determinant Hecke characters `{a, b}` is independent of the member; and the connected
  derived action is either independent `SL_3 × SL_3` or dual `SL_3` (with `b / a` of infinite
  order).
- `TheoremC3_Statement`: without an ordinary multiplier, the partition `part ∈ {irred, 3+3, 2+4,
  2+2+2}` is constant across all members; in proper partitions all summands are strongly
  irreducible with product derived group (`SL_3 × SL_3`, `SL_2 × SL_4`, `SL_2 × SL_2 × SL_2`);
  in `2 + 4` the common plane determinant is unitary; in `2 + 2 + 2` the three plane determinants
  have infinite-order ratios and `F` cannot be totally real.
- `TheoremC4_Statement`: if the Galois group over a coefficient field `E` on the six distinct
  nonzero roots of one good Galois-normalized polynomial contains a 5-cycle or acts primitively
  (in particular, if the polynomial has an irreducible degree-5 factor over `E`), then every
  attached member at every prime `p` (including the residue characteristic of that place) is
  irreducible.
-/

noncomputable section

open NumberField IsDedekindDomain
open P102_1D.Automorphic P102_1D.LFunctions P102_1D.Galois P102_1D.External P102_1D.TheoremC

namespace P102_1D.TheoremC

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
          (∀ χ : HeckeChar D, IsUnitaryHeckeChar χ → ¬ χ.IsTrivial →
            ¬ IsAutomorphicIso D 6 (twistSubmodule χ V_RD) (twistSubmodule χ W_RD) V_RD W_RD) ∧
          (∀ (D' : Type) [Field D'] [NumberField D'] [Algebra D D'] (ℓ : ℕ) (η : HeckeChar D),
            IsPrimeCyclicExtension D D' ℓ η →
            ∃ V_piD' W_piD' V_RD' W_RD' : Submodule ℂ (AdelicGL D' 6 → ℂ),
              IsCuspidalAutomorphicRep D' 6 V_piD' W_piD' ∧
              IsRegularAlgebraic D' 6 V_piD' W_piD' ∧
              IsUnitaryNormalization D' 6 V_piD' W_piD' V_RD' W_RD' t ∧
              IsBaseChange D D' 6 V_RD' W_RD' V_RD W_RD)))

/-- Exact statement of The paper, Theorem C(2) (§1.1 & §7). -/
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
        ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (ρ : AlgClGaloisRep F p 6),
          IsAttachedMember F 6 V_R W_R t p ι ρ →
          HasPartition33 ρ ∧
          (∃ A B : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]),
            IsStronglyIrreducibleSubrep ρ.toGL A ∧ IsStronglyIrreducibleSubrep ρ.toGL B ∧
            IsCompl A B ∧
            Module.finrank (AlgebraicClosure ℚ_[p]) A = 3 ∧
            Module.finrank (AlgebraicClosure ℚ_[p]) B = 3 ∧
            ((IsBlockDetHeckeChar F ι ρ A t a ∧ IsBlockDetHeckeChar F ι ρ B t b) ∨
             (IsBlockDetHeckeChar F ι ρ A t b ∧ IsBlockDetHeckeChar F ι ρ B t a))) ∧
          (HasDerivedAction6 ρ .sl3ProdSl3 ∨
            (HasDerivedAction6 ρ .sl3Dual ∧ HasInfiniteOrder (b.mul a.inv)))

/-- Exact statement of The paper, Theorem C(3) (§1.1, §6 & §8.1–8.3). -/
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
          (part = .p33 → HasDerivedAction6 ρ .sl3ProdSl3) ∧
          (part = .p24 → HasDerivedAction6 ρ .sl2ProdSl4) ∧
          (part = .p222 → HasDerivedAction6 ρ .sl2Cubed)) ∧
        (part = .p24 →
          ∃ a : HeckeChar F, IsUnitaryHeckeChar a ∧
            ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (ρ : AlgClGaloisRep F p 6),
              IsAttachedMember F 6 V_R W_R t p ι ρ →
              ∃ A B : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]),
                IsStronglyIrreducibleSubrep ρ.toGL A ∧ IsStronglyIrreducibleSubrep ρ.toGL B ∧
                IsCompl A B ∧
                Module.finrank (AlgebraicClosure ℚ_[p]) A = 2 ∧
                Module.finrank (AlgebraicClosure ℚ_[p]) B = 4 ∧
                IsBlockDetHeckeChar F ι ρ A t a) ∧
        (part = .p222 →
          (¬ NumberField.IsTotallyReal F) ∧
          ∃ a₁ a₂ a₃ : HeckeChar F,
            HasInfiniteOrder (a₁.mul a₂.inv) ∧
            HasInfiniteOrder (a₁.mul a₃.inv) ∧
            HasInfiniteOrder (a₂.mul a₃.inv) ∧
            ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (ρ : AlgClGaloisRep F p 6),
              IsAttachedMember F 6 V_R W_R t p ι ρ →
              ∃ A₁ A₂ A₃ : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]),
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
                  IsBlockDetHeckeChar F ι ρ A₃ t (![a₁, a₂, a₃] (π_perm 2)))

/-- Exact statement of The paper, Theorem C(4) (§1.1 & §§8.4–8.5). -/
def TheoremC4_Statement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    IsTotallyRealOrCM F →
    ∀ (V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)) (t : ℝ),
      IsCuspidalAutomorphicRep F 6 V_pi W_pi →
      IsRegularAlgebraic F 6 V_pi W_pi →
      IsUnitaryNormalization F 6 V_pi W_pi V_R W_R t →
      ∀ (E K : Type) [Field E] [NumberField E] [Field K] [Algebra E K] [Normal E K]
        (σ_K : K →+* ℂ) (v₀ : HeightOneSpectrum (𝓞 F)) (α₀ : Fin 6 → ℂ)
        (P_E : Polynomial E) (r : Fin 6 → K) (Γ : Subgroup (K ≃+* K)),
        SatakeAt F 6 V_R W_R v₀ α₀ →
        P_E.natDegree = 6 →
        Function.Injective r →
        (∀ i : Fin 6, r i ≠ 0) →
        (∀ i : Fin 6, Polynomial.aeval (r i) P_E = 0) →
        (∀ g : K ≃ₐ[E] K, g.toRingEquiv ∈ Γ) →
        -- The six roots `r i` map under `σ_K` to the Galois-normalized Satake roots at `v₀`:
        Multiset.ofList (List.ofFn fun i => σ_K (r i)) =
          Multiset.ofList (List.ofFn fun i =>
            ((placeNorm F v₀ : ℂ) ^ (-(t - (5 / 2 : ℝ)) : ℂ)) * α₀ i) →
        -- Galois group on the 6 roots contains a 5-cycle, acts primitively, or `P_E` has an
        -- irreducible quintic factor over `E`:
        ((∃ σ ∈ Rank6BigImage.inducedPerms r Γ, σ.cycleType = {5}) ∨
         (∃ G : Subgroup (Equiv.Perm (Fin 6)),
            (G : Set (Equiv.Perm (Fin 6))) ⊆ Rank6BigImage.inducedPerms r Γ ∧
            MulAction.IsPreprimitive G (Fin 6)) ∨
         (∃ q : Polynomial E, q.natDegree = 5 ∧ Irreducible q ∧ q ∣ P_E)) →
        ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (ρ : AlgClGaloisRep F p 6),
          IsAttachedMember F 6 V_R W_R t p ι ρ → IsIrreducible ρ

/-- Combined statement of The paper, Theorem C (parts (1)–(4)). -/
def TheoremC_Statement : Prop :=
  TheoremC1_Statement ∧ TheoremC2_Statement ∧ TheoremC3_Statement ∧ TheoremC4_Statement

end P102_1D.TheoremC
