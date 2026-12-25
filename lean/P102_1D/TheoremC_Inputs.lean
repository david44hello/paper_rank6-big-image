-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import P102_1D.ExternalInputs
public import P102_1D.TheoremC_Defs

@[expose] public section

/-!
# Cited Textbook Inputs for Theorem C(1) (CFT, `[AC]`, `[HLTT]`, `[AHTW]`, `[BH]`, `[Pat]`)

Published textbook facts (zero own steps of the paper) used by `Section4_TheoremC1`:
- `cft_prime_cyclic_field`: global Class Field Theory for prime-order Hecke characters;
- `ht_regular_selftwist`: `[HLTT]` / `[AHTW]` / `[BH]` regular Hodge–Tate weights and
  prime-order self-twist intertwiners preserving irreducible constituents;
- `attached_restriction`: `[AC]` + Chebotarev + Fontaine restriction along base change;
- `clifford_weil_artin_solvable_cm`: Clifford theory + `[Pat, Lem 2.3.4]` (Weil–Artin CM
  reduction for potential lines of a reducible line-free de Rham attached member).
-/

noncomputable section

open NumberField IsDedekindDomain
open P102_1D.Automorphic P102_1D.LFunctions P102_1D.Galois P102_1D.Monodromy P102_1D.External
  P102_1D.TheoremC

namespace P102_1D.TheoremC

/-- A finite solvable tower of prime-degree cyclic extensions `F = D_0 ⊆ D_1 ⊆ ... ⊆ D_k = L`
through totally real / CM number fields (§4.2). -/
inductive IsSolvableTRCMTower :
    ∀ (F : Type) [Field F] [NumberField F]
      (L : Type) [Field L] [NumberField L] [Algebra F L], Prop
  | refl (F : Type) [Field F] [NumberField F] : IsSolvableTRCMTower F F
  | step (F D D' : Type) [Field F] [NumberField F] [Field D] [NumberField D]
      [Field D'] [NumberField D'] [Algebra F D] [Algebra D D'] [Algebra F D']
      [IsScalarTower F D D'] (ℓ : ℕ) (η : HeckeChar D) :
      IsSolvableTRCMTower F D → IsTotallyRealOrCM D' → IsPrimeCyclicExtension D D' ℓ η →
      IsSolvableTRCMTower F D'

/-- Published CFT, HT-weight, `[AC]` restriction, and Clifford + Weil–Artin (`[Pat]`) inputs
for Theorem C(1). -/
structure TheoremC1Inputs : Prop where
  /-- Global Class Field Theory: every Hecke character `χ` of prime order `ℓ` cuts out a
  prime-degree cyclic extension `L / F` (`IsPrimeCyclicExtension F L ℓ χ`) on which `χ ∘ N = 1`
  (so any cuspidal `BC_{L/F}(P)` of rank 6 with central character `χ` has trivial central
  character). -/
  cft_prime_cyclic_field :
    ∀ (F : Type) [Field F] [NumberField F] (ℓ : ℕ) (χ : HeckeChar F),
      ℓ.Prime → ¬ χ.IsTrivial → (χ.npow ℓ).IsTrivial →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L),
        IsPrimeCyclicExtension F L ℓ χ ∧
        ∀ (V_P W_P : Submodule ℂ (AdelicGL F 6 → ℂ)),
          IsCuspidalAutomorphicRep F 6 V_P W_P →
          HasCentralCharacter F 6 V_P W_P χ →
          ∀ (V_L W_L : Submodule ℂ (AdelicGL L 6 → ℂ)),
            IsBaseChange F L 6 V_L W_L V_P W_P →
            IsCuspidalAutomorphicRep L 6 V_L W_L →
            HasCentralCharacter L 6 V_L W_L (trivialHeckeChar L)
  /-- `[HLTT]` / `[AHTW]` / `[BH]`: for a de Rham attached member `ρ` of a regular algebraic
  `GL_6` cusp, a nontrivial prime-order self-twist `R ⊗ χ ≃ R` (`ℓ` prime) induces a nontrivial
  finite-index prime-order Galois character `χ_gal` (`χ_gal^ℓ = 1`) and an invertible intertwiner
  `T` (`T (χ_gal g • ρ g) = ρ g T`) preserving every irreducible `G_F`-subrepresentation `W` of
  `ρ` (since finite-order twists fix labelled Hodge–Tate weights and regularity separates
  irreducible constituents). The eigenspace splitting `ℓ ∣ dim W` (for both Cor 4.2 at `ℓ = 2`
  and §4.3 at `ℓ ∈ {2, 3}`) is proved in Lean via `RepAlgebra.prime_selftwist_irred_subrep_eigenspace`. -/
  ht_regular_selftwist :
    ∀ (F : Type) [Field F] [NumberField F]
      (V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)) (t : ℝ)
      (ℓ : ℕ) (χ : HeckeChar F)
      (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (ρ : AlgClGaloisRep F p 6),
    IsCuspidalAutomorphicRep F 6 V_pi W_pi →
    IsRegularAlgebraic F 6 V_pi W_pi →
    IsUnitaryNormalization F 6 V_pi W_pi V_R W_R t →
    IsAttachedMember F 6 V_R W_R t p ι ρ →
    IsDeRham ρ →
    ℓ.Prime → ¬ χ.IsTrivial → (χ.npow ℓ).IsTrivial →
    IsAutomorphicIso F 6 (twistSubmodule χ V_R) (twistSubmodule χ W_R) V_R W_R →
    ∃ (χ_gal : AbsGal F →* (AlgebraicClosure ℚ_[p])ˣ)
      (T : GL (Fin 6) (AlgebraicClosure ℚ_[p])),
      (∃ g₀ : AbsGal F, χ_gal g₀ ≠ 1) ∧
      (∀ g : AbsGal F, χ_gal g ^ ℓ = 1) ∧
      χ_gal.ker.FiniteIndex ∧
      (∀ g : AbsGal F,
        T.val * ((χ_gal g : AlgebraicClosure ℚ_[p]) • (ρ.toGL g).val) =
          (ρ.toGL g).val * T.val) ∧
      (∀ W : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]),
        IsIrreducibleSubrep ρ.toGL ⊤ W → ∀ v ∈ W, Matrix.mulVec T.val v ∈ W)
  /-- `[AC]` + Chebotarev + Fontaine restriction: restriction of a de Rham attached member `ρ`
  along a cuspidal base change `D' / D` is a de Rham attached member `ρ'` of `BC_{D'/D}(R_D)`
  with `resRep ρ ≃ ρ'` (and `AbsGal D' → AbsGal D` has finite-index range since `[D' : D] < ∞`;
  preservation of reducibility and absence of potential lines are proved in Lean). -/
  attached_restriction :
    ∀ (D D' : Type) [Field D] [NumberField D] [Field D'] [NumberField D'] [Algebra D D']
      (V_R W_R : Submodule ℂ (AdelicGL D 6 → ℂ))
      (V_R' W_R' : Submodule ℂ (AdelicGL D' 6 → ℂ)) (t : ℝ)
      (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (ρ : AlgClGaloisRep D p 6),
      IsBaseChange D D' 6 V_R' W_R' V_R W_R →
      IsAttachedMember D 6 V_R W_R t p ι ρ →
      IsDeRham ρ →
      ∃ ρ' : AlgClGaloisRep D' p 6,
        IsAttachedMember D' 6 V_R' W_R' t p ι ρ' ∧
        IsDeRham ρ' ∧
        IsRepIso (resRep (L := D') ρ.toGL) ρ'.toGL ∧
        (Field.absoluteGaloisGroup.map (algebraMap D D')).toMonoidHom.range.FiniteIndex
  /-- Clifford theory + `[Pat, Lem 2.3.4]` (Patrikis, Weil–Artin theorem):
  if a reducible line-free de Rham attached member `ρ` (so every base constituent has dimension
  `2, 3, 4`) over a totally real or CM field `F` has a line on some finite-index subgroup `H₀ ≤ G_F`,
  then the normal closure `L / F` of the stabilizer of that line in its constituent has Galois group
  embedding in `S_j` (`j ∈ {2, 3, 4}`, hence solvable) and is CM by `[Pat, Lem 2.3.4]`; hence
  `L / F` factors into a finite chain of prime-cyclic extensions through totally real / CM
  subfields on whose top field `L`, `resRep (L := L) ρ` has a 1D line. -/
  clifford_weil_artin_solvable_cm :
    ∀ (F : Type) [Field F] [NumberField F], IsTotallyRealOrCM F →
      ∀ (V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)) (t : ℝ)
        (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (ρ : AlgClGaloisRep F p 6),
        IsCuspidalAutomorphicRep F 6 V_pi W_pi →
        IsRegularAlgebraic F 6 V_pi W_pi →
        IsUnitaryNormalization F 6 V_pi W_pi V_R W_R t →
        IsAttachedMember F 6 V_R W_R t p ι ρ →
        IsDeRham ρ →
        ¬ IsIrreducible ρ → ¬ HasLineOn ρ ⊤ →
        (∃ H₀ : Subgroup (AbsGal F), H₀.FiniteIndex ∧ HasLineOn ρ H₀) →
        ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L),
          IsSolvableTRCMTower F L ∧
          ∃ W : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]),
            IsSubrep (resRep (L := L) ρ.toGL) ⊤ W ∧
            Module.finrank (AlgebraicClosure ℚ_[p]) W = 1

end P102_1D.TheoremC
