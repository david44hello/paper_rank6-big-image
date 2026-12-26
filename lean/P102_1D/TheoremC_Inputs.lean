-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import P102_1D.ExternalInputs
public import P102_1D.TheoremC_Defs
public import P102_1D.Stage2Algebra
public import Rank6BigImage.Defs.Groups

@[expose] public section

/-!
# External Literature and Representation-Theoretic Interfaces for Theorem C(1)–(4) and Proposition 6.1

- `TheoremC1Inputs` (for Theorem C(1)):
  - `cft_prime_cyclic_field`: global Class Field Theory for prime-order Hecke characters;
  - `ht_regular_selftwist`: `[HLTT]` / `[AHTW]` / `[BH]` regular Hodge–Tate weights and
    prime-order self-twist intertwiners preserving irreducible constituents (with `χ_gal` linked
    to `χ` via `IsAttachedHeckeChar`);
  - `attached_restriction`: `[AC]` + Chebotarev + Fontaine restriction along cuspidal base change;
  - `clifford_line_extension`: textbook Clifford theory + `[BH]`/`[HLTT]` distinct labelled weights
    + `[Pat, Lem 2.3.4]` (Patrikis, Weil–Artin theorem on infinity exponents of algebraic Hecke
    characters) + solvable CM tower factorization (`IsGalois F L` and `Automorphic.IsCMField K`
    explicitly included; the §4.2 `S_j`-solvability and maximal-CM pigeonhole deduction are
    proved in Lean in `Section4_TheoremC1.lean`).
- `TorusAndWeylInputs` (for Proposition 6.1 and Theorem C(2)–(4)):
  Explicitly typed Clifford, Humphreys/Borel (linked directly to `HasDerivedAction6` /
  `connectedDerivedMonodromy`), Goursat, Dirichlet unit theorem (`[BB]` (2.2)), and
  Borel–Chebotarev centered torus-weight comparison interfaces.
  Note: as documented in `WHAT_TO_READ.md` and `CLAIM_MAP.tsv`, several representation-theoretic
  transfer bridges in `TorusAndWeylInputs` package the arithmetic-to-algebraic reductions of §§6.2,
  7.2–7.3, and 8.2–8.4 alongside the cited literature inputs, while the algebraic/combinatorial
  core, analytic `L`-function exclusions (§§3.2, 4.1, 4.4, 7.1, 8.1), cyclic multiplier descent
  (§8.2), `2+2+2` total-reality exclusion (§8.2), `2+4` plane-determinant unitarity (§8.3), and
  5-cycle / primitive-group tests (§§8.4–8.5) are proved directly in Lean.
-/

noncomputable section

open NumberField IsDedekindDomain
open P102_1D.Automorphic P102_1D.LFunctions P102_1D.Galois P102_1D.Monodromy P102_1D.External
  P102_1D.TheoremC P102_1D.Weights P102_1D.Stage2Algebra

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

/-- CFT, regular Hodge–Tate self-twist, `[AC]` restriction, Clifford line extension, and
`[Pat, Lem 2.3.4]` inputs for Theorem C(1). -/
structure TheoremC1Inputs : Prop where
  /-- Global Class Field Theory: every Hecke character `χ` of prime order `ℓ` cuts out a
  prime-degree cyclic extension `L / F` (`IsPrimeCyclicExtension F L ℓ χ`) on which `χ ∘ N = 1`
  (so any cuspidal rank-6 base change with central character `χ` has trivial central character on `L`). -/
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
  `GL_6` cusp, a nontrivial prime-order self-twist `R ⊗ χ ≃ R` (`ℓ` prime) induces the attached
  nontrivial finite-index prime-order Galois character `χ_gal` (`IsAttachedHeckeChar F p ι χ χ_gal`,
  `χ_gal^ℓ = 1`) and an invertible intertwiner `T` (`T (χ_gal g • ρ g) = ρ g T`) preserving every
  irreducible `G_F`-subrepresentation `W` of `ρ` (by disjoint labelled Hodge–Tate weights). -/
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
      IsAttachedHeckeChar F p ι χ χ_gal ∧
      (∃ g₀ : AbsGal F, χ_gal g₀ ≠ 1) ∧
      (∀ g : AbsGal F, χ_gal g ^ ℓ = 1) ∧
      χ_gal.ker.FiniteIndex ∧
      (∀ g : AbsGal F,
        T.val * ((χ_gal g : AlgebraicClosure ℚ_[p]) • (ρ.toGL g).val) =
          (ρ.toGL g).val * T.val) ∧
      (∀ W : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]),
        IsIrreducibleSubrep ρ.toGL ⊤ W → ∀ v ∈ W, Matrix.mulVec T.val v ∈ W)
  /-- `[AC]` + Chebotarev + Fontaine restriction along a cuspidal base change `D' / D`. -/
  attached_restriction :
    ∀ (D D' : Type) [Field D] [NumberField D] [Field D'] [NumberField D'] [Algebra D D']
      (V_R W_R : Submodule ℂ (AdelicGL D 6 → ℂ))
      (V_R' W_R' : Submodule ℂ (AdelicGL D' 6 → ℂ)) (t : ℝ)
      (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (ρ : AlgClGaloisRep D p 6),
      IsCuspidalAutomorphicRep D 6 V_R W_R →
      IsCuspidalAutomorphicRep D' 6 V_R' W_R' →
      IsBaseChange D D' 6 V_R' W_R' V_R W_R →
      IsAttachedMember D 6 V_R W_R t p ι ρ →
      IsDeRham ρ →
      ∃ ρ' : AlgClGaloisRep D' p 6,
        IsAttachedMember D' 6 V_R' W_R' t p ι ρ' ∧
        IsDeRham ρ' ∧
        IsRepIso (resRep (L := D') ρ.toGL) ρ'.toGL ∧
        (Field.absoluteGaloisGroup.map (algebraMap D D')).toMonoidHom.range.FiniteIndex
  /-- Textbook Clifford theory + `[BH]`/`[HLTT]` distinct labelled Hodge–Tate weights +
  `[Pat, Lem 2.3.4]` (Weil–Artin theorem) + solvable CM tower factorization:
  if an irreducible `G_F`-subrep `W` of dimension `j` of a de Rham attached member `ρ` acquires a
  1D line on a finite-index subgroup `H₀ ≤ G_F`, Clifford theory gives a degree-`j` stabilizer
  field `D / F`, its Galois normal closure `L / F` (`IsGalois F L`) with an injective permutation
  action `φ : (L ≃ₐ[F] L) →* Equiv.Perm (Fin j)`, a 1D subrep of `resRep (L := L) ρ`, and the
  fiber-injective infinity-exponent map `exp_D : (D →+* ℂ) → ℤ` of the de Rham character on `G_D`.
  By `[Pat, Lem 2.3.4]`, either `exp_D` is parallel or it factors through the maximal CM subfield
  `K` (`Automorphic.IsCMField K`, `F ⊆ K ⊆ D`), and if `[D : K] = 1` (making `D` and `L` CM) and
  `Gal(L/F)` is solvable, `L / F` factors into `IsSolvableTRCMTower F L`.
  (The §4.2 `S_j`-solvability and maximal-CM pigeonhole steps are proved in `Section4_TheoremC1.lean`.) -/
  clifford_line_extension :
    ∀ (F : Type) [Field F] [NumberField F]
      (V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)) (t : ℝ)
      (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (ρ : AlgClGaloisRep F p 6)
      (W : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]))
      (H₀ : Subgroup (AbsGal F)),
      IsCuspidalAutomorphicRep F 6 V_pi W_pi →
      IsRegularAlgebraic F 6 V_pi W_pi →
      IsUnitaryNormalization F 6 V_pi W_pi V_R W_R t →
      IsAttachedMember F 6 V_R W_R t p ι ρ →
      IsDeRham ρ →
      IsIrreducibleSubrep ρ.toGL ⊤ W →
      H₀.FiniteIndex →
      (∃ U : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]),
        U ≤ W ∧ IsSubrep ρ.toGL H₀ U ∧ Module.finrank (AlgebraicClosure ℚ_[p]) U = 1) →
      ∃ (D L : Type) (_ : Field D) (_ : NumberField D) (_ : Algebra F D)
        (_ : Field L) (_ : NumberField L) (_ : Algebra D L) (_ : Algebra F L)
        (_ : IsScalarTower F D L)
        (φ : (L ≃ₐ[F] L) →* Equiv.Perm (Fin (Module.finrank (AlgebraicClosure ℚ_[p]) W)))
        (exp_D : (D →+* ℂ) → ℤ),
        IsGalois F L ∧
        Module.finrank F D = Module.finrank (AlgebraicClosure ℚ_[p]) W ∧
        Function.Injective φ ∧
        (∀ τ₁ τ₂ : D →+* ℂ,
          τ₁.comp (algebraMap F D) = τ₂.comp (algebraMap F D) →
          exp_D τ₁ = exp_D τ₂ → τ₁ = τ₂) ∧
        (∃ W_L : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]),
          IsSubrep (resRep (L := L) ρ.toGL) ⊤ W_L ∧
          Module.finrank (AlgebraicClosure ℚ_[p]) W_L = 1) ∧
        (IsTotallyRealOrCM F →
          (∀ τ₁ τ₂ : D →+* ℂ, exp_D τ₁ = exp_D τ₂) ∨
          (∃ (K : Type) (_ : Field K) (_ : NumberField K)
             (_ : Algebra F K) (_ : Algebra K D) (_ : IsScalarTower F K D),
            Automorphic.IsCMField K ∧
            (∀ τ₁ τ₂ : D →+* ℂ,
              τ₁.comp (algebraMap K D) = τ₂.comp (algebraMap K D) → exp_D τ₁ = exp_D τ₂) ∧
            (Module.finrank K D = 1 → Group.IsSolvable (L ≃ₐ[F] L) → IsSolvableTRCMTower F L)))

/-- The seven connected irreducible derived actions in dimension 6 (eq. (6.2), Humphreys/Borel). -/
inductive IrredDerivedAction6
  | sl6
  | sp6
  | so6
  | sym2Sl3
  | sym5Sl2
  | sl2TensorSl3
  | sl2TensorSo3
  deriving DecidableEq

/-- Canonical embedding of `IrredDerivedAction6` into `DerivedAction6`. -/
def IrredDerivedAction6.toDerivedAction6 : IrredDerivedAction6 → DerivedAction6
  | .sl6          => .sl6
  | .sp6          => .sp6
  | .so6          => .so6
  | .sym2Sl3      => .sym2Sl3
  | .sym5Sl2      => .sym5Sl2
  | .sl2TensorSl3 => .sl2TensorSl3
  | .sl2TensorSo3 => .sl2TensorSo3

/-- Clifford, Humphreys/Borel, Goursat, Dirichlet unit theorem (`[BB]` (2.2)), and
Borel–Chebotarev centered torus-weight transfer interfaces for Proposition 6.1 and
Theorem C(2)–(4). -/
structure TorusAndWeylInputs : Prop where
  /-- `[AC, Ch. III §§4–6]` rank-1 cyclic descent & cyclic base-change fiber theorem
  (used in `Section678_TheoremC234.lean` for §8.2 cyclic descent of a unique ordinary multiplier). -/
  cyclic_descent_and_fiber :
    ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
      (ℓ n : ℕ), 1 ≤ n → ∀ (η : HeckeChar F)
      (V_R W_R : Submodule ℂ (AdelicGL F n → ℂ))
      (V_RL W_RL : Submodule ℂ (AdelicGL L n → ℂ)),
      IsPrimeCyclicExtension F L ℓ η →
      IsCuspidalAutomorphicRep F n V_R W_R → IsUnitaryAutomorphicRep F n V_R W_R →
      IsCuspidalAutomorphicRep L n V_RL W_RL → IsUnitaryAutomorphicRep L n V_RL W_RL →
      IsBaseChange F L n V_RL W_RL V_R W_R →
      (∀ d_L : HeckeChar L,
        IsUnitaryHeckeChar d_L → IsOrdinaryMultiplier L n V_RL W_RL d_L →
        (∀ d_L' : HeckeChar L, IsUnitaryHeckeChar d_L' → IsOrdinaryMultiplier L n V_RL W_RL d_L' →
           (d_L'.mul d_L.inv).IsTrivial) →
        ∃ d₀ : HeckeChar F, IsUnitaryHeckeChar d₀ ∧
          IsBaseChange F L n (twistSubmodule d_L (contragredientSubmodule V_RL))
            (twistSubmodule d_L (contragredientSubmodule W_RL))
            (twistSubmodule d₀ (contragredientSubmodule V_R))
            (twistSubmodule d₀ (contragredientSubmodule W_R))) ∧
      (∀ (V₁ W₁ V₂ W₂ : Submodule ℂ (AdelicGL F n → ℂ))
         (V₁L W₁L V₂L W₂L : Submodule ℂ (AdelicGL L n → ℂ)),
        IsCuspidalAutomorphicRep F n V₁ W₁ → IsUnitaryAutomorphicRep F n V₁ W₁ →
        IsCuspidalAutomorphicRep F n V₂ W₂ → IsUnitaryAutomorphicRep F n V₂ W₂ →
        IsCuspidalAutomorphicRep L n V₁L W₁L → IsUnitaryAutomorphicRep L n V₁L W₁L →
        IsCuspidalAutomorphicRep L n V₂L W₂L → IsUnitaryAutomorphicRep L n V₂L W₂L →
        IsBaseChange F L n V₁L W₁L V₁ W₁ → IsBaseChange F L n V₂L W₂L V₂ W₂ →
        IsAutomorphicIso L n V₁L W₁L V₂L W₂L →
        ∃ k : ℕ, k < ℓ ∧
          IsAutomorphicIso F n (twistSubmodule (η.npow k) V₁) (twistSubmodule (η.npow k) W₁) V₂ W₂)
  /-- Clifford imprimitivity + `[BH, Thm 1.1]` / Chebotarev comparison:
  (1) An irreducible 6D attached member `ρ₁` that fails to be strongly irreducible splits on an
      open normal subgroup into `k ∈ {2, 3, 6}` transitively permuted blocks:
      - `k = 2`: nontrivial quadratic self-twist `η` on `F`;
      - `k = 3`: transitive `G ≤ S_3`; for any order-3 cyclic subgroup `H ≤ G` of relative index
        `1` (gives cubic self-twist on `F`) or `2` (gives cubic self-twist on a quadratic `D / F`);
      - `k = 6`: 6 algebraic Hecke characters on a finite extension, giving a line on `ρ₂`.
  (2) A prime-dimensional (`dim = 2` or `3`) irreducible `G_F`-subrep `W` that fails to be
      strongly irreducible acquires a 1D line on some finite-index subgroup `H ≤ G_F`.
  (3) A 4D irreducible `G_F`-subrep `B` (in `2 + 4` of a member without potential lines) that
      fails to be strongly irreducible splits into two exchanged planes over a quadratic extension
      `η`, so on the nonidentity coset (`η_v = -1`) the spectrum is `A_v + B_v` with `A_v.card = 2`,
      `A_v.prod = a_v`, and `B_v.map ((-1) * ·) = B_v` (input to our exact `eq8_1_vlist_coset` and
      `sec8_1_coset_trace_forces_multiplier`!). -/
  clifford_imprimitive_blocks :
    (∀ (F : Type) [Field F] [NumberField F]
        (V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)) (t : ℝ)
        (p₁ : ℕ) [Fact p₁.Prime] (ι₁ : AlgebraicClosure ℚ_[p₁] ≃+* ℂ) (ρ₁ : AlgClGaloisRep F p₁ 6)
        (p₂ : ℕ) [Fact p₂.Prime] (ι₂ : AlgebraicClosure ℚ_[p₂] ≃+* ℂ) (ρ₂ : AlgClGaloisRep F p₂ 6),
      IsCuspidalAutomorphicRep F 6 V_pi W_pi →
      IsRegularAlgebraic F 6 V_pi W_pi →
      IsUnitaryNormalization F 6 V_pi W_pi V_R W_R t →
      IsAttachedMember F 6 V_R W_R t p₁ ι₁ ρ₁ →
      IsAttachedMember F 6 V_R W_R t p₂ ι₂ ρ₂ →
      IsIrreducible ρ₁ → ¬ IsStronglyIrreducibleSubrep ρ₁.toGL ⊤ →
      (∃ η : HeckeChar F, IsUnitaryHeckeChar η ∧ ¬ η.IsTrivial ∧ (η.npow 2).IsTrivial ∧
        IsAutomorphicIso F 6 (twistSubmodule η V_R) (twistSubmodule η W_R) V_R W_R) ∨
      (∃ G : Subgroup (Equiv.Perm (Fin 3)),
        (∀ a b : Fin 3, ∃ g ∈ G, g a = b) ∧
        ∀ H : Subgroup (Equiv.Perm (Fin 3)), H ≤ G → H.relIndex G ≤ 2 →
          (∃ g₀ ∈ H, g₀ ≠ 1 ∧ g₀ ^ 3 = 1 ∧ ∀ h ∈ H, h = 1 ∨ h = g₀ ∨ h = g₀ ^ 2) →
          (H.relIndex G = 1 →
            ∃ χ : HeckeChar F, IsUnitaryHeckeChar χ ∧ ¬ χ.IsTrivial ∧ (χ.npow 3).IsTrivial ∧
              IsAutomorphicIso F 6 (twistSubmodule χ V_R) (twistSubmodule χ W_R) V_R W_R) ∧
          (H.relIndex G = 2 →
            ∃ (D : Type) (_ : Field D) (_ : NumberField D) (_ : Algebra F D) (η : HeckeChar F),
              IsPrimeCyclicExtension F D 2 η ∧
              ∀ (V_piD W_piD V_RD W_RD : Submodule ℂ (AdelicGL D 6 → ℂ)),
                IsCuspidalAutomorphicRep D 6 V_piD W_piD →
                IsRegularAlgebraic D 6 V_piD W_piD →
                IsUnitaryNormalization D 6 V_piD W_piD V_RD W_RD t →
                IsBaseChange F D 6 V_RD W_RD V_R W_R →
                ∃ χ : HeckeChar D, IsUnitaryHeckeChar χ ∧ ¬ χ.IsTrivial ∧ (χ.npow 3).IsTrivial ∧
                  IsAutomorphicIso D 6 (twistSubmodule χ V_RD) (twistSubmodule χ W_RD) V_RD W_RD)) ∨
      (∃ H : Subgroup (AbsGal F), H.FiniteIndex ∧ HasLineOn ρ₂ H)) ∧
    (∀ (F : Type) [Field F] [NumberField F]
        {p : ℕ} [Fact p.Prime] (ρ : AlgClGaloisRep F p 6)
        (W : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p])),
      IsIrreducibleSubrep ρ.toGL ⊤ W →
      (Module.finrank (AlgebraicClosure ℚ_[p]) W = 2 ∨
       Module.finrank (AlgebraicClosure ℚ_[p]) W = 3) →
      ¬ IsStronglyIrreducibleSubrep ρ.toGL W →
      ∃ H : Subgroup (AbsGal F), H.FiniteIndex ∧ HasLineOn ρ H) ∧
    (∀ (F : Type) [Field F] [NumberField F]
        (V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)) (t : ℝ)
        (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (ρ : AlgClGaloisRep F p 6)
        (A B : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p])),
      IsCuspidalAutomorphicRep F 6 V_pi W_pi →
      IsRegularAlgebraic F 6 V_pi W_pi →
      IsUnitaryNormalization F 6 V_pi W_pi V_R W_R t →
      IsAttachedMember F 6 V_R W_R t p ι ρ →
      (∀ H : Subgroup (AbsGal F), H.FiniteIndex → ¬ HasLineOn ρ H) →
      IsIrreducibleSubrep ρ.toGL ⊤ A → IsIrreducibleSubrep ρ.toGL ⊤ B →
      IsCompl A B →
      Module.finrank (AlgebraicClosure ℚ_[p]) A = 2 →
      Module.finrank (AlgebraicClosure ℚ_[p]) B = 4 →
      ¬ IsStronglyIrreducibleSubrep ρ.toGL B →
      ∃ (η a : HeckeChar F) (S : Finset (HeightOneSpectrum (𝓞 F))) (α : SatakeFamily F 6),
        IsUnitaryHeckeChar η ∧ ¬ η.IsTrivial ∧ (η.npow 2).IsTrivial ∧
        IsSatakeFamilyOf F 6 V_R W_R S α ∧
        ∀ v, v ∉ S → IsHeckeCharUnramifiedAt η v ∧ IsHeckeCharUnramifiedAt a v ∧
          (heckeLocalVal F η v = 1 ∨
            (heckeLocalVal F η v = -1 ∧
             ∃ (A_v B_v : Multiset ℂˣ),
               A_v.card = 2 ∧
               (A_v.prod : ℂ) = heckeLocalVal F a v ∧
               B_v.map ((-1 : ℂˣ) * ·) = B_v ∧
               stdSpectrum (α v) = (A_v + B_v).map Units.val)))
  /-- Humphreys / Borel classification of connected derived actions in dimensions 3, 4, and 6
  (eq. (6.2)), linked directly to `HasDerivedAction6 ρ act.toDerivedAction6`
  (`connectedDerivedMonodromy ρ.toGL`), plus Borel–Chebotarev centered torus comparison (6.1):
  (1) Dim 3 (`T` strongly irreducible): either `¬ HasPotentialBilinearForm ρT` (`SL_3`), OR `SO_3`
      giving a unitary Hecke character `c` and `SO_3(ℂ)` Frobenius matrices `M_v` (`M_vᵀ M_v = 1`,
      `det M_v = 1`) whose eigenvalues times `c_v` lie in `stdSpectrum (α v)` (the §4.4 proof that
      `1` is an eigenvalue of `M_v` and contradiction with Prop 4.1 are proved in Lean).
  (2) Dim 4 (`B` strongly irreducible in `2 + 4`): either `HasDerivedAction6 ρ .sl2ProdSl4`
      (`SL_2 × SL_4`), OR `B` preserves a nondegenerate bilinear form giving a rank-6 Prop 3.2 split.
  (3) Dim 6 (`ρ` strongly irreducible): `∃ act : IrredDerivedAction6, HasDerivedAction6 ρ act.toDerivedAction6`.
  (4) For ANY `act : IrredDerivedAction6` realized by a strongly irreducible attached member `ρ`
      (`HasDerivedAction6 ρ act.toDerivedAction6`), `{sp6, so6, sym5Sl2, sl2TensorSo3}` give an
      ordinary multiplier `d`, AND against ANY other attached member `ρ₂` failing strong
      irreducibility (`¬ IsStronglyIrreducibleSubrep ρ₂.toGL ⊤`), Borel–Chebotarev centered torus
      comparison (6.1) produces a proper zero-sum subset of the centered weights of `act`
      (contradicted in Lean for `sl6`, `sl2TensorSl3`, `sym2Sl3`, and `sym5Sl2`!). -/
  weyl_dim346_classification :
    (∀ (F : Type) [Field F] [NumberField F]
        (V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)) (t : ℝ)
        (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (ρ : AlgClGaloisRep F p 6)
        (T : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]))
        (ρT : AbsGal F →* GL (Fin 3) (AlgebraicClosure ℚ_[p])),
      IsCuspidalAutomorphicRep F 6 V_pi W_pi →
      IsRegularAlgebraic F 6 V_pi W_pi →
      IsUnitaryNormalization F 6 V_pi W_pi V_R W_R t →
      IsAttachedMember F 6 V_R W_R t p ι ρ →
      IsStronglyIrreducibleSubrep ρ.toGL T →
      Module.finrank (AlgebraicClosure ℚ_[p]) T = 3 →
      (∃ e : (Fin 3 → AlgebraicClosure ℚ_[p]) ≃ₗ[AlgebraicClosure ℚ_[p]] T,
        ∀ (g : AbsGal F) (x : Fin 3 → AlgebraicClosure ℚ_[p]),
          (e (Matrix.mulVec (ρT g).val x)).1 = Matrix.mulVec (ρ.toGL g).val (e x).1) →
      (¬ HasPotentialBilinearForm ρT) ∨
      (∃ (c : HeckeChar F) (S : Finset (HeightOneSpectrum (𝓞 F))) (α : SatakeFamily F 6),
        IsUnitaryHeckeChar c ∧ IsSatakeFamilyOf F 6 V_R W_R S α ∧
        ∀ v, v ∉ S → IsHeckeCharUnramifiedAt c v ∧
          ∃ M_v : Matrix (Fin 3) (Fin 3) ℂ,
            M_v.transpose * M_v = 1 ∧ M_v.det = 1 ∧
            ∀ μ : ℂ, (M_v - μ • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det = 0 →
              heckeLocalVal F c v * μ ∈ stdSpectrum (α v))) ∧
    (∀ (F : Type) [Field F] [NumberField F]
        (V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)) (t : ℝ) (ω_R : HeckeChar F)
        (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (ρ : AlgClGaloisRep F p 6)
        (A B : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]))
        (ρB : AbsGal F →* GL (Fin 4) (AlgebraicClosure ℚ_[p])),
      IsCuspidalAutomorphicRep F 6 V_pi W_pi →
      IsRegularAlgebraic F 6 V_pi W_pi →
      IsUnitaryNormalization F 6 V_pi W_pi V_R W_R t →
      HasCentralCharacter F 6 V_R W_R ω_R →
      IsAttachedMember F 6 V_R W_R t p ι ρ →
      IsStronglyIrreducibleSubrep ρ.toGL A → IsStronglyIrreducibleSubrep ρ.toGL B →
      IsCompl A B →
      Module.finrank (AlgebraicClosure ℚ_[p]) A = 2 →
      Module.finrank (AlgebraicClosure ℚ_[p]) B = 4 →
      (∃ e : (Fin 4 → AlgebraicClosure ℚ_[p]) ≃ₗ[AlgebraicClosure ℚ_[p]] B,
        ∀ (g : AbsGal F) (x : Fin 4 → AlgebraicClosure ℚ_[p]),
          (e (Matrix.mulVec (ρB g).val x)).1 = Matrix.mulVec (ρ.toGL g).val (e x).1) →
      (HasDerivedAction6 ρ .sl2ProdSl4) ∨
      (∃ (b m : HeckeChar F) (S : Finset (HeightOneSpectrum (𝓞 F))) (α : SatakeFamily F 6),
        IsSatakeFamilyOf F 6 V_R W_R S α ∧
        (∀ x, (ω_R.mul ω_R) x = ((m.npow 6).mul ((b.mul m.inv).npow 2)) x) ∧
        ∀ v, v ∉ S → IsHeckeCharUnramifiedAt b v ∧ IsHeckeCharUnramifiedAt m v ∧
          ∃ (W_v B_v : Multiset ℂˣ) (m_u : ℂˣ),
            B_v.card = 2 ∧ (B_v.prod : ℂ) = heckeLocalVal F b v ∧
            (m_u : ℂ) = heckeLocalVal F m v ∧
            Rank6BigImage.vl (Rank6BigImage.dualL W_v) * Rank6BigImage.ch m_u =
              Rank6BigImage.vl W_v ∧
            stdSpectrum (α v) = (W_v + B_v).map Units.val)) ∧
    (∀ (F : Type) [Field F] [NumberField F]
        (V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)) (t : ℝ)
        (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (ρ : AlgClGaloisRep F p 6),
      IsCuspidalAutomorphicRep F 6 V_pi W_pi →
      IsRegularAlgebraic F 6 V_pi W_pi →
      IsUnitaryNormalization F 6 V_pi W_pi V_R W_R t →
      IsAttachedMember F 6 V_R W_R t p ι ρ →
      IsStronglyIrreducibleSubrep ρ.toGL ⊤ →
      ∃ act : IrredDerivedAction6, HasDerivedAction6 ρ act.toDerivedAction6) ∧
    (∀ (F : Type) [Field F] [NumberField F]
        (V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)) (t : ℝ)
        (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (ρ : AlgClGaloisRep F p 6)
        (act : IrredDerivedAction6),
      IsCuspidalAutomorphicRep F 6 V_pi W_pi →
      IsRegularAlgebraic F 6 V_pi W_pi →
      IsUnitaryNormalization F 6 V_pi W_pi V_R W_R t →
      IsAttachedMember F 6 V_R W_R t p ι ρ →
      IsStronglyIrreducibleSubrep ρ.toGL ⊤ →
      HasDerivedAction6 ρ act.toDerivedAction6 →
      ((act = .sp6 ∨ act = .so6 ∨ act = .sym5Sl2 ∨ act = .sl2TensorSo3) →
        ∃ d : HeckeChar F, IsOrdinaryMultiplier F 6 V_R W_R d) ∧
      (∀ (p₂ : ℕ) [Fact p₂.Prime] (ι₂ : AlgebraicClosure ℚ_[p₂] ≃+* ℂ) (ρ₂ : AlgClGaloisRep F p₂ 6),
        IsAttachedMember F 6 V_R W_R t p₂ ι₂ ρ₂ →
        ¬ IsStronglyIrreducibleSubrep ρ₂.toGL ⊤ →
        (act = .sl6 →
          ∃ S : Finset (Fin 6), S.Nonempty ∧ S ≠ Finset.univ ∧
            ∀ u : Fin 6 → ℚ, (∑ i : Fin 6, u i) = 0 → (∑ i ∈ S, u i) = 0) ∧
        (act = .sl2TensorSl3 →
          ∃ S : Finset (Fin 2 × Fin 3), S.Nonempty ∧ S ≠ Finset.univ ∧
            ∀ (x : ℚ) (u : Fin 3 → ℚ), (∑ j : Fin 3, u j) = 0 →
              (∑ q ∈ S, ((if q.1 = 0 then x else -x) + u q.2)) = 0) ∧
        (act = .sym2Sl3 →
          ∃ S : Finset (Fin 2 × Fin 3), S.Nonempty ∧ S ≠ Finset.univ ∧
            (∀ u : Fin 3 → ℚ, (∑ j : Fin 3, u j) = 0 →
              (∑ q ∈ S, (if q.1 = 0 then 2 * u q.2 else -u q.2)) = 0) ∧
            ((S = Finset.univ.filter (fun q => q.1 = 0) ∨
              S = Finset.univ.filter (fun q => q.1 = 1)) →
              ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
                ∀ u : Fin 3 → ℤ, (∑ j : Fin 3, u j) = 0 →
                  Multiset.ofList [2 * u 0, 2 * u 1, 2 * u 2] =
                    Multiset.ofList [s * (-u 0), s * (-u 1), s * (-u 2)])) ∧
        (act = .sym5Sl2 →
          ∃ dims : List ℕ, (∀ d ∈ dims, 1 ≤ d ∧ d < 6) ∧
            (dims.map sl2IrredWeights).sum = {-5, -3, -1, 1, 3, 5})))
  /-- Goursat's lemma for simple Lie algebras + `[BH, Thm 1.1]` + Dirichlet unit theorem (`[BB]` (2.2)):
  (1) For two strongly irreducible `SL_3` blocks `A, B` in `3 + 3`: their determinants `a, b` are
      algebraic Hecke characters in Galois normalization (`IsAlgebraicInGaloisNorm F 3 t`), and
      Goursat's lemma gives `sl3ProdSl3`, parallel `(7.1)`, or dual `sl3Dual` (with `(7.2)` if
      `b / a` has finite order).
  (2) For three strongly irreducible `SL_2` planes `A₁, A₂, A₃` in `2 + 2 + 2` without an ordinary
      multiplier: their determinants `a₁, a₂, a₃` are algebraic Hecke characters in Galois
      normalization; either two share an `SL_2` factor (giving a Prop 3.2 split on `F`), OR
      `HasDerivedAction6 ρ₀ .sl2Cubed` and any finite-order ratio `a_i / a_j` yields a Prop 3.2
      split over a `IsPrimeCyclicTower`! (Lean itself proves `HasInfiniteOrder` for all three ratios
      AND proves `¬ NumberField.IsTotallyReal F` from part (3)!)
  (3) Dirichlet unit theorem + `[BB]` (2.2) (Paper §2.2): over a totally real field `F`, any
      plane determinant character `a` (in ambient unitary spectra) of a 2D subrepresentation of an
      attached member of a regular algebraic `GL_6` cusp has finite order! -/
  goursat_pair_of_blocks :
    (∀ (F : Type) [Field F] [NumberField F]
        (V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)) (t : ℝ) (ω_R : HeckeChar F)
        (p₀ : ℕ) [Fact p₀.Prime] (ι₀ : AlgebraicClosure ℚ_[p₀] ≃+* ℂ) (ρ₀ : AlgClGaloisRep F p₀ 6)
        (A B : Submodule (AlgebraicClosure ℚ_[p₀]) (Fin 6 → AlgebraicClosure ℚ_[p₀]))
        (ρA ρB : AbsGal F →* GL (Fin 3) (AlgebraicClosure ℚ_[p₀])),
      IsCuspidalAutomorphicRep F 6 V_pi W_pi →
      IsRegularAlgebraic F 6 V_pi W_pi →
      IsUnitaryNormalization F 6 V_pi W_pi V_R W_R t →
      HasCentralCharacter F 6 V_R W_R ω_R →
      IsAttachedMember F 6 V_R W_R t p₀ ι₀ ρ₀ →
      IsStronglyIrreducibleSubrep ρ₀.toGL A → IsStronglyIrreducibleSubrep ρ₀.toGL B →
      IsCompl A B →
      Module.finrank (AlgebraicClosure ℚ_[p₀]) A = 3 →
      Module.finrank (AlgebraicClosure ℚ_[p₀]) B = 3 →
      (∃ eA : (Fin 3 → AlgebraicClosure ℚ_[p₀]) ≃ₗ[AlgebraicClosure ℚ_[p₀]] A,
        ∀ g x, (eA (Matrix.mulVec (ρA g).val x)).1 = Matrix.mulVec (ρ₀.toGL g).val (eA x).1) →
      (∃ eB : (Fin 3 → AlgebraicClosure ℚ_[p₀]) ≃ₗ[AlgebraicClosure ℚ_[p₀]] B,
        ∀ g x, (eB (Matrix.mulVec (ρB g).val x)).1 = Matrix.mulVec (ρ₀.toGL g).val (eB x).1) →
      ¬ HasPotentialBilinearForm ρA → ¬ HasPotentialBilinearForm ρB →
      ∃ a b : HeckeChar F,
        IsAlgebraicInGaloisNorm F 3 t a ∧ IsAlgebraicInGaloisNorm F 3 t b ∧
        IsBlockDetHeckeChar F ι₀ ρ₀ A t a ∧ IsBlockDetHeckeChar F ι₀ ρ₀ B t b ∧
        (∀ x, ω_R x = (a.mul b) x) ∧
        ((HasDerivedAction6 ρ₀ .sl3ProdSl3 ∧ ¬ ∃ d : HeckeChar F, IsOrdinaryMultiplier F 6 V_R W_R d) ∨
         (∃ (u : HeckeChar F) (S : Finset (HeightOneSpectrum (𝓞 F))) (α : SatakeFamily F 6),
            HasInfiniteOrder u ∧ IsSatakeFamilyOf F 6 V_R W_R S α ∧
            (∀ x, ω_R x = ((a.mul a).mul (u.npow 3)) x) ∧
            ∀ v, v ∉ S → IsHeckeCharUnramifiedAt a v ∧ IsHeckeCharUnramifiedAt u v ∧
              ∃ (A_v : Multiset ℂˣ) (u_v : ℂˣ),
                A_v.card = 3 ∧ (A_v.prod : ℂ) = heckeLocalVal F a v ∧
                (u_v : ℂ) = heckeLocalVal F u v ∧
                stdSpectrum (α v) = (A_v + A_v.map (u_v * ·)).map Units.val) ∨
         (HasDerivedAction6 ρ₀ .sl3Dual ∧
          ∃ m : HeckeChar F,
            IsUnitaryHeckeChar m ∧ IsOrdinaryMultiplier F 6 V_R W_R m ∧
            (∀ x, ω_R x = (m.npow 3) x) ∧
            ((∃ k : ℕ, 1 ≤ k ∧ ((b.mul a.inv).npow k).IsTrivial) →
              ∃ (D : Type) (_ : Field D) (_ : NumberField D) (_ : Algebra F D)
                (V_piD W_piD V_RD W_RD : Submodule ℂ (AdelicGL D 6 → ℂ))
                (a_D m_D : HeckeChar D) (S_D : Finset (HeightOneSpectrum (𝓞 D))) (α_D : SatakeFamily D 6),
                IsPrimeCyclicTower F V_pi W_pi V_R W_R t D V_piD W_piD V_RD W_RD ∧
                IsCuspidalAutomorphicRep D 6 V_piD W_piD ∧
                IsUnitaryNormalization D 6 V_piD W_piD V_RD W_RD t ∧
                IsUnitaryHeckeChar a_D ∧ IsUnitaryHeckeChar m_D ∧
                HasCentralCharacter D 6 V_RD W_RD (m_D.npow 3) ∧
                (∀ x, (a_D.mul a_D) x = (m_D.npow 3) x) ∧
                IsSatakeFamilyOf D 6 V_RD W_RD S_D α_D ∧
                ∀ w, w ∉ S_D → IsHeckeCharUnramifiedAt a_D w ∧ IsHeckeCharUnramifiedAt m_D w ∧
                  ∃ (A_w : Multiset ℂˣ) (m_w : ℂˣ),
                    A_w.card = 3 ∧ (A_w.prod : ℂ) = heckeLocalVal D a_D w ∧
                    (m_w : ℂ) = heckeLocalVal D m_D w ∧
                    stdSpectrum (α_D w) = (A_w + (Rank6BigImage.dualL A_w).map (m_w * ·)).map Units.val)))) ∧
    (∀ (F : Type) [Field F] [NumberField F]
        (V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)) (t : ℝ)
        (p₀ : ℕ) [Fact p₀.Prime] (ι₀ : AlgebraicClosure ℚ_[p₀] ≃+* ℂ) (ρ₀ : AlgClGaloisRep F p₀ 6)
        (A₁ A₂ A₃ : Submodule (AlgebraicClosure ℚ_[p₀]) (Fin 6 → AlgebraicClosure ℚ_[p₀])),
      IsCuspidalAutomorphicRep F 6 V_pi W_pi →
      IsRegularAlgebraic F 6 V_pi W_pi →
      IsUnitaryNormalization F 6 V_pi W_pi V_R W_R t →
      (¬ ∃ d : HeckeChar F, IsOrdinaryMultiplier F 6 V_R W_R d) →
      IsAttachedMember F 6 V_R W_R t p₀ ι₀ ρ₀ →
      IsStronglyIrreducibleSubrep ρ₀.toGL A₁ →
      IsStronglyIrreducibleSubrep ρ₀.toGL A₂ →
      IsStronglyIrreducibleSubrep ρ₀.toGL A₃ →
      Disjoint A₁ A₂ → Disjoint (A₁ ⊔ A₂) A₃ → A₁ ⊔ A₂ ⊔ A₃ = ⊤ →
      Module.finrank (AlgebraicClosure ℚ_[p₀]) A₁ = 2 →
      Module.finrank (AlgebraicClosure ℚ_[p₀]) A₂ = 2 →
      Module.finrank (AlgebraicClosure ℚ_[p₀]) A₃ = 2 →
      -- Either two planes share an `SL_2` factor (Prop 3.2 split on `F`):
      (∃ (ω_F b m : HeckeChar F) (S_F : Finset (HeightOneSpectrum (𝓞 F))) (α_F : SatakeFamily F 6),
        HasCentralCharacter F 6 V_R W_R ω_F ∧ IsUnitaryHeckeChar ω_F ∧
        IsSatakeFamilyOf F 6 V_R W_R S_F α_F ∧
        (∀ x, (ω_F.mul ω_F) x = ((m.npow 6).mul ((b.mul m.inv).npow 2)) x) ∧
        ∀ v, v ∉ S_F → IsHeckeCharUnramifiedAt b v ∧ IsHeckeCharUnramifiedAt m v ∧
          ∃ (W_v B_v : Multiset ℂˣ) (m_u : ℂˣ),
            B_v.card = 2 ∧ (B_v.prod : ℂ) = heckeLocalVal F b v ∧
            (m_u : ℂ) = heckeLocalVal F m v ∧
            Rank6BigImage.vl (Rank6BigImage.dualL W_v) * Rank6BigImage.ch m_u =
              Rank6BigImage.vl W_v ∧
            stdSpectrum (α_F v) = (W_v + B_v).map Units.val) ∨
      -- Or `SL_2³` with three algebraic plane determinants, where any finite-order ratio kills on a
      -- prime-cyclic tower to give a Prop 3.2 split:
      (HasDerivedAction6 ρ₀ .sl2Cubed ∧
        ∃ a₁ a₂ a₃ : HeckeChar F,
          IsAlgebraicInGaloisNorm F 2 t a₁ ∧
          IsAlgebraicInGaloisNorm F 2 t a₂ ∧
          IsAlgebraicInGaloisNorm F 2 t a₃ ∧
          IsBlockDetHeckeChar F ι₀ ρ₀ A₁ t a₁ ∧
          IsBlockDetHeckeChar F ι₀ ρ₀ A₂ t a₂ ∧
          IsBlockDetHeckeChar F ι₀ ρ₀ A₃ t a₃ ∧
          (((∃ k : ℕ, 1 ≤ k ∧ ((a₁.mul a₂.inv).npow k).IsTrivial) ∨
            (∃ k : ℕ, 1 ≤ k ∧ ((a₁.mul a₃.inv).npow k).IsTrivial) ∨
            (∃ k : ℕ, 1 ≤ k ∧ ((a₂.mul a₃.inv).npow k).IsTrivial)) →
           ∃ (D : Type) (_ : Field D) (_ : NumberField D)
             (V_piD W_piD V_RD W_RD : Submodule ℂ (AdelicGL D 6 → ℂ))
             (ω_D b m : HeckeChar D) (S_D : Finset (HeightOneSpectrum (𝓞 D))) (α_D : SatakeFamily D 6),
             IsPrimeCyclicTower F V_pi W_pi V_R W_R t D V_piD W_piD V_RD W_RD ∧
             IsCuspidalAutomorphicRep D 6 V_piD W_piD ∧
             IsUnitaryNormalization D 6 V_piD W_piD V_RD W_RD t ∧
             HasCentralCharacter D 6 V_RD W_RD ω_D ∧ IsUnitaryHeckeChar ω_D ∧
             IsSatakeFamilyOf D 6 V_RD W_RD S_D α_D ∧
             (∀ x, (ω_D.mul ω_D) x = ((m.npow 6).mul ((b.mul m.inv).npow 2)) x) ∧
             ∀ w, w ∉ S_D → IsHeckeCharUnramifiedAt b w ∧ IsHeckeCharUnramifiedAt m w ∧
               ∃ (W_w B_w : Multiset ℂˣ) (m_u : ℂˣ),
                 B_w.card = 2 ∧ (B_w.prod : ℂ) = heckeLocalVal D b w ∧
                 (m_u : ℂ) = heckeLocalVal D m w ∧
                 Rank6BigImage.vl (Rank6BigImage.dualL W_w) * Rank6BigImage.ch m_u =
                   Rank6BigImage.vl W_w ∧
                 stdSpectrum (α_D w) = (W_w + B_w).map Units.val))) ∧
    (∀ (F : Type) [Field F] [NumberField F], NumberField.IsTotallyReal F →
      ∀ (V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)) (t : ℝ)
        (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (ρ : AlgClGaloisRep F p 6)
        (A : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]))
        (a : HeckeChar F),
        IsCuspidalAutomorphicRep F 6 V_pi W_pi →
        IsRegularAlgebraic F 6 V_pi W_pi →
        IsUnitaryNormalization F 6 V_pi W_pi V_R W_R t →
        IsAttachedMember F 6 V_R W_R t p ι ρ →
        Module.finrank (AlgebraicClosure ℚ_[p]) A = 2 →
        IsAlgebraicInGaloisNorm F 2 t a →
        IsBlockDetHeckeChar F ι ρ A t a →
        ∃ m : ℕ, 1 ≤ m ∧ (a.npow m).IsTrivial)
  /-- Borel–Chebotarev centered torus-weight transfer across attached members (§§6.2, 7.2–7.3, 8.3–8.4):
  (1) Exterior-cube transfer from a `3 + 3` member `ρ₀` (`sl3ProdSl3` or `sl3Dual` with infinite-order
      `b / a`) to ANY other attached member `ρ` (note: derived torus ranks are `SL_3×SL_3` = 4,
      `SL_6` = 5, `Sp_6/SO_6/SL_2⊗SL_3` = 3, `SL_2⊗SO_3/Sym² SL_3` = 2, `Sym⁵ SL_2` = 1; excluding
      `Sym² SL_3` and `Sym⁵ SL_2` by rank leaves the 5 actions whose centered weights have no zero
      triple — proved in Lean!).
  (2) Exterior-square transfer between `2 + 4` (`SL_2 × SL_4`) and `2 + 2 + 2` (`SL_2³`) without an
      ordinary multiplier (requiring full `2 + 2 + 2` decomposition witness, supplying uniqueness of
      the `2 + 4` plane determinant `a` and its `1 / ā` conjugate test from which Lean proves
      `IsUnitaryHeckeChar a`, plus the §8.3 density-1 common individual plane polynomials!).
  (3) Good-place Galois-conjugation specialization at `v₀ ∉ S_good` (§8.4). -/
  chebotarev_torus_transfer :
    (∀ (F : Type) [Field F] [NumberField F]
        (V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)) (t : ℝ)
        (p₀ : ℕ) [Fact p₀.Prime] (ι₀ : AlgebraicClosure ℚ_[p₀] ≃+* ℂ) (ρ₀ : AlgClGaloisRep F p₀ 6)
        (a b : HeckeChar F)
        (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (ρ : AlgClGaloisRep F p 6),
      IsCuspidalAutomorphicRep F 6 V_pi W_pi →
      IsRegularAlgebraic F 6 V_pi W_pi →
      IsUnitaryNormalization F 6 V_pi W_pi V_R W_R t →
      IsAttachedMember F 6 V_R W_R t p₀ ι₀ ρ₀ →
      IsAttachedMember F 6 V_R W_R t p ι ρ →
      (HasDerivedAction6 ρ₀ .sl3ProdSl3 ∨
        (HasDerivedAction6 ρ₀ .sl3Dual ∧ HasInfiniteOrder (b.mul a.inv))) →
      (∃ A B : Submodule (AlgebraicClosure ℚ_[p₀]) (Fin 6 → AlgebraicClosure ℚ_[p₀]),
        IsStronglyIrreducibleSubrep ρ₀.toGL A ∧ IsStronglyIrreducibleSubrep ρ₀.toGL B ∧
        IsCompl A B ∧
        Module.finrank (AlgebraicClosure ℚ_[p₀]) A = 3 ∧
        Module.finrank (AlgebraicClosure ℚ_[p₀]) B = 3 ∧
        IsBlockDetHeckeChar F ι₀ ρ₀ A t a ∧ IsBlockDetHeckeChar F ι₀ ρ₀ B t b) →
      (HasPartition222 ρ →
        ∃ S : Finset (Fin 2 × Fin 3), S.card = 3 ∧
          ∀ e : Fin 3 → ℚ, (∑ q ∈ S, (if q.1 = 0 then e q.2 else -e q.2)) = 0) ∧
      (HasPartition24 ρ →
        (∃ S : Finset (Fin 2 ⊕ Fin 4), S.card = 3 ∧
          (∑ q ∈ S, match q with | Sum.inl i => if i = 0 then (1 : ℚ) else -1 | Sum.inr _ => 0) = 0 ∧
          (∀ w : Fin 4 → ℚ, (∑ j : Fin 4, w j) = 0 →
            (∑ q ∈ S, match q with | Sum.inl _ => 0 | Sum.inr j => w j) = 0)) ∨
        (∃ (S : Finset (Fin 2 ⊕ Fin 4)) (w4 : Fin 4 → ℤ), S.card = 3 ∧
          (∑ q ∈ S, match q with | Sum.inl i => if i = 0 then (1 : ℤ) else -1 | Sum.inr _ => 0) = 0 ∧
          (∀ j : Fin 4, Odd (w4 j)) ∧
          (∑ q ∈ S, match q with | Sum.inl _ => (0 : ℤ) | Sum.inr j => w4 j) = 0) ∨
        (∃ (S : Finset (Fin 2 ⊕ Fin 4)) (w : Fin 2 ⊕ Fin 4 → ℤ), S.card = 3 ∧
          (∀ q ∈ S, Odd (w q)) ∧ (∑ q ∈ S, w q) = 0)) ∧
      (IsStronglyIrreducibleSubrep ρ.toGL ⊤ →
        (HasDerivedAction6 ρ₀ .sl3Dual → ¬ HasInfiniteOrder (b.mul a.inv)) ∧
        (HasDerivedAction6 ρ₀ .sl3ProdSl3 →
          (∃ S : Finset (Fin 6), S.card = 3 ∧
            ∀ u : Fin 6 → ℚ, (∑ i : Fin 6, u i) = 0 → (∑ i ∈ S, u i) = 0) ∨
          (∃ S : Finset (Fin 2 × Fin 3), S.card = 3 ∧
            ∀ e : Fin 3 → ℚ, (∑ q ∈ S, (if q.1 = 0 then e q.2 else -e q.2)) = 0) ∨
          (∃ S : Finset (Fin 2 × Fin 3), S.card = 3 ∧
            ∀ (x : ℚ) (u : Fin 3 → ℚ), (∑ j : Fin 3, u j) = 0 →
              (∑ q ∈ S, ((if q.1 = 0 then x else -x) + u q.2)) = 0) ∨
          (∃ S : Finset (Fin 2 × Fin 3), S.card = 3 ∧
            ∀ x y : ℤ, (∑ q ∈ S, (if q.1 = 0 then 1 else -1) *
              (x + (if q.2 = 0 then 0 else if q.2 = 1 then y else -y))) = 0))) ∧
      (HasPartition33 ρ →
        (∀ S : Finset (Fin 2 × Fin 3), S.card = 3 →
          (∀ u v : Fin 3 → ℚ, (∑ j : Fin 3, u j) = 0 → (∑ j : Fin 3, v j) = 0 →
            (∑ q ∈ S, if q.1 = 0 then u q.2 else v q.2) = 0) →
          S = Finset.univ.filter (fun q => q.1 = 0) ∨ S = Finset.univ.filter (fun q => q.1 = 1)) →
        (∀ S : Finset (Fin 2 × Fin 3), S.card = 3 →
          (∀ u : Fin 3 → ℚ, (∑ j : Fin 3, u j) = 0 →
            (∑ q ∈ S, if q.1 = 0 then u q.2 else -u q.2) = 0) →
          S = Finset.univ.filter (fun q => q.1 = 0) ∨ S = Finset.univ.filter (fun q => q.1 = 1)) →
        (∃ A B : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]),
          IsStronglyIrreducibleSubrep ρ.toGL A ∧ IsStronglyIrreducibleSubrep ρ.toGL B ∧
          IsCompl A B ∧
          Module.finrank (AlgebraicClosure ℚ_[p]) A = 3 ∧
          Module.finrank (AlgebraicClosure ℚ_[p]) B = 3 ∧
          ((IsBlockDetHeckeChar F ι ρ A t a ∧ IsBlockDetHeckeChar F ι ρ B t b) ∨
           (IsBlockDetHeckeChar F ι ρ A t b ∧ IsBlockDetHeckeChar F ι ρ B t a))) ∧
        (HasDerivedAction6 ρ₀ .sl3ProdSl3 → HasDerivedAction6 ρ .sl3ProdSl3) ∧
        (HasDerivedAction6 ρ₀ .sl3Dual → HasDerivedAction6 ρ .sl3Dual))) ∧
    -- (2) Exterior-square transfer between `2 + 4` and `2 + 2 + 2` without ordinary multiplier:
    (∀ (F : Type) [Field F] [NumberField F]
        (V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)) (t : ℝ)
        (p₀ : ℕ) [Fact p₀.Prime] (ι₀ : AlgebraicClosure ℚ_[p₀] ≃+* ℂ) (ρ₀ : AlgClGaloisRep F p₀ 6)
        (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (ρ : AlgClGaloisRep F p 6),
      IsCuspidalAutomorphicRep F 6 V_pi W_pi →
      IsRegularAlgebraic F 6 V_pi W_pi →
      IsUnitaryNormalization F 6 V_pi W_pi V_R W_R t →
      IsAttachedMember F 6 V_R W_R t p₀ ι₀ ρ₀ →
      IsAttachedMember F 6 V_R W_R t p ι ρ →
      (¬ ∃ d : HeckeChar F, IsOrdinaryMultiplier F 6 V_R W_R d) →
      (HasDerivedAction6 ρ₀ .sl2Cubed → HasDerivedAction6 ρ .sl2ProdSl4 →
        ∃ S₁ S₂ : Finset (Fin 2 ⊕ Fin 4), S₁ ≠ S₂ ∧ S₁.card = 2 ∧ S₂.card = 2 ∧
          (∀ (x : ℚ) (u : Fin 4 → ℚ), (∑ j : Fin 4, u j) = 0 →
            (∑ q ∈ S₁, match q with | Sum.inl i => if i = 0 then x else -x | Sum.inr j => u j) = 0) ∧
          (∀ (x : ℚ) (u : Fin 4 → ℚ), (∑ j : Fin 4, u j) = 0 →
            (∑ q ∈ S₂, match q with | Sum.inl i => if i = 0 then x else -x | Sum.inr j => u j) = 0)) ∧
      -- Within `2 + 4`, unique zero-sum pair pins a single algebraic `a` (plus `1 / ā = a`, from
      -- which Lean proves `IsUnitaryHeckeChar a`!) and common individual polynomials on density-1 `T`:
      (HasDerivedAction6 ρ₀ .sl2ProdSl4 →
        (∀ S : Finset (Fin 2 ⊕ Fin 4), S.card = 2 →
          (∀ (x : ℚ) (u : Fin 4 → ℚ), (∑ j : Fin 4, u j) = 0 →
            (∑ q ∈ S, match q with | Sum.inl i => if i = 0 then x else -x | Sum.inr j => u j) = 0) →
          S = {Sum.inl 0, Sum.inl 1}) →
        ∃ (a : HeckeChar F) (S_bad : Finset (HeightOneSpectrum (𝓞 F)))
          (T : Set (HeightOneSpectrum (𝓞 F)))
          (P_A P_B : HeightOneSpectrum (𝓞 F) → Polynomial ℂ),
          IsAlgebraicInGaloisNorm F 2 t a ∧
          (∀ x : IdeleGroup F, (a x : ℂ) = (starRingEnd ℂ (a x : ℂ))⁻¹) ∧
          HasDirichletDensityOne F T ∧
          ∀ (p' : ℕ) [Fact p'.Prime] (ι' : AlgebraicClosure ℚ_[p'] ≃+* ℂ) (ρ' : AlgClGaloisRep F p' 6),
            IsAttachedMember F 6 V_R W_R t p' ι' ρ' →
            HasDerivedAction6 ρ' .sl2ProdSl4 →
            ∃ (A B : Submodule (AlgebraicClosure ℚ_[p']) (Fin 6 → AlgebraicClosure ℚ_[p']))
              (hA_sub : IsSubrep ρ'.toGL ⊤ A) (hB_sub : IsSubrep ρ'.toGL ⊤ B),
              IsStronglyIrreducibleSubrep ρ'.toGL A ∧ IsStronglyIrreducibleSubrep ρ'.toGL B ∧
              IsCompl A B ∧
              Module.finrank (AlgebraicClosure ℚ_[p']) A = 2 ∧
              Module.finrank (AlgebraicClosure ℚ_[p']) B = 4 ∧
              IsBlockDetHeckeChar F ι' ρ' A t a ∧
              ∀ v ∈ T, v ∉ S_bad → ((p' : 𝓞 F) ∉ v.asIdeal) →
                IsUnramifiedAt ρ' v ∧
                ∀ (w : Ideal (AlgClosureIntegers F)) (frob : AbsGal F),
                  LiesOverPlace F v w → IsGeomFrobenius F v w frob →
                  blockCharPoly ι' ρ' A hA_sub frob = P_A v ∧
                  blockCharPoly ι' ρ' B hB_sub frob = P_B v) ∧
      -- Within `2 + 2 + 2`, requiring full source decomposition witness:
      (∀ (a₁ a₂ a₃ : HeckeChar F)
         (A₁ A₂ A₃ : Submodule (AlgebraicClosure ℚ_[p₀]) (Fin 6 → AlgebraicClosure ℚ_[p₀])),
        HasDerivedAction6 ρ₀ .sl2Cubed →
        IsStronglyIrreducibleSubrep ρ₀.toGL A₁ →
        IsStronglyIrreducibleSubrep ρ₀.toGL A₂ →
        IsStronglyIrreducibleSubrep ρ₀.toGL A₃ →
        Disjoint A₁ A₂ → Disjoint (A₁ ⊔ A₂) A₃ → A₁ ⊔ A₂ ⊔ A₃ = ⊤ →
        Module.finrank (AlgebraicClosure ℚ_[p₀]) A₁ = 2 →
        Module.finrank (AlgebraicClosure ℚ_[p₀]) A₂ = 2 →
        Module.finrank (AlgebraicClosure ℚ_[p₀]) A₃ = 2 →
        IsBlockDetHeckeChar F ι₀ ρ₀ A₁ t a₁ →
        IsBlockDetHeckeChar F ι₀ ρ₀ A₂ t a₂ →
        IsBlockDetHeckeChar F ι₀ ρ₀ A₃ t a₃ →
        HasInfiniteOrder (a₁.mul a₂.inv) →
        HasInfiniteOrder (a₁.mul a₃.inv) →
        HasInfiniteOrder (a₂.mul a₃.inv) →
        (∀ S : Finset (Fin 2 × Fin 3), S.card = 2 →
          (∀ e : Fin 3 → ℚ, (∑ q ∈ S, (if q.1 = 0 then e q.2 else -e q.2)) = 0) →
          ∃ j : Fin 3, S = {(0, j), (1, j)}) →
        ∃ (S_bad : Finset (HeightOneSpectrum (𝓞 F))) (T : Set (HeightOneSpectrum (𝓞 F)))
          (P_plane : Fin 3 → HeightOneSpectrum (𝓞 F) → Polynomial ℂ),
          HasDirichletDensityOne F T ∧
          ∀ (p' : ℕ) [Fact p'.Prime] (ι' : AlgebraicClosure ℚ_[p'] ≃+* ℂ) (ρ' : AlgClGaloisRep F p' 6),
            IsAttachedMember F 6 V_R W_R t p' ι' ρ' →
            HasDerivedAction6 ρ' .sl2Cubed →
            ∃ (B₁ B₂ B₃ : Submodule (AlgebraicClosure ℚ_[p']) (Fin 6 → AlgebraicClosure ℚ_[p']))
              (hB₁_sub : IsSubrep ρ'.toGL ⊤ B₁) (hB₂_sub : IsSubrep ρ'.toGL ⊤ B₂)
              (hB₃_sub : IsSubrep ρ'.toGL ⊤ B₃),
              IsStronglyIrreducibleSubrep ρ'.toGL B₁ ∧
              IsStronglyIrreducibleSubrep ρ'.toGL B₂ ∧
              IsStronglyIrreducibleSubrep ρ'.toGL B₃ ∧
              Disjoint B₁ B₂ ∧ Disjoint (B₁ ⊔ B₂) B₃ ∧ B₁ ⊔ B₂ ⊔ B₃ = ⊤ ∧
              Module.finrank (AlgebraicClosure ℚ_[p']) B₁ = 2 ∧
              Module.finrank (AlgebraicClosure ℚ_[p']) B₂ = 2 ∧
              Module.finrank (AlgebraicClosure ℚ_[p']) B₃ = 2 ∧
              ∃ π_perm : Equiv.Perm (Fin 3),
                IsBlockDetHeckeChar F ι' ρ' B₁ t (![a₁, a₂, a₃] (π_perm 0)) ∧
                IsBlockDetHeckeChar F ι' ρ' B₂ t (![a₁, a₂, a₃] (π_perm 1)) ∧
                IsBlockDetHeckeChar F ι' ρ' B₃ t (![a₁, a₂, a₃] (π_perm 2)) ∧
                ∀ v ∈ T, v ∉ S_bad → ((p' : 𝓞 F) ∉ v.asIdeal) →
                  IsUnramifiedAt ρ' v ∧
                  ∀ (w : Ideal (AlgClosureIntegers F)) (frob : AbsGal F),
                    LiesOverPlace F v w → IsGeomFrobenius F v w frob →
                    blockCharPoly ι' ρ' B₁ hB₁_sub frob = P_plane (π_perm 0) v ∧
                    blockCharPoly ι' ρ' B₂ hB₂_sub frob = P_plane (π_perm 1) v ∧
                    blockCharPoly ι' ρ' B₃ hB₃_sub frob = P_plane (π_perm 2) v)) ∧
    -- (3) Good-place Galois-conjugation specialization at `v₀ ∉ S_good` (§8.4):
    (∀ (F : Type) [Field F] [NumberField F], IsTotallyRealOrCM F →
      ∀ (V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)) (t : ℝ)
        (E K : Type) [Field E] [NumberField E] [Field K] [Algebra E K] [Normal E K]
        (σ_K : K →+* ℂ) (S_good : Finset (HeightOneSpectrum (𝓞 F))) (α_good : SatakeFamily F 6)
        (v₀ : HeightOneSpectrum (𝓞 F)) (P_E : Polynomial E) (r : Fin 6 → K),
      IsCuspidalAutomorphicRep F 6 V_pi W_pi →
      IsRegularAlgebraic F 6 V_pi W_pi →
      IsUnitaryNormalization F 6 V_pi W_pi V_R W_R t →
      IsSatakeFamilyOf F 6 V_R W_R S_good α_good →
      (∀ v : HeightOneSpectrum (𝓞 F), v ∉ S_good →
        ∃ P_v : Polynomial E,
          P_v.map (σ_K.comp (algebraMap E K)) =
            ∏ i : Fin 6, (Polynomial.X - Polynomial.C
              (((placeNorm F v : ℂ) ^ (-(t - (5 / 2 : ℝ)) : ℂ)) * α_good v i))) →
      v₀ ∉ S_good →
      P_E.natDegree = 6 → Function.Injective r → (∀ i, r i ≠ 0) →
      (∀ i, Polynomial.aeval (r i) P_E = 0) →
      Multiset.ofList (List.ofFn fun i => σ_K (r i)) =
        Multiset.ofList (List.ofFn fun i =>
          ((placeNorm F v₀ : ℂ) ^ (-(t - (5 / 2 : ℝ)) : ℂ)) * α_good v₀ i) →
      ((∃ d : HeckeChar F, IsOrdinaryMultiplier F 6 V_R W_R d) →
        ∃ d_K : K, (Finset.univ.val.map fun i => d_K / r i) = Finset.univ.val.map r) ∧
      ((¬ ∃ d : HeckeChar F, IsOrdinaryMultiplier F 6 V_R W_R d) →
        ∀ part : Partition6, part ≠ .irred →
        (∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (ρ : AlgClGaloisRep F p 6),
          IsAttachedMember F 6 V_R W_R t p ι ρ → HasPartition6 ρ part) →
        ∃ H : Multiset (Finset (Fin 6)), H ≠ 0 ∧ Multiset.card H ≤ 3 ∧
          (∀ S ∈ H, S.card = 2 ∨ S.card = 3) ∧
          ∀ g : K ≃ₐ[E] K, H.map (fun S => g (∏ i ∈ S, r i)) = H.map (fun S => ∏ i ∈ S, r i)))

end P102_1D.TheoremC
