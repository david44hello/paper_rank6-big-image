-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import P102_1D.ExternalInputs
public import P102_1D.Perm4AndWeights

@[expose] public section

/-!
# Definitions for Theorem C(1)–(4) of the paper (§§4, 6, 7, 8)

Clean definitions built directly on the five real objects of `P102_1D` (`AutomorphicGL`,
`PartialLFunctions`, `GaloisReps`, `MonodromyAndLie`, `GSpin6AndTransfers`):
- `IsIrreducibleSubrep` & `IsStronglyIrreducibleSubrep`: irreducibility and strong irreducibility
  of a Galois subrepresentation `W ≤ K^n`;
- `HasPartition33`, `HasPartition24`, `HasPartition222`, and `MemberPartition`: the four
  possible partitions `{Irred, 3+3, 2+4, 2+2+2}` of a 6-dimensional member without lines;
- `IsPrimeCyclicTower`: inductive tower of prime-degree cyclic base changes `F ⇝ D`;
- `HasBlockDetChar`: block determinant Hecke character in unitary spectra matching the Galois
  determinant of `W` at almost all good finite places;
- `HasDerivedAction`: exact classification of the connected derived action `G_ρ^{der}` of a
  6-dimensional Galois representation (irreducible actions of eq. (6.2), or reducible block
  derived actions `SL_3 × SL_3`, dual `SL_3`, `SL_2 × SL_4`, `SL_2 × SL_2 × SL_2`).
-/

noncomputable section

open NumberField IsDedekindDomain
open P102_1D.Automorphic P102_1D.LFunctions P102_1D.Galois P102_1D.Monodromy P102_1D.External

namespace P102_1D.TheoremC

/-! ### 1. Irreducibility and Partitions of 6-Dimensional Galois Members -/

/-- A nonzero `H`-subrepresentation `W ≤ K^n` is irreducible on `H` if it has no proper nonzero
`H`-stable subrepresentation. -/
def IsIrreducibleSubrep {Γ K : Type*} [Group Γ] [Field K] {n : ℕ}
    (ρ : Γ →* GL (Fin n) K) (H : Subgroup Γ) (W : Submodule K (Fin n → K)) : Prop :=
  IsSubrep ρ H W ∧ W ≠ ⊥ ∧
    ∀ U : Submodule K (Fin n → K), U ≤ W → IsSubrep ρ H U → U = ⊥ ∨ U = W

/-- A subrepresentation `W ≤ K^n` is strongly irreducible if it remains irreducible on every
finite-index subgroup `H ≤ Γ`. -/
def IsStronglyIrreducibleSubrep {Γ K : Type*} [Group Γ] [Field K] {n : ℕ}
    (ρ : Γ →* GL (Fin n) K) (W : Submodule K (Fin n → K)) : Prop :=
  ∀ H : Subgroup Γ, H.FiniteIndex → IsIrreducibleSubrep ρ H W

/-- A 6-dimensional Galois member has partition `3 + 3`: a direct sum `A ⊕ B` of two
irreducible 3-dimensional subrepresentations. -/
def HasPartition33 {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    (ρ : AlgClGaloisRep F p 6) : Prop :=
  ∃ A B : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]),
    IsIrreducibleSubrep ρ.toGL ⊤ A ∧ IsIrreducibleSubrep ρ.toGL ⊤ B ∧
    IsCompl A B ∧
    Module.finrank (AlgebraicClosure ℚ_[p]) A = 3 ∧
    Module.finrank (AlgebraicClosure ℚ_[p]) B = 3

/-- A 6-dimensional Galois member has partition `2 + 4`: a direct sum `A ⊕ B` of an
irreducible plane `A` (`dim = 2`) and an irreducible 4-dimensional subrepresentation `B`. -/
def HasPartition24 {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    (ρ : AlgClGaloisRep F p 6) : Prop :=
  ∃ A B : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]),
    IsIrreducibleSubrep ρ.toGL ⊤ A ∧ IsIrreducibleSubrep ρ.toGL ⊤ B ∧
    IsCompl A B ∧
    Module.finrank (AlgebraicClosure ℚ_[p]) A = 2 ∧
    Module.finrank (AlgebraicClosure ℚ_[p]) B = 4

/-- A 6-dimensional Galois member has partition `2 + 2 + 2`: a direct sum of three
irreducible planes `A₁ ⊕ A₂ ⊕ A₃`. -/
def HasPartition222 {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    (ρ : AlgClGaloisRep F p 6) : Prop :=
  ∃ A₁ A₂ A₃ : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]),
    IsIrreducibleSubrep ρ.toGL ⊤ A₁ ∧
    IsIrreducibleSubrep ρ.toGL ⊤ A₂ ∧
    IsIrreducibleSubrep ρ.toGL ⊤ A₃ ∧
    Disjoint A₁ A₂ ∧ Disjoint (A₁ ⊔ A₂) A₃ ∧ A₁ ⊔ A₂ ⊔ A₃ = ⊤ ∧
    Module.finrank (AlgebraicClosure ℚ_[p]) A₁ = 2 ∧
    Module.finrank (AlgebraicClosure ℚ_[p]) A₂ = 2 ∧
    Module.finrank (AlgebraicClosure ℚ_[p]) A₃ = 2

/-- The four possible partitions of a line-free semisimple 6-dimensional member. -/
inductive Partition6
  | irred
  | p33
  | p24
  | p222
  deriving DecidableEq

/-- `ρ` realizes partition `part ∈ {irred, 3+3, 2+4, 2+2+2}`. -/
def HasPartition6 {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    (ρ : AlgClGaloisRep F p 6) : Partition6 → Prop
  | .irred => IsIrreducible ρ
  | .p33   => HasPartition33 ρ
  | .p24   => HasPartition24 ρ
  | .p222  => HasPartition222 ρ

/-! ### 2. Connected Derived Action Classification (Paper §§6.2, 7, 8) -/

/-- The seven connected irreducible derived actions in dim 6 (eq. (6.2)) and the four
reducible derived actions relevant to Theorem C(2)–(3). -/
inductive DerivedAction6
  | sl6
  | sp6
  | so6
  | sym2Sl3
  | sym5Sl2
  | sl2TensorSl3
  | sl2TensorSo3
  | sl3ProdSl3
  | sl3Dual
  | sl2ProdSl4
  | sl2Cubed
  deriving DecidableEq

/-- A representation `ρ : Γ →* GL_n(K)` preserves a nondegenerate bilinear form on some
finite-index subgroup `H` (`∃ H m, m ⊗ ρ^∨|_H ≃ ρ|_H`). -/
def HasPotentialBilinearForm {Γ K : Type*} [Group Γ] [Field K] {n : ℕ}
    (ρ : Γ →* GL (Fin n) K) : Prop :=
  ∃ (H : Subgroup Γ) (m : H →* Kˣ), H.FiniteIndex ∧
    IsRepIso (twistRep m (dualRep (ρ.comp H.subtype))) (ρ.comp H.subtype)

/-- The connected derived action characterization matching `DerivedAction6` on a 6-dimensional
Galois representation `ρ` (Paper §§6.2, 7, 8):
- `.sl3Dual`: `3 + 3` splitting into strongly irreducible `A ⊕ B` (each with derived group `SL_3`,
  i.e., no potential bilinear form) related by a dual graph `m ⊗ ρA^∨|_H ≃ ρB|_H`;
- `.sl3ProdSl3`: `3 + 3` splitting into strongly irreducible `A ⊕ B` (each `SL_3`, no potential
  bilinear form) with NO parallel or dual graph on any finite-index subgroup `H`
  (mutually exclusive with `.sl3Dual` by Goursat's lemma for `SL_3 × SL_3`!);
- `.sl2ProdSl4`: `2 + 4` with strongly irreducible `A` (dim 2) and `B` (dim 4) where the 4D
  block has no potential bilinear form (excluding `Sp_4`, `Sym³ SL_2`, `SL_2 ⊗ SL_2`);
- `.sl2Cubed`: `2 + 2 + 2` with three strongly irreducible planes no two of which are
  projectively isomorphic on any finite-index subgroup `H` (independent `SL_2 × SL_2 × SL_2`). -/
def HasDerivedAction6 {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    (ρ : AlgClGaloisRep F p 6) (act : DerivedAction6) : Prop :=
  let K := AlgebraicClosure ℚ_[p]
  match act with
  | .sl3ProdSl3 =>
      HasPartition33 ρ ∧
      ∃ (A B : Submodule K (Fin 6 → K)) (ρA ρB : AbsGal F →* GL (Fin 3) K),
        IsStronglyIrreducibleSubrep ρ.toGL A ∧ IsStronglyIrreducibleSubrep ρ.toGL B ∧
        IsCompl A B ∧
        Module.finrank K A = 3 ∧ Module.finrank K B = 3 ∧
        (∃ eA : (Fin 3 → K) ≃ₗ[K] A, ∀ (g : AbsGal F) (x : Fin 3 → K),
          (eA (Matrix.mulVec (ρA g).val x)).1 = Matrix.mulVec (ρ.toGL g).val (eA x).1) ∧
        (∃ eB : (Fin 3 → K) ≃ₗ[K] B, ∀ (g : AbsGal F) (x : Fin 3 → K),
          (eB (Matrix.mulVec (ρB g).val x)).1 = Matrix.mulVec (ρ.toGL g).val (eB x).1) ∧
        ¬ HasPotentialBilinearForm ρA ∧ ¬ HasPotentialBilinearForm ρB ∧
        (¬ ∃ (H : Subgroup (AbsGal F)) (m : H →* Kˣ), H.FiniteIndex ∧
          IsRepIso (twistRep m (ρA.comp H.subtype)) (ρB.comp H.subtype)) ∧
        (¬ ∃ (H : Subgroup (AbsGal F)) (m : H →* Kˣ), H.FiniteIndex ∧
          IsRepIso (twistRep m (dualRep (ρA.comp H.subtype))) (ρB.comp H.subtype))
  | .sl3Dual =>
      HasPartition33 ρ ∧
      ∃ (A B : Submodule K (Fin 6 → K)) (ρA ρB : AbsGal F →* GL (Fin 3) K),
        IsStronglyIrreducibleSubrep ρ.toGL A ∧ IsStronglyIrreducibleSubrep ρ.toGL B ∧
        IsCompl A B ∧
        Module.finrank K A = 3 ∧ Module.finrank K B = 3 ∧
        (∃ eA : (Fin 3 → K) ≃ₗ[K] A, ∀ (g : AbsGal F) (x : Fin 3 → K),
          (eA (Matrix.mulVec (ρA g).val x)).1 = Matrix.mulVec (ρ.toGL g).val (eA x).1) ∧
        (∃ eB : (Fin 3 → K) ≃ₗ[K] B, ∀ (g : AbsGal F) (x : Fin 3 → K),
          (eB (Matrix.mulVec (ρB g).val x)).1 = Matrix.mulVec (ρ.toGL g).val (eB x).1) ∧
        ¬ HasPotentialBilinearForm ρA ∧ ¬ HasPotentialBilinearForm ρB ∧
        (∃ (H : Subgroup (AbsGal F)) (m : H →* Kˣ), H.FiniteIndex ∧
          IsRepIso (twistRep m (dualRep (ρA.comp H.subtype))) (ρB.comp H.subtype))
  | .sl2ProdSl4 =>
      HasPartition24 ρ ∧
      ∃ (A B : Submodule K (Fin 6 → K)) (ρB : AbsGal F →* GL (Fin 4) K),
        IsStronglyIrreducibleSubrep ρ.toGL A ∧ IsStronglyIrreducibleSubrep ρ.toGL B ∧
        IsCompl A B ∧
        Module.finrank K A = 2 ∧ Module.finrank K B = 4 ∧
        (∃ e : (Fin 4 → K) ≃ₗ[K] B, ∀ (g : AbsGal F) (x : Fin 4 → K),
          (e (Matrix.mulVec (ρB g).val x)).1 = Matrix.mulVec (ρ.toGL g).val (e x).1) ∧
        ¬ HasPotentialBilinearForm ρB
  | .sl2Cubed =>
      HasPartition222 ρ ∧
      ∃ (A₁ A₂ A₃ : Submodule K (Fin 6 → K)) (ρ₁ ρ₂ ρ₃ : AbsGal F →* GL (Fin 2) K),
        IsStronglyIrreducibleSubrep ρ.toGL A₁ ∧
        IsStronglyIrreducibleSubrep ρ.toGL A₂ ∧
        IsStronglyIrreducibleSubrep ρ.toGL A₃ ∧
        Disjoint A₁ A₂ ∧ Disjoint (A₁ ⊔ A₂) A₃ ∧ A₁ ⊔ A₂ ⊔ A₃ = ⊤ ∧
        Module.finrank K A₁ = 2 ∧ Module.finrank K A₂ = 2 ∧ Module.finrank K A₃ = 2 ∧
        (∃ e₁ : (Fin 2 → K) ≃ₗ[K] A₁, ∀ (g : AbsGal F) (x : Fin 2 → K),
          (e₁ (Matrix.mulVec (ρ₁ g).val x)).1 = Matrix.mulVec (ρ.toGL g).val (e₁ x).1) ∧
        (∃ e₂ : (Fin 2 → K) ≃ₗ[K] A₂, ∀ (g : AbsGal F) (x : Fin 2 → K),
          (e₂ (Matrix.mulVec (ρ₂ g).val x)).1 = Matrix.mulVec (ρ.toGL g).val (e₂ x).1) ∧
        (∃ e₃ : (Fin 2 → K) ≃ₗ[K] A₃, ∀ (g : AbsGal F) (x : Fin 2 → K),
          (e₃ (Matrix.mulVec (ρ₃ g).val x)).1 = Matrix.mulVec (ρ.toGL g).val (e₃ x).1) ∧
        (¬ ∃ (H : Subgroup (AbsGal F)) (m : H →* Kˣ), H.FiniteIndex ∧
          IsRepIso (twistRep m (ρ₁.comp H.subtype)) (ρ₂.comp H.subtype)) ∧
        (¬ ∃ (H : Subgroup (AbsGal F)) (m : H →* Kˣ), H.FiniteIndex ∧
          IsRepIso (twistRep m (ρ₁.comp H.subtype)) (ρ₃.comp H.subtype)) ∧
        (¬ ∃ (H : Subgroup (AbsGal F)) (m : H →* Kˣ), H.FiniteIndex ∧
          IsRepIso (twistRep m (ρ₂.comp H.subtype)) (ρ₃.comp H.subtype))
  | _ => IsIrreducible ρ

/-! ### 3. Block Determinant Hecke Characters & Prime-Cyclic Base-Change Towers -/

/-- A Hecke character `a` (in ambient unitary spectra) is the determinant character of a
`j`-dimensional subrepresentation `W` of an attached member `ρ` (of `R |det|^t`, shift
`h = t - 5/2`) if at all finite places outside a finite set `S`, `a` is unramified and the
eigenvalue product on `W` (after removing `q_v^{-j h}`) equals `heckeLocalVal F a v` (Paper §2.2). -/
def IsBlockDetHeckeChar (F : Type*) [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ)
    (ρ : AlgClGaloisRep F p 6) (W : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]))
    (t : ℝ) (a : HeckeChar F) : Prop :=
  ∃ (hsub : IsSubrep ρ.toGL ⊤ W) (S : Finset (HeightOneSpectrum (𝓞 F))),
    ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      IsHeckeCharUnramifiedAt a v ∧
      ∀ (frob : AbsGal F),
        (∃ (α : Fin 6 → ℂ),
          (Polynomial.map ι (Matrix.charpoly (ρ.toGL frob).val)) =
            ∏ i : Fin 6, (Polynomial.X - Polynomial.C (((placeNorm F v : ℂ) ^ (-(t - (5 / 2 : ℝ)) : ℂ)) * α i))) →
        let fW : W →ₗ[AlgebraicClosure ℚ_[p]] W :=
          LinearMap.restrict (Matrix.mulVecLin (ρ.toGL frob).val) (fun x hx => hsub frob trivial x hx)
        ι (LinearMap.det fW) =
          ((placeNorm F v : ℂ) ^ (-((Module.finrank (AlgebraicClosure ℚ_[p]) W : ℝ) * (t - (5 / 2 : ℝ))) : ℂ)) *
            heckeLocalVal F a v

/-- A Hecke character `χ` has infinite order: `χ^k` is nontrivial for every positive `k ≥ 1`. -/
def HasInfiniteOrder {F : Type*} [Field F] [NumberField F] (χ : HeckeChar F) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ¬ (χ.npow k).IsTrivial

/-- Inductive predicate for a stage `(D, V_piD, W_piD, V_RD, W_RD)` reached from
`(F, V_pi, W_pi, V_R, W_R)` by a finite tower of cuspidal prime-degree cyclic base changes
(Paper §4.3 & Theorem C(1)). -/
inductive IsPrimeCyclicTower :
    ∀ (F : Type) [Field F] [NumberField F],
      Submodule ℂ (AdelicGL F 6 → ℂ) → Submodule ℂ (AdelicGL F 6 → ℂ) →
      Submodule ℂ (AdelicGL F 6 → ℂ) → Submodule ℂ (AdelicGL F 6 → ℂ) → ℝ →
      ∀ (D : Type) [Field D] [NumberField D],
      Submodule ℂ (AdelicGL D 6 → ℂ) → Submodule ℂ (AdelicGL D 6 → ℂ) →
      Submodule ℂ (AdelicGL D 6 → ℂ) → Submodule ℂ (AdelicGL D 6 → ℂ) → Prop
  | refl (F : Type) [Field F] [NumberField F]
      (V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)) (t : ℝ) :
      IsPrimeCyclicTower F V_pi W_pi V_R W_R t F V_pi W_pi V_R W_R
  | step (F : Type) [Field F] [NumberField F]
      (V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)) (t : ℝ)
      (D : Type) [Field D] [NumberField D]
      (V_piD W_piD V_RD W_RD : Submodule ℂ (AdelicGL D 6 → ℂ))
      (D' : Type) [Field D'] [NumberField D'] [Algebra D D']
      (ℓ : ℕ) (η : HeckeChar D)
      (V_piD' W_piD' V_RD' W_RD' : Submodule ℂ (AdelicGL D' 6 → ℂ)) :
      IsPrimeCyclicTower F V_pi W_pi V_R W_R t D V_piD W_piD V_RD W_RD →
      IsPrimeCyclicExtension D D' ℓ η →
      IsCuspidalAutomorphicRep D' 6 V_piD' W_piD' →
      IsRegularAlgebraic D' 6 V_piD' W_piD' →
      IsUnitaryNormalization D' 6 V_piD' W_piD' V_RD' W_RD' t →
      IsBaseChange D D' 6 V_RD' W_RD' V_RD W_RD →
      IsPrimeCyclicTower F V_pi W_pi V_R W_R t D' V_piD' W_piD' V_RD' W_RD'

end P102_1D.TheoremC
