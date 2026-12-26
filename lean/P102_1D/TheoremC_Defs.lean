-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import P102_1D.ExternalInputs
public import P102_1D.Perm4AndWeights

@[expose] public section

/-!
# Definitions for Theorem C(1)–(4) and Proposition 6.1 of the paper (§§4, 6, 7, 8)

Clean definitions built directly on the five real objects of `P102_1D` (`AutomorphicGL`,
`PartialLFunctions`, `GaloisReps`, `MonodromyAndLie`, `GSpin6AndTransfers`):
- `IsIrreducibleSubrep` & `IsStronglyIrreducibleSubrep`: irreducibility and strong irreducibility
  of a Galois subrepresentation `W ≤ K^n`;
- `HasPartition33`, `HasPartition24`, `HasPartition222`, `Partition6`, and `HasPartition6`: the
  four possible partitions `{irred, 3+3, 2+4, 2+2+2}` of a 6-dimensional member without lines;
- `DerivedAction6`, `derivedAction6Subgroup`, and `HasDerivedAction6`: exact classification of
  the connected derived monodromy `connectedDerivedMonodromy ρ.toGL` across all seven irreducible
  6-dimensional derived actions (eq. (6.2)) and all four reducible block derived actions
  (`SL_3 × SL_3`, dual `SL_3`, `SL_2 × SL_4`, `SL_2 × SL_2 × SL_2`), each realized as a concrete
  subgroup of `GL (Fin 6) K`;
- `IsBlockDetHeckeChar` & `IsAlgebraicInGaloisNorm`: block determinant Hecke characters matching
  geometric Frobenius determinants on `W` outside a finite set `S` containing places above `p`;
- `HasDirichletDensityOne`: complement-Dirichlet-series definition of a density-1 set of places;
- `IsPrimeCyclicTower`: inductive tower of prime-degree cyclic base changes `F ⇝ D`.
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

/-! ### 2. Concrete Connected Derived Subgroups in `GL_6(K)` (All 11 Cases) -/

/-- Block-diagonal `3 + 3` matrix. -/
def blockDiag33Mat {K : Type*} [Field K] (A B : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin 6) (Fin 6) K :=
  fun i j =>
    if hi : i.val < 3 then
      if hj : j.val < 3 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if hj : j.val < 3 then 0 else B ⟨i.val - 3, by omega⟩ ⟨j.val - 3, by omega⟩

theorem blockDiag33Mat_mul {K : Type*} [Field K] (A₁ B₁ A₂ B₂ : Matrix (Fin 3) (Fin 3) K) :
    blockDiag33Mat A₁ B₁ * blockDiag33Mat A₂ B₂ = blockDiag33Mat (A₁ * A₂) (B₁ * B₂) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [blockDiag33Mat, Matrix.mul_apply, Fin.sum_univ_six, Fin.sum_univ_three]

theorem blockDiag33Mat_one {K : Type*} [Field K] :
    blockDiag33Mat (1 : Matrix (Fin 3) (Fin 3) K) 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag33Mat]

/-- Block-diagonal matrix embedding `GL_3(K) × GL_3(K) →* GL_6(K)`. -/
def blockDiag33 {K : Type*} [Field K] : GL (Fin 3) K × GL (Fin 3) K →* GL (Fin 6) K where
  toFun p :=
    ⟨blockDiag33Mat p.1.val p.2.val, blockDiag33Mat p.1⁻¹.val p.2⁻¹.val,
      by rw [blockDiag33Mat_mul, Units.mul_inv, Units.mul_inv, blockDiag33Mat_one],
      by rw [blockDiag33Mat_mul, Units.inv_mul, Units.inv_mul, blockDiag33Mat_one]⟩
  map_one' := Units.ext blockDiag33Mat_one
  map_mul' p q := Units.ext (blockDiag33Mat_mul p.1.val p.2.val q.1.val q.2.val).symm

/-- Block-diagonal `2 + 4` matrix. -/
def blockDiag24Mat {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K) (B : Matrix (Fin 4) (Fin 4) K) :
    Matrix (Fin 6) (Fin 6) K :=
  fun i j =>
    if hi : i.val < 2 then
      if hj : j.val < 2 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if hj : j.val < 2 then 0 else B ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩

theorem blockDiag24Mat_mul {K : Type*} [Field K]
    (A₁ A₂ : Matrix (Fin 2) (Fin 2) K) (B₁ B₂ : Matrix (Fin 4) (Fin 4) K) :
    blockDiag24Mat A₁ B₁ * blockDiag24Mat A₂ B₂ = blockDiag24Mat (A₁ * A₂) (B₁ * B₂) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [blockDiag24Mat, Matrix.mul_apply, Fin.sum_univ_six, Fin.sum_univ_two, Fin.sum_univ_four]

theorem blockDiag24Mat_one {K : Type*} [Field K] :
    blockDiag24Mat (1 : Matrix (Fin 2) (Fin 2) K) 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag24Mat]

/-- Block-diagonal matrix embedding `GL_2(K) × GL_4(K) →* GL_6(K)`. -/
def blockDiag24 {K : Type*} [Field K] : GL (Fin 2) K × GL (Fin 4) K →* GL (Fin 6) K where
  toFun p :=
    ⟨blockDiag24Mat p.1.val p.2.val, blockDiag24Mat p.1⁻¹.val p.2⁻¹.val,
      by rw [blockDiag24Mat_mul, Units.mul_inv, Units.mul_inv, blockDiag24Mat_one],
      by rw [blockDiag24Mat_mul, Units.inv_mul, Units.inv_mul, blockDiag24Mat_one]⟩
  map_one' := Units.ext blockDiag24Mat_one
  map_mul' p q := Units.ext (blockDiag24Mat_mul p.1.val q.1.val p.2.val q.2.val).symm

/-- Block-diagonal `2 + 2 + 2` matrix. -/
def blockDiag222Mat {K : Type*} [Field K] (A B C : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 6) (Fin 6) K :=
  fun i j =>
    if hi : i.val < 2 then
      if hj : j.val < 2 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if hi2 : i.val < 4 then
      if hj : 2 ≤ j.val ∧ j.val < 4 then B ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩ else 0
    else
      if hj : 4 ≤ j.val then C ⟨i.val - 4, by omega⟩ ⟨j.val - 4, by omega⟩ else 0

theorem blockDiag222Mat_mul {K : Type*} [Field K]
    (A₁ B₁ C₁ A₂ B₂ C₂ : Matrix (Fin 2) (Fin 2) K) :
    blockDiag222Mat A₁ B₁ C₁ * blockDiag222Mat A₂ B₂ C₂ =
      blockDiag222Mat (A₁ * A₂) (B₁ * B₂) (C₁ * C₂) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [blockDiag222Mat, Matrix.mul_apply, Fin.sum_univ_six, Fin.sum_univ_two]

theorem blockDiag222Mat_one {K : Type*} [Field K] :
    blockDiag222Mat (1 : Matrix (Fin 2) (Fin 2) K) 1 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag222Mat]

/-- Block-diagonal matrix embedding `GL_2(K) × GL_2(K) × GL_2(K) →* GL_6(K)`. -/
def blockDiag222 {K : Type*} [Field K] :
    GL (Fin 2) K × GL (Fin 2) K × GL (Fin 2) K →* GL (Fin 6) K where
  toFun p :=
    ⟨blockDiag222Mat p.1.val p.2.1.val p.2.2.val,
     blockDiag222Mat p.1⁻¹.val p.2.1⁻¹.val p.2.2⁻¹.val,
      by rw [blockDiag222Mat_mul, Units.mul_inv, Units.mul_inv, Units.mul_inv, blockDiag222Mat_one],
      by rw [blockDiag222Mat_mul, Units.inv_mul, Units.inv_mul, Units.inv_mul, blockDiag222Mat_one]⟩
  map_one' := Units.ext blockDiag222Mat_one
  map_mul' p q := Units.ext (blockDiag222Mat_mul p.1.val p.2.1.val p.2.2.val q.1.val q.2.1.val q.2.2.val).symm

/-- Contragredient embedding `SL_3(K) →* GL_6(K)` via `A ↦ diag(A, A^{-T})`. -/
def blockDiagSL3DualHom {K : Type*} [Field K] : GL (Fin 3) K →* GL (Fin 6) K :=
  blockDiag33.comp (MonoidHom.prod (MonoidHom.id _) (dualRep (MonoidHom.id _)))

/-- Standard `SL_3(K) × SL_3(K)` block-diagonal subgroup of `GL_6(K)`. -/
def blockDiagSL3ProdSL3Subgroup (K : Type*) [Field K] : Subgroup (GL (Fin 6) K) :=
  ((SLSubgroup K 3).prod (SLSubgroup K 3)).map blockDiag33

/-- Dual `SL_3(K)` (`A ↦ diag(A, A^{-T})`) block-diagonal subgroup of `GL_6(K)`. -/
def blockDiagSL3DualSubgroup (K : Type*) [Field K] : Subgroup (GL (Fin 6) K) :=
  (SLSubgroup K 3).map blockDiagSL3DualHom

/-- Standard `SL_2(K) × SL_4(K)` block-diagonal subgroup of `GL_6(K)`. -/
def blockDiagSL2ProdSL4Subgroup (K : Type*) [Field K] : Subgroup (GL (Fin 6) K) :=
  ((SLSubgroup K 2).prod (SLSubgroup K 4)).map blockDiag24

/-- Standard `SL_2(K) × SL_2(K) × SL_2(K)` block-diagonal subgroup of `GL_6(K)`. -/
def blockDiagSL2CubedSubgroup (K : Type*) [Field K] : Subgroup (GL (Fin 6) K) :=
  ((SLSubgroup K 2).prod ((SLSubgroup K 2).prod (SLSubgroup K 2))).map blockDiag222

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

/-- Concrete model subgroup of `GL (Fin 6) K` for EVERY one of the 11 connected derived actions. -/
def derivedAction6Subgroup (K : Type*) [Field K] : DerivedAction6 → Subgroup (GL (Fin 6) K)
  | .sl6          => SLSubgroup K 6
  | .sp6          => Sp6Subgroup K
  | .so6          => (SLSubgroup K 4).map wedge2GL4
  | .sym2Sl3      => (SLSubgroup K 3).map sym2GL3
  | .sym5Sl2      => (SLSubgroup K 2).map sym5GL2
  | .sl2TensorSl3 => tensorSL2SL3Subgroup K
  | .sl2TensorSo3 => tensorSL2SO3Subgroup K
  | .sl3ProdSl3   => blockDiagSL3ProdSL3Subgroup K
  | .sl3Dual      => blockDiagSL3DualSubgroup K
  | .sl2ProdSl4   => blockDiagSL2ProdSL4Subgroup K
  | .sl2Cubed     => blockDiagSL2CubedSubgroup K

/-- A 6-dimensional Galois representation `ρ` has connected derived action `act : DerivedAction6`
iff `connectedDerivedMonodromy ρ.toGL` is conjugate in `GL_6(\bar{ℚ}_p)` to
`derivedAction6Subgroup (\bar{ℚ}_p) act`. -/
def HasDerivedAction6 {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    (ρ : AlgClGaloisRep F p 6) (act : DerivedAction6) : Prop :=
  IsConjugateSubgroup (connectedDerivedMonodromy ρ.toGL)
    (derivedAction6Subgroup (AlgebraicClosure ℚ_[p]) act)

/-- A representation `ρ : Γ →* GL_n(K)` preserves a nondegenerate bilinear form on some
finite-index subgroup `H` (`∃ H m, m ⊗ ρ^∨|_H ≃ ρ|_H`). -/
def HasPotentialBilinearForm {Γ K : Type*} [Group Γ] [Field K] {n : ℕ}
    (ρ : Γ →* GL (Fin n) K) : Prop :=
  ∃ (H : Subgroup Γ) (m : H →* Kˣ), H.FiniteIndex ∧
    IsRepIso (twistRep m (dualRep (ρ.comp H.subtype))) (ρ.comp H.subtype)

/-! ### 3. Block Determinant Hecke Characters, Dirichlet Density, & Prime-Cyclic Towers -/

/-- A Hecke character `a` (in ambient unitary spectra) is algebraic in Galois normalization for a
block of dimension `j` (`a |·|^{j (t - 5/2)}` is an algebraic Hecke character, Paper §2.2). -/
def IsAlgebraicInGaloisNorm (F : Type*) [Field F] [NumberField F] (j : ℕ) (t : ℝ)
    (a : HeckeChar F) : Prop :=
  ∃ a_alg norm_pow : HeckeChar F,
    IsAlgebraicHeckeChar a_alg ∧
    IsNormPowerChar norm_pow ((j : ℝ) * (t - (5 / 2 : ℝ))) ∧
    ∀ x : IdeleGroup F, a_alg x = (a.mul norm_pow) x

/-- A Hecke character `a` (in ambient unitary spectra) is the determinant character of a
`j`-dimensional subrepresentation `W` of an attached member `ρ` (of `R |det|^t`, shift
`h = t - 5/2`) if outside a finite set `S` (containing all places above `p`), `a` and `ρ` are
unramified and at every geometric Frobenius `frob` above `v ∉ S`, `ι (det(ρ(frob)|_W))` equals
`q_v^{-j h} · a_v` (Paper §2.2). -/
def IsBlockDetHeckeChar (F : Type*) [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ)
    (ρ : AlgClGaloisRep F p 6) (W : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]))
    (t : ℝ) (a : HeckeChar F) : Prop :=
  ∃ (hsub : IsSubrep ρ.toGL ⊤ W) (S : Finset (HeightOneSpectrum (𝓞 F))),
    (∀ v : HeightOneSpectrum (𝓞 F), ((p : 𝓞 F) ∈ v.asIdeal) → v ∈ S) ∧
    ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      IsHeckeCharUnramifiedAt a v ∧ IsUnramifiedAt ρ v ∧
      ∀ (w : Ideal (AlgClosureIntegers F)), LiesOverPlace F v w →
        ∀ (frob : AbsGal F), IsGeomFrobenius F v w frob →
          let fW : W →ₗ[AlgebraicClosure ℚ_[p]] W :=
            LinearMap.restrict (Matrix.mulVecLin (ρ.toGL frob).val) (fun x hx => hsub frob trivial x hx)
          ι (LinearMap.det fW) =
            ((placeNorm F v : ℂ) ^ (-((Module.finrank (AlgebraicClosure ℚ_[p]) W : ℝ) * (t - (5 / 2 : ℝ))) : ℂ)) *
              heckeLocalVal F a v

/-- A Hecke character `χ` has infinite order: `χ^k` is nontrivial for every positive `k ≥ 1`. -/
def HasInfiniteOrder {F : Type*} [Field F] [NumberField F] (χ : HeckeChar F) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ¬ (χ.npow k).IsTrivial

/-- A set of finite places `T` of a number field `D` has Dirichlet density `1` if the Dirichlet
series of its complement is `o(log (1 / (s - 1)))` as `s → 1⁺`. -/
def HasDirichletDensityOne (D : Type) [Field D] [NumberField D]
    (T : Set (HeightOneSpectrum (𝓞 D))) : Prop :=
  Filter.Tendsto
    (fun s : ℝ =>
      (∑' w : {w : HeightOneSpectrum (𝓞 D) // w ∉ T}, (placeNorm D w.1 : ℝ) ^ (-s)) /
        Real.log (1 / (s - 1)))
    (nhdsWithin 1 (Set.Ioi 1)) (nhds 0)

/-- The characteristic polynomial (pushed to `ℂ` via `ι`) of geometric Frobenius `frob` restricted
to a `G_F`-subrepresentation `W ≤ \bar{ℚ}_p^6`. -/
def blockCharPoly {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ)
    (ρ : AlgClGaloisRep F p 6)
    (W : Submodule (AlgebraicClosure ℚ_[p]) (Fin 6 → AlgebraicClosure ℚ_[p]))
    (hsub : IsSubrep ρ.toGL ⊤ W) (frob : AbsGal F) : Polynomial ℂ :=
  let fW : W →ₗ[AlgebraicClosure ℚ_[p]] W :=
    LinearMap.restrict (Matrix.mulVecLin (ρ.toGL frob).val) (fun x hx => hsub frob trivial x hx)
  (LinearMap.charpoly fW).map ι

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
