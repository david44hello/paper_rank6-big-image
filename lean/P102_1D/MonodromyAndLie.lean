-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib

@[expose] public section

/-!
# Object 4: Algebraic Monodromy Groups (Zariski Closure in GL_n), Dim ≤ 6 Reductive Actions,
and ℓ-adic Lie Algebras with the ℓ-adic Matrix Exponential

Textbook-faithful definitions of:
- Zariski topology on `GL_n(K)` via the coordinate ring `K[X_{i,j}, det⁻¹]` (`MvPolynomial`),
  Zariski closure (`zariskiClosureGL`), proved algebraic subgroup closure (`zariskiClosureSubgroup`),
  Zariski irreducibility, Zariski identity component `G^∘` (`zariskiIdentityComponent`),
  and connected derived subgroup `[G^∘, G^∘]` (`connectedDerivedGroup`);
- All seven connected irreducible dim-6 derived group actions from the paper (6.2):
  `SL_6`, `Sp_6`, `SO_6` (and `∧² SL_4`), `Sym² SL_3`, `Sym⁵ SL_2`, `SL_2 ⊗ SL_3`, `SL_2 ⊗ SO_3`;
- The `ℓ`-adic matrix exponential `exp_ℓ(X) = ∑_{k=0}^∞ X^k / k!` over `ℚ_ℓ`, the `ℓ`-adic Lie
  algebra `Lie_ℓ(H)` of a closed subgroup `H ≤ GL_n(ℚ_ℓ)` (Bourbaki / Serre), and openness of
  a subgroup in the `ℚ_ℓ`-points of a derived group (the paper §10.2);
- Concrete compiled examples & proofs for every definition.
-/

noncomputable section

open Matrix Finset

namespace P102_1D.Monodromy

/-! ### 1. Zariski Topology and Algebraic Subgroups of GL_n(K) -/

/-- Coordinate algebra evaluation `K[X_{i,j}, Y] → K` at `g ∈ GL_n(K)`, sending
`X_{i,j} ↦ g_{i,j}` and `Y ↦ (det g)⁻¹`. -/
def glCoordEval {K : Type*} [Field K] {n : ℕ} (g : GL (Fin n) K) :
    MvPolynomial (Option (Fin n × Fin n)) K →ₐ[K] K :=
  MvPolynomial.aeval fun
    | some (i, j) => (g : Matrix (Fin n) (Fin n) K) i j
    | none => (Matrix.GeneralLinearGroup.det g : K)⁻¹

/-- A subset `Z ⊆ GL_n(K)` is Zariski-closed if it is the common zero locus of a set of
regular functions in `K[GL_n] = K[X_{i,j}, det⁻¹]`. -/
def IsZariskiClosedGL {K : Type*} [Field K] {n : ℕ} (Z : Set (GL (Fin n) K)) : Prop :=
  ∃ S : Set (MvPolynomial (Option (Fin n × Fin n)) K),
    Z = {g | ∀ f ∈ S, glCoordEval g f = 0}

/-- Zariski closure of a subset `X ⊆ GL_n(K)`: the common zero locus of all regular functions
vanishing on `X`. -/
def zariskiClosureGL {K : Type*} [Field K] {n : ℕ} (X : Set (GL (Fin n) K)) :
    Set (GL (Fin n) K) :=
  {g | ∀ f : MvPolynomial (Option (Fin n × Fin n)) K,
    (∀ x ∈ X, glCoordEval x f = 0) → glCoordEval g f = 0}

theorem subset_zariskiClosureGL {K : Type*} [Field K] {n : ℕ} (X : Set (GL (Fin n) K)) :
    X ⊆ zariskiClosureGL X :=
  fun _ hx _ hf => hf _ hx

theorem isZariskiClosedGL_zariskiClosureGL {K : Type*} [Field K] {n : ℕ}
    (X : Set (GL (Fin n) K)) : IsZariskiClosedGL (zariskiClosureGL X) :=
  ⟨{f | ∀ x ∈ X, glCoordEval x f = 0}, rfl⟩

/-- Left-translation comorphism `L_a^* : K[GL_n] → K[GL_n]` satisfying
`glCoordEval g (L_a^* f) = glCoordEval (a * g) f`. -/
def glLeftMulPoly {K : Type*} [Field K] {n : ℕ} (a : GL (Fin n) K) :
    MvPolynomial (Option (Fin n × Fin n)) K →ₐ[K] MvPolynomial (Option (Fin n × Fin n)) K :=
  MvPolynomial.aeval fun
    | some (i, j) =>
        ∑ k : Fin n, MvPolynomial.C ((a : Matrix (Fin n) (Fin n) K) i k) *
          MvPolynomial.X (some (k, j))
    | none =>
        MvPolynomial.C ((Matrix.GeneralLinearGroup.det a : K)⁻¹) * MvPolynomial.X none

theorem glCoordEval_leftMul {K : Type*} [Field K] {n : ℕ} (a g : GL (Fin n) K)
    (f : MvPolynomial (Option (Fin n × Fin n)) K) :
    glCoordEval g (glLeftMulPoly a f) = glCoordEval (a * g) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [glCoordEval, glLeftMulPoly]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    cases v with
    | none =>
      simp only [glLeftMulPoly, glCoordEval, MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_C]
      simp [mul_comm]
    | some ij =>
      rcases ij with ⟨i, j⟩
      simp only [glLeftMulPoly, glCoordEval, MvPolynomial.aeval_X, map_sum, map_mul,
        MvPolynomial.aeval_C]
      simp [Matrix.mul_apply]

/-- Right-translation comorphism `R_b^* : K[GL_n] → K[GL_n]` satisfying
`glCoordEval g (R_b^* f) = glCoordEval (g * b) f`. -/
def glRightMulPoly {K : Type*} [Field K] {n : ℕ} (b : GL (Fin n) K) :
    MvPolynomial (Option (Fin n × Fin n)) K →ₐ[K] MvPolynomial (Option (Fin n × Fin n)) K :=
  MvPolynomial.aeval fun
    | some (i, j) =>
        ∑ k : Fin n, MvPolynomial.X (some (i, k)) *
          MvPolynomial.C ((b : Matrix (Fin n) (Fin n) K) k j)
    | none =>
        MvPolynomial.X none * MvPolynomial.C ((Matrix.GeneralLinearGroup.det b : K)⁻¹)

theorem glCoordEval_rightMul {K : Type*} [Field K] {n : ℕ} (g b : GL (Fin n) K)
    (f : MvPolynomial (Option (Fin n × Fin n)) K) :
    glCoordEval g (glRightMulPoly b f) = glCoordEval (g * b) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [glCoordEval, glRightMulPoly]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    cases v with
    | none =>
      simp only [glRightMulPoly, glCoordEval, MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_C]
      simp [mul_comm]
    | some ij =>
      rcases ij with ⟨i, j⟩
      simp only [glRightMulPoly, glCoordEval, MvPolynomial.aeval_X, map_sum, map_mul,
        MvPolynomial.aeval_C]
      simp [Matrix.mul_apply]

/-- Generic `n × n` matrix of coordinate indeterminates `X_{i,j}`. -/
def genericMatrix (K : Type*) [Field K] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Option (Fin n × Fin n)) K) :=
  Matrix.of fun i j => MvPolynomial.X (some (i, j))

/-- Inversion comorphism `inv^* : K[GL_n] → K[GL_n]` via Cramer's rule `g⁻¹ = (det g)⁻¹ · adj(g)`,
satisfying `glCoordEval g (inv^* f) = glCoordEval g⁻¹ f`. -/
def glInvPoly {K : Type*} [Field K] {n : ℕ} :
    MvPolynomial (Option (Fin n × Fin n)) K →ₐ[K] MvPolynomial (Option (Fin n × Fin n)) K :=
  MvPolynomial.aeval fun
    | some (i, j) => MvPolynomial.X none * (genericMatrix K n).adjugate i j
    | none => (genericMatrix K n).det

theorem glCoordEval_inv {K : Type*} [Field K] {n : ℕ} (g : GL (Fin n) K)
    (f : MvPolynomial (Option (Fin n × Fin n)) K) :
    glCoordEval g (glInvPoly f) = glCoordEval g⁻¹ f := by
  have hmap : (genericMatrix K n).map (glCoordEval g).toRingHom = (g : Matrix (Fin n) (Fin n) K) := by
    ext i j
    simp [genericMatrix, glCoordEval]
  have hdet_eval : glCoordEval g (genericMatrix K n).det =
      (g : Matrix (Fin n) (Fin n) K).det := by
    change (glCoordEval g).toRingHom (genericMatrix K n).det = _
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap]
  have hadj_eval : ∀ i j : Fin n, glCoordEval g ((genericMatrix K n).adjugate i j) =
      (g : Matrix (Fin n) (Fin n) K).adjugate i j := by
    intro i j
    change (glCoordEval g).toRingHom ((genericMatrix K n).adjugate i j) = _
    rw [Matrix.adjugate_apply, Matrix.adjugate_apply, RingHom.map_det, RingHom.mapMatrix_apply]
    congr 1
    ext r c
    by_cases hr : r = j
    · subst hr
      simp [Matrix.updateRow_apply, Pi.single_apply, genericMatrix, glCoordEval]
    · simp [Matrix.updateRow_apply, hr, genericMatrix, glCoordEval]
  induction f using MvPolynomial.induction_on with
  | C c => simp [glCoordEval, glInvPoly]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    cases v with
    | none =>
      simp only [glInvPoly, MvPolynomial.aeval_X]
      rw [hdet_eval]
      simp [glCoordEval, Matrix.GeneralLinearGroup.det]
    | some ij =>
      rcases ij with ⟨i, j⟩
      simp only [glInvPoly, MvPolynomial.aeval_X, map_mul]
      rw [hadj_eval]
      have hinv : (g⁻¹ : GL (Fin n) K).val =
          ((g : Matrix (Fin n) (Fin n) K).det)⁻¹ • (g : Matrix (Fin n) (Fin n) K).adjugate := by
        have hdet : IsUnit (g : Matrix (Fin n) (Fin n) K).det :=
          (Matrix.GeneralLinearGroup.det g).isUnit
        have hmul : (g : Matrix (Fin n) (Fin n) K) *
            (((g : Matrix (Fin n) (Fin n) K).det)⁻¹ • (g : Matrix (Fin n) (Fin n) K).adjugate) = 1 := by
          rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet.ne_zero, one_smul]
        have hleft := congr_arg (fun M => (g⁻¹ : GL (Fin n) K).val * M) hmul
        simpa [Matrix.mul_assoc] using hleft.symm
      have hij := congr_fun (congr_fun hinv i) j
      simpa [glCoordEval, Matrix.smul_apply, smul_eq_mul, Matrix.GeneralLinearGroup.det] using hij.symm

/-- The Zariski closure of any subgroup `H ≤ GL_n(K)` is an algebraic subgroup of `GL_n(K)`. -/
def zariskiClosureSubgroup {K : Type*} [Field K] {n : ℕ} (H : Subgroup (GL (Fin n) K)) :
    Subgroup (GL (Fin n) K) where
  carrier := zariskiClosureGL (H : Set (GL (Fin n) K))
  one_mem' _ hf := hf 1 H.one_mem
  mul_mem' {a b} ha hb f hf := by
    -- First show `h * b ∈ zariskiClosureGL H` for all `h ∈ H`
    have hHb : ∀ h ∈ H, glCoordEval (h * b) f = 0 := fun h hh => by
      rw [← glCoordEval_leftMul h b f]
      exact hb (glLeftMulPoly h f) (fun x hx => by
        rw [glCoordEval_leftMul]
        exact hf (h * x) (H.mul_mem hh hx))
    -- Now vary the left factor from `H` to `a ∈ zariskiClosureGL H`
    rw [← glCoordEval_rightMul a b f]
    exact ha (glRightMulPoly b f) (fun x hx => by
      rw [glCoordEval_rightMul]
      exact hHb x hx)
  inv_mem' {a} ha f hf := by
    rw [← glCoordEval_inv a f]
    exact ha (glInvPoly f) (fun x hx => by
      rw [glCoordEval_inv]
      exact hf x⁻¹ (H.inv_mem hx))

/-- A subset `Z ⊆ GL_n(K)` is Zariski-irreducible if it is nonempty and cannot be written as a
union of two proper Zariski-closed subsets. -/
def IsZariskiIrreducibleGL {K : Type*} [Field K] {n : ℕ} (Z : Set (GL (Fin n) K)) : Prop :=
  Z.Nonempty ∧ ∀ A B : Set (GL (Fin n) K),
    IsZariskiClosedGL A → IsZariskiClosedGL B → Z ⊆ A ∪ B → Z ⊆ A ∨ Z ⊆ B

/-- Zariski identity component `G^∘` of an algebraic subgroup `G ≤ GL_n(K)`: the intersection of
all Zariski-closed subgroups `H ≤ G` of finite index in `G` (`[G : H] < ∞`). -/
def zariskiIdentityComponent {K : Type*} [Field K] {n : ℕ} (G : Subgroup (GL (Fin n) K)) :
    Subgroup (GL (Fin n) K) :=
  G ⊓ ⨅ (H : Subgroup (GL (Fin n) K)) (_ : H ≤ G) (_ : IsZariskiClosedGL (H : Set (GL (Fin n) K)))
    (_ : (H.subgroupOf G).FiniteIndex), H

theorem zariskiIdentityComponent_le {K : Type*} [Field K] {n : ℕ} (G : Subgroup (GL (Fin n) K)) :
    zariskiIdentityComponent G ≤ G :=
  inf_le_left

/-- Orthogonal group `O_n(K, Q) = {g ∈ GL_n(K) | g^T Q g = Q}` for a symmetric matrix `Q`. -/
def OSubgroup (K : Type*) [Field K] (n : ℕ) (Q : Matrix (Fin n) (Fin n) K) :
    Subgroup (GL (Fin n) K) where
  carrier := {g | (g : Matrix (Fin n) (Fin n) K).transpose * Q * g = Q}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change (a.val * b.val).transpose * Q * (a.val * b.val) = Q
    rw [Matrix.transpose_mul]
    calc b.val.transpose * a.val.transpose * Q * (a.val * b.val)
        = b.val.transpose * (a.val.transpose * Q * a.val) * b.val := by simp [Matrix.mul_assoc]
      _ = b.val.transpose * Q * b.val := by rw [ha]
      _ = Q := hb
  inv_mem' {a} ha := by
    change (a⁻¹ : GL (Fin n) K).val.transpose * Q * (a⁻¹ : GL (Fin n) K).val = Q
    calc (a⁻¹ : GL (Fin n) K).val.transpose * Q * (a⁻¹ : GL (Fin n) K).val
        = (a⁻¹ : GL (Fin n) K).val.transpose * (a.val.transpose * Q * a.val) *
            (a⁻¹ : GL (Fin n) K).val := by rw [ha]
      _ = (a.val * (a⁻¹ : GL (Fin n) K).val).transpose * Q *
            (a.val * (a⁻¹ : GL (Fin n) K).val) := by
            rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
      _ = Q := by simp

/-- Connected derived group `[G^∘, G^∘]` (Zariski closure of the commutator subgroup of `G^∘`)
(the paper §1.1 & §6.2). -/
def connectedDerivedGroup {K : Type*} [Field K] {n : ℕ} (G : Subgroup (GL (Fin n) K)) :
    Subgroup (GL (Fin n) K) :=
  zariskiClosureSubgroup ((commutator (zariskiIdentityComponent G)).map (zariskiIdentityComponent G).subtype)

/-- Algebraic monodromy group `G_ρ = \overline{ρ(G_F)}^{Zar} ≤ GL_n(K)` of a representation `ρ`. -/
def algebraicMonodromyGroup {Γ K : Type*} [Group Γ] [Field K] {n : ℕ}
    (ρ : Γ →* GL (Fin n) K) : Subgroup (GL (Fin n) K) :=
  zariskiClosureSubgroup ρ.range

/-- Connected derived monodromy group `(G_ρ^∘)^{der}` of a representation `ρ`. -/
def connectedDerivedMonodromy {Γ K : Type*} [Group Γ] [Field K] {n : ℕ}
    (ρ : Γ →* GL (Fin n) K) : Subgroup (GL (Fin n) K) :=
  connectedDerivedGroup (algebraicMonodromyGroup ρ)

/-! ### 2. The Seven Connected Irreducible Dim-6 Derived Actions of (6.2) -/

/-- Special linear group `SL_n(K) ≤ GL_n(K)`. -/
def SLSubgroup (K : Type*) [Field K] (n : ℕ) : Subgroup (GL (Fin n) K) where
  carrier := {g | Matrix.GeneralLinearGroup.det g = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_mul, ha, hb, mul_one]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [map_inv, ha, inv_one]

/-- Standard `6 × 6` skew-symmetric symplectic form `J_6 = [[0, I_3], [-I_3, 0]]`. -/
def standardJ6 (K : Type*) [CommRing K] : Matrix (Fin 6) (Fin 6) K :=
  Matrix.of fun i j =>
    if i.val + 3 = j.val then 1
    else if j.val + 3 = i.val then -1
    else 0

/-- Symplectic group `Sp_6(K) = {g ∈ GL_6(K) | g^T J_6 g = J_6}`. -/
def Sp6Subgroup (K : Type*) [Field K] : Subgroup (GL (Fin 6) K) where
  carrier := {g | (g : Matrix (Fin 6) (Fin 6) K).transpose * standardJ6 K * g = standardJ6 K}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change (a.val * b.val).transpose * standardJ6 K * (a.val * b.val) = standardJ6 K
    rw [Matrix.transpose_mul]
    calc b.val.transpose * a.val.transpose * standardJ6 K * (a.val * b.val)
        = b.val.transpose * (a.val.transpose * standardJ6 K * a.val) * b.val := by
            simp [Matrix.mul_assoc]
      _ = b.val.transpose * standardJ6 K * b.val := by rw [ha]
      _ = standardJ6 K := hb
  inv_mem' {a} ha := by
    change (a⁻¹ : GL (Fin 6) K).val.transpose * standardJ6 K * (a⁻¹ : GL (Fin 6) K).val = standardJ6 K
    have h1 : a.val.transpose * standardJ6 K * a.val = standardJ6 K := ha
    calc (a⁻¹ : GL (Fin 6) K).val.transpose * standardJ6 K * (a⁻¹ : GL (Fin 6) K).val
        = (a⁻¹ : GL (Fin 6) K).val.transpose * (a.val.transpose * standardJ6 K * a.val) *
            (a⁻¹ : GL (Fin 6) K).val := by rw [h1]
      _ = (a.val * (a⁻¹ : GL (Fin 6) K).val).transpose * standardJ6 K *
            (a.val * (a⁻¹ : GL (Fin 6) K).val) := by
            rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
      _ = standardJ6 K := by simp

/-- Special orthogonal group `SO_n(K, Q) = {g ∈ SL_n(K) | g^T Q g = Q}` for a symmetric matrix `Q`. -/
def SOSubgroup (K : Type*) [Field K] (n : ℕ) (Q : Matrix (Fin n) (Fin n) K) :
    Subgroup (GL (Fin n) K) where
  carrier := {g | Matrix.GeneralLinearGroup.det g = 1 ∧
                  (g : Matrix (Fin n) (Fin n) K).transpose * Q * g = Q}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    refine ⟨by simp [ha.1, hb.1], ?_⟩
    change (a.val * b.val).transpose * Q * (a.val * b.val) = Q
    rw [Matrix.transpose_mul]
    calc b.val.transpose * a.val.transpose * Q * (a.val * b.val)
        = b.val.transpose * (a.val.transpose * Q * a.val) * b.val := by simp [Matrix.mul_assoc]
      _ = b.val.transpose * Q * b.val := by rw [ha.2]
      _ = Q := hb.2
  inv_mem' {a} ha := by
    refine ⟨by simp [ha.1], ?_⟩
    change (a⁻¹ : GL (Fin n) K).val.transpose * Q * (a⁻¹ : GL (Fin n) K).val = Q
    calc (a⁻¹ : GL (Fin n) K).val.transpose * Q * (a⁻¹ : GL (Fin n) K).val
        = (a⁻¹ : GL (Fin n) K).val.transpose * (a.val.transpose * Q * a.val) *
            (a⁻¹ : GL (Fin n) K).val := by rw [ha.2]
      _ = (a.val * (a⁻¹ : GL (Fin n) K).val).transpose * Q *
            (a.val * (a⁻¹ : GL (Fin n) K).val) := by
            rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
      _ = Q := by simp

/-- Ordered pair indexing of the 6 basis vectors `e_i ∧ e_j` (`0 ≤ i < j < 4`) of `∧² K^4`. -/
def wedgePair : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | 5 => (2, 3)

/-- Exterior square matrix `∧² A ∈ M_6(R)` of `A ∈ M_4(R)` via `2 × 2` minors
`(∧² A)_{(i,j),(k,l)} = A_{ik} A_{jl} - A_{il} A_{jk}`. -/
def wedge2Mat {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun r c =>
    let p := wedgePair r
    let q := wedgePair c
    A p.1 q.1 * A p.2 q.2 - A p.1 q.2 * A p.2 q.1

theorem wedge2Mat_one {R : Type*} [CommRing R] : wedge2Mat (1 : Matrix (Fin 4) (Fin 4) R) = 1 := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [wedge2Mat, wedgePair, Matrix.one_apply]

theorem wedge2Mat_mul {R : Type*} [CommRing R] (A B : Matrix (Fin 4) (Fin 4) R) :
    wedge2Mat (A * B) = wedge2Mat A * wedge2Mat B := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp only [wedge2Mat, wedgePair, Matrix.of_apply, Matrix.mul_apply,
      Fin.sum_univ_four, Fin.sum_univ_six] <;> ring

/-- Exterior-square representation `∧² : GL_4(K) →* GL_6(K)` (whose restriction to `SL_4` gives
the `SO_6` action via `∧² SL_4` in (6.2)). -/
def wedge2GL4 {K : Type*} [Field K] : GL (Fin 4) K →* GL (Fin 6) K where
  toFun g :=
    ⟨wedge2Mat g.val, wedge2Mat (g⁻¹ : GL (Fin 4) K).val,
      by rw [← wedge2Mat_mul]; simp [wedge2Mat_one],
      by rw [← wedge2Mat_mul]; simp [wedge2Mat_one]⟩
  map_one' := by ext i j; simp [wedge2Mat_one]
  map_mul' a b := by ext i j; simp [wedge2Mat_mul]

/-- Basis indexing of the 6 unordered pairs `(i, j)` (`0 ≤ i ≤ j < 3`) for `Sym² K^3`. -/
def sym2Pair : Fin 6 → Fin 3 × Fin 3
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (0, 2)
  | 3 => (1, 1)
  | 4 => (1, 2)
  | 5 => (2, 2)

/-- Symmetric-square matrix `Sym² A ∈ M_6(R)` of `A ∈ M_3(R)` on the monomial basis
`{x_i x_j : i ≤ j}` of degree-2 homogeneous polynomials in 3 variables. -/
def sym2Mat {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun r c =>
    let p := sym2Pair r
    let q := sym2Pair c
    if p.1 = p.2 then A p.1 q.1 * A p.2 q.2
    else A p.1 q.1 * A p.2 q.2 + A p.1 q.2 * A p.2 q.1

theorem sym2Mat_one {R : Type*} [CommRing R] : sym2Mat (1 : Matrix (Fin 3) (Fin 3) R) = 1 := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [sym2Mat, sym2Pair, Matrix.one_apply]

theorem sym2Mat_mul {R : Type*} [CommRing R] (A B : Matrix (Fin 3) (Fin 3) R) :
    sym2Mat (A * B) = sym2Mat A * sym2Mat B := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp only [sym2Mat, sym2Pair, Matrix.of_apply, Matrix.mul_apply,
      Fin.sum_univ_three, Fin.sum_univ_six, ↓reduceIte, Fin.reduceEq] <;> ring

/-- Symmetric-square representation `Sym² : GL_3(K) →* GL_6(K)` (action `Sym² SL_3` in (6.2)). -/
def sym2GL3 {K : Type*} [Field K] : GL (Fin 3) K →* GL (Fin 6) K where
  toFun g :=
    ⟨sym2Mat g.val, sym2Mat (g⁻¹ : GL (Fin 3) K).val,
      by rw [← sym2Mat_mul]; simp [sym2Mat_one],
      by rw [← sym2Mat_mul]; simp [sym2Mat_one]⟩
  map_one' := by ext i j; simp [sym2Mat_one]
  map_mul' a b := by ext i j; simp [sym2Mat_mul]

/-- Algebra endomorphism on `R[X₀, X₁]` induced by `A ∈ M_2(R)` via linear change of variables
`X_j ↦ ∑_i A_{i j} X_i` (canonical functorial action on symmetric powers). -/
def symAlgAct {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  MvPolynomial.aeval fun j =>
    MvPolynomial.C (A 0 j) * MvPolynomial.X 0 + MvPolynomial.C (A 1 j) * MvPolynomial.X 1

theorem symAlgAct_one {R : Type*} [CommRing R] :
    symAlgAct (1 : Matrix (Fin 2) (Fin 2) R) = AlgHom.id R (MvPolynomial (Fin 2) R) := by
  apply MvPolynomial.algHom_ext
  intro j
  fin_cases j <;> simp [symAlgAct, Matrix.one_apply]

theorem symAlgAct_mul {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) :
    symAlgAct (A * B) = (symAlgAct A).comp (symAlgAct B) := by
  apply MvPolynomial.algHom_ext
  intro j
  match j with
  | 0 =>
    simp only [symAlgAct, AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, map_mul,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  | 1 =>
    simp only [symAlgAct, AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, map_mul,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Matrix.mul_apply, Fin.sum_univ_two]
    ring

/-- Monomial basis element `e_j = X_0^{5-j} X_1^j` (`0 ≤ j ≤ 5`) of degree-5 binary forms. -/
def sym5Basis {R : Type*} [CommRing R] (j : Fin 6) : MvPolynomial (Fin 2) R :=
  MvPolynomial.X 0 ^ (5 - j.val) * MvPolynomial.X 1 ^ j.val

/-- Degree-5 monomial exponent `![5 - j, j] : Fin 2 →₀ ℕ`. -/
def sym5Exp (j : Fin 6) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (5 - j.val) + Finsupp.single 1 j.val

theorem sym5Basis_eq_monomial {R : Type*} [CommRing R] (j : Fin 6) :
    (sym5Basis j : MvPolynomial (Fin 2) R) = MvPolynomial.monomial (sym5Exp j) 1 := by
  simp only [sym5Basis, sym5Exp, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one]

/-- Matrix of `Sym⁵(A) ∈ M_6(R)` in the monomial basis `{X_0^{5-j} X_1^j}`:
`(Sym⁵ A)_{r, c} = coeff_{(5-r, r)} (symAlgAct A (X_0^{5-c} X_1^c))`. -/
def sym5Mat {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun r c => (symAlgAct A (sym5Basis c)).coeff (sym5Exp r)

theorem sym5Basis_decomp {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) (c : Fin 6) :
    symAlgAct A (sym5Basis c) = ∑ k : Fin 6, MvPolynomial.C (sym5Mat A k c) * sym5Basis k := by
  have hhom : (symAlgAct A (sym5Basis c)).IsHomogeneous 5 := by
    have h0 : (symAlgAct A (MvPolynomial.X 0)).IsHomogeneous 1 := by
      simpa [symAlgAct] using
        (MvPolynomial.isHomogeneous_X R (0 : Fin 2)).C_mul (A 0 0) |>.add
        ((MvPolynomial.isHomogeneous_X R (1 : Fin 2)).C_mul (A 1 0))
    have h1 : (symAlgAct A (MvPolynomial.X 1)).IsHomogeneous 1 := by
      simpa [symAlgAct] using
        (MvPolynomial.isHomogeneous_X R (0 : Fin 2)).C_mul (A 0 1) |>.add
        ((MvPolynomial.isHomogeneous_X R (1 : Fin 2)).C_mul (A 1 1))
    rw [sym5Basis, map_mul, map_pow, map_pow]
    have h5 : 5 - c.val + c.val = 5 := Nat.sub_add_cancel (Nat.le_of_lt_succ c.isLt)
    rw [← h5]
    simpa [mul_one] using (h0.pow (5 - c.val)).mul (h1.pow c.val)
  ext d
  rw [MvPolynomial.coeff_sum]
  have hbasis_coeff : ∀ k : Fin 6,
      (MvPolynomial.C (sym5Mat A k c) * sym5Basis k).coeff d =
        if d = sym5Exp k then sym5Mat A k c else 0 := by
    intro k
    rw [sym5Basis_eq_monomial, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    by_cases h : sym5Exp k = d
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [hbasis_coeff]
  have hdeg2 : ∀ f : Fin 2 →₀ ℕ, (Finsupp.weight (1 : Fin 2 → ℕ)) f = f 0 + f 1 := fun f => by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]
  by_cases hd : (Finsupp.weight (1 : Fin 2 → ℕ)) d = 5
  · have hsum5 : d 0 + d 1 = 5 := by rwa [← hdeg2 d]
    have hlt : d 1 < 6 := by omega
    let k0 : Fin 6 := ⟨d 1, hlt⟩
    have hdk : d = sym5Exp k0 := by
      ext t
      fin_cases t
      · simp [sym5Exp, k0]; omega
      · simp [sym5Exp, k0]
    have huniq : ∀ k : Fin 6, d = sym5Exp k ↔ k = k0 := by
      intro k
      constructor
      · intro h
        have h1 := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) h
        simp [sym5Exp] at h1
        exact Fin.ext h1.symm
      · intro h; subst h; exact hdk
    simp_rw [huniq]
    rw [Finset.sum_ite_eq' Finset.univ k0]
    simp [sym5Mat, hdk]
  · rw [Finset.sum_eq_zero]
    · by_contra hne
      exact hd (hhom hne)
    · intro k _
      have hne_exp : d ≠ sym5Exp k := by
        intro h
        apply hd
        rw [h, hdeg2]
        simp only [sym5Exp, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add]
        omega
      simp [hne_exp]

theorem sym5Mat_one {R : Type*} [CommRing R] : sym5Mat (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext r c
  simp only [sym5Mat, Matrix.of_apply, symAlgAct_one, AlgHom.id_apply, Matrix.one_apply,
    sym5Basis_eq_monomial, MvPolynomial.coeff_monomial]
  have hinj : sym5Exp c = sym5Exp r ↔ r = c := by
    constructor
    · intro h
      have h1 := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) h
      simp [sym5Exp] at h1
      exact Fin.ext h1.symm
    · intro h; rw [h]
  simp [hinj]

theorem sym5Mat_mul {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) :
    sym5Mat (A * B) = sym5Mat A * sym5Mat B := by
  ext r c
  simp only [sym5Mat, Matrix.of_apply, Matrix.mul_apply, symAlgAct_mul, AlgHom.comp_apply]
  conv_lhs => rw [sym5Basis_decomp B c]
  rw [map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, show (symAlgAct A) (MvPolynomial.C (sym5Mat B k c)) = MvPolynomial.C (sym5Mat B k c) from
    MvPolynomial.aeval_C _ _, MvPolynomial.coeff_C_mul, mul_comm]
  rfl

/-- Fifth symmetric power `Sym⁵ : GL_2(K) →* GL_6(K)` (action `Sym⁵ SL_2` in (6.2)). -/
def sym5GL2 {K : Type*} [Field K] : GL (Fin 2) K →* GL (Fin 6) K where
  toFun g :=
    ⟨sym5Mat g.val, sym5Mat (g⁻¹ : GL (Fin 2) K).val,
      by rw [← sym5Mat_mul]; simp [sym5Mat_one],
      by rw [← sym5Mat_mul]; simp [sym5Mat_one]⟩
  map_one' := by ext i j; simp [sym5Mat_one]
  map_mul' a b := by ext i j; simp [sym5Mat_mul]

/-- Kronecker tensor product `GL_2(K) × GL_3(K) →* GL_6(K)` via `Fin 6 ≃ Fin 2 × Fin 3`
(giving `SL_2 ⊗ SL_3` and `SL_2 ⊗ SO_3` in (6.2)). -/
def fin6To23 (r : Fin 6) : Fin 2 × Fin 3 :=
  (⟨r.val / 3, by omega⟩, ⟨r.val % 3, by omega⟩)

def tensorMat23 {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (B : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun r c => A (fin6To23 r).1 (fin6To23 c).1 * B (fin6To23 r).2 (fin6To23 c).2

theorem tensorMat23_one {R : Type*} [CommRing R] :
    tensorMat23 (1 : Matrix (Fin 2) (Fin 2) R) (1 : Matrix (Fin 3) (Fin 3) R) = 1 := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [tensorMat23, fin6To23, Matrix.one_apply]

theorem tensorMat23_mul {R : Type*} [CommRing R]
    (A₁ A₂ : Matrix (Fin 2) (Fin 2) R) (B₁ B₂ : Matrix (Fin 3) (Fin 3) R) :
    tensorMat23 (A₁ * A₂) (B₁ * B₂) = tensorMat23 A₁ B₁ * tensorMat23 A₂ B₂ := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp only [tensorMat23, fin6To23, Matrix.of_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_six,
      Fin.val_zero, Fin.val_one, Fin.val_two] <;> norm_num <;> ring

def tensorGL2GL3 {K : Type*} [Field K] : GL (Fin 2) K × GL (Fin 3) K →* GL (Fin 6) K where
  toFun p :=
    ⟨tensorMat23 p.1.val p.2.val, tensorMat23 (p.1⁻¹ : GL (Fin 2) K).val (p.2⁻¹ : GL (Fin 3) K).val,
      by rw [← tensorMat23_mul]; simp [tensorMat23_one],
      by rw [← tensorMat23_mul]; simp [tensorMat23_one]⟩
  map_one' := by ext i j; simp [tensorMat23_one]
  map_mul' a b := by ext i j; simp [tensorMat23_mul]

/-- Conjugate-type predicate: two subgroups of `GL_n(K)` are conjugate in `GL_n(K)`. -/
def IsConjugateSubgroup {K : Type*} [Field K] {n : ℕ}
    (G₁ G₂ : Subgroup (GL (Fin n) K)) : Prop :=
  ∃ g : GL (Fin n) K, ∀ x, x ∈ G₁ ↔ g * x * g⁻¹ ∈ G₂

/-- The `SL_2 ⊗ SO_3` subgroup of `GL_6(K)` (with standard diagonal form `I_3` on `SO_3`). -/
def tensorSL2SO3Subgroup (K : Type*) [Field K] : Subgroup (GL (Fin 6) K) :=
  (SLSubgroup K 2 |>.prod (SOSubgroup K 3 1)).map tensorGL2GL3

/-- The `SL_2 ⊗ SL_3` subgroup of `GL_6(K)`. -/
def tensorSL2SL3Subgroup (K : Type*) [Field K] : Subgroup (GL (Fin 6) K) :=
  (SLSubgroup K 2 |>.prod (SLSubgroup K 3)).map tensorGL2GL3

/-! ### 3. ℓ-adic Matrix Exponential and ℓ-adic Lie Algebras -/

/-- The `ℓ`-adic matrix exponential series `exp_ℓ(X) = ∑_{k=0}^∞ X^k / k!` in `M_n(ℚ_ℓ)`. -/
def padicMatrixExp (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℚ_[ℓ]) : Matrix (Fin n) (Fin n) ℚ_[ℓ] :=
  ∑' k : ℕ, ((k.factorial : ℚ_[ℓ])⁻¹) • X ^ k

/-- The `ℓ`-adic Lie algebra of the topological closure `H̄ ≤ GL_n(ℚ_ℓ)` of a subgroup `H`
(Bourbaki / Serre): `X ∈ Lie_ℓ(H̄)` iff for all sufficiently large `k`, the exponential series
`exp_ℓ(ℓ^k X)` is `Summable` and its sum lies in `closure (H : Set (GL (Fin n) ℚ_[ℓ]))`.
(Passing to the closure guarantees a genuine `ℚ_ℓ`-Lie algebra for every subgroup `H`.) -/
def padicLieAlgebra (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    (H : Subgroup (GL (Fin n) ℚ_[ℓ])) : Set (Matrix (Fin n) (Fin n) ℚ_[ℓ]) :=
  {X | ∃ m : ℕ, ∀ k ≥ m,
    Summable (fun j : ℕ => ((j.factorial : ℚ_[ℓ])⁻¹) • (((ℓ : ℚ_[ℓ]) ^ k • X) ^ j)) ∧
    ∃ g : GL (Fin n) ℚ_[ℓ],
      (g : Matrix (Fin n) (Fin n) ℚ_[ℓ]) = padicMatrixExp ℓ ((ℓ : ℚ_[ℓ]) ^ k • X) ∧
      g ∈ closure (H : Set (GL (Fin n) ℚ_[ℓ]))}

/-- Openness of a subgroup `H ≤ GL_n(ℚ_ℓ)` in a target subgroup `G ≤ GL_n(ℚ_ℓ)`:
`H` contains an `ℓ`-adic neighborhood of `1` in `G` (the paper §10.2). -/
def ContainsIdentityNeighborhoodIn (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    (H G : Subgroup (GL (Fin n) ℚ_[ℓ])) : Prop :=
  ∃ U : Set (GL (Fin n) ℚ_[ℓ]), IsOpen U ∧ (1 : GL (Fin n) ℚ_[ℓ]) ∈ U ∧
    (U ∩ (G : Set (GL (Fin n) ℚ_[ℓ]))) ⊆ (H : Set (GL (Fin n) ℚ_[ℓ]))

/-! ### 4. Concrete Compiled Examples -/

/-- Example 4.1: `SL_n(K)` is Zariski-closed in `GL_n(K)`, cut out by `det(X) - 1 = 0`. -/
theorem sl_isZariskiClosed (K : Type*) [Field K] (n : ℕ) :
    IsZariskiClosedGL ((SLSubgroup K n : Subgroup (GL (Fin n) K)) : Set (GL (Fin n) K)) := by
  refine ⟨{(genericMatrix K n).det - 1}, ?_⟩
  ext g
  have hmap : (genericMatrix K n).map (glCoordEval g).toRingHom = (g : Matrix (Fin n) (Fin n) K) := by
    ext i j; simp [genericMatrix, glCoordEval]
  have hdet : glCoordEval g (genericMatrix K n).det = (g : Matrix (Fin n) (Fin n) K).det := by
    change (glCoordEval g).toRingHom (genericMatrix K n).det = _
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap]
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, SetLike.mem_coe, SLSubgroup,
    Subgroup.mem_mk, map_sub, map_one, sub_eq_zero, hdet]
  constructor
  · intro h; exact congr_arg Units.val h
  · intro h; exact Units.ext h

/-- Example 4.2: `{1}` is Zariski-closed in `GL_n(K)`, so `zariskiClosureGL {1} = {1}`. -/
theorem zariskiClosureGL_singleton_one (K : Type*) [Field K] (n : ℕ) :
    zariskiClosureGL ({1} : Set (GL (Fin n) K)) = {1} := by
  refine Set.Subset.antisymm ?_ (subset_zariskiClosureGL _)
  intro g hg
  simp only [Set.mem_singleton_iff]
  ext i j
  have h := hg (MvPolynomial.X (some (i, j)) - MvPolynomial.C (if i = j then (1 : K) else 0))
    (fun x hx => by
      simp only [Set.mem_singleton_iff] at hx
      subst hx
      simp [glCoordEval, Matrix.one_apply])
  simp only [map_sub, glCoordEval, MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_eq_zero] at h
  simpa [Matrix.one_apply] using h

/-- Example 4.3: `exp_ℓ(0) = 1` and `0 ∈ Lie_ℓ(H)` for every subgroup `H ≤ GL_n(ℚ_ℓ)`. -/
theorem padicMatrixExp_zero (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    padicMatrixExp ℓ (0 : Matrix (Fin n) (Fin n) ℚ_[ℓ]) = 1 := by
  unfold padicMatrixExp
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    rw [zero_pow hk, smul_zero]

theorem zero_mem_padicLieAlgebra (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    (H : Subgroup (GL (Fin n) ℚ_[ℓ])) :
    (0 : Matrix (Fin n) (Fin n) ℚ_[ℓ]) ∈ padicLieAlgebra ℓ H := by
  refine ⟨0, fun k _ => ⟨?_, 1, ?_, subset_closure H.one_mem⟩⟩
  · refine summable_of_ne_finset_zero (s := {0}) fun j hj => ?_
    simp only [Finset.mem_singleton] at hj
    rw [smul_zero, zero_pow hj, smul_zero]
  · rw [smul_zero, padicMatrixExp_zero]
    rfl

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- Example 4.4: Concrete nontrivial `6 × 6` skew-symplectic matrix `Z ∈ sp_6(ℚ_5)` (`Z^T J_6 + J_6 Z = 0`)
and `tr(Z) = 0`, matching the paper §10.2. -/
def sampleSkewSp6 : Matrix (Fin 6) (Fin 6) ℚ_[5] :=
  Matrix.of fun i j =>
    if i.val + 3 = j.val then 5
    else if j.val + 3 = i.val then 5
    else 0

theorem sampleSkewSp6_skew :
    sampleSkewSp6.transpose * standardJ6 ℚ_[5] + standardJ6 ℚ_[5] * sampleSkewSp6 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sampleSkewSp6, standardJ6, Matrix.mul_apply, Fin.sum_univ_six]

theorem sampleSkewSp6_trace : sampleSkewSp6.trace = 0 := by
  simp [Matrix.trace, sampleSkewSp6]

/-- Example 4.5: Concrete NONZERO nilpotent matrix `N = [[0, 1], [0, 0]] ∈ sl_2(ℚ_5)`
genuinely belongs to `padicLieAlgebra 5 (SLSubgroup ℚ_[5] 2)`:
`N^2 = 0`, so `exp_5(5^k N) = I + 5^k N` has determinant `1` for every `k ≥ 0`. -/
def sampleNilpSL2 : Matrix (Fin 2) (Fin 2) ℚ_[5] :=
  !![0, 1; 0, 0]

theorem sampleNilpSL2_ne_zero : sampleNilpSL2 ≠ 0 := by
  intro h
  have := congr_fun (congr_fun h 0) 1
  simp [sampleNilpSL2] at this

theorem sampleNilpSL2_sq : sampleNilpSL2 ^ 2 = 0 := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sampleNilpSL2, Matrix.mul_apply, Fin.sum_univ_two]

theorem padicMatrixExp_smul_nilp (c : ℚ_[5]) :
    padicMatrixExp 5 (c • sampleNilpSL2) = 1 + c • sampleNilpSL2 := by
  unfold padicMatrixExp
  have hpow : ∀ k ≥ 2, ((k.factorial : ℚ_[5])⁻¹) • (c • sampleNilpSL2) ^ k = 0 := by
    intro k hk
    have hsmul : (c • sampleNilpSL2) ^ k = (c ^ k) • (sampleNilpSL2 ^ k) := by
      rw [smul_pow]
    have hnilp : sampleNilpSL2 ^ k = 0 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [pow_add, sampleNilpSL2_sq, zero_mul]
    rw [hsmul, hnilp, smul_zero, smul_zero]
  rw [tsum_eq_sum (s := {0, 1})]
  · simp [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact hpow k (by omega)

theorem sampleNilpSL2_mem_padicLieAlgebra_SL2 :
    sampleNilpSL2 ∈ padicLieAlgebra 5 (SLSubgroup ℚ_[5] 2) := by
  refine ⟨0, fun k _ => ?_⟩
  let c : ℚ_[5] := (5 : ℚ_[5]) ^ k
  have hsum : Summable (fun j : ℕ => ((j.factorial : ℚ_[5])⁻¹) • ((c • sampleNilpSL2) ^ j)) := by
    refine summable_of_ne_finset_zero (s := {0, 1}) fun j hj => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have hj2 : 2 ≤ j := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj2
    rw [smul_pow, pow_add sampleNilpSL2, sampleNilpSL2_sq, zero_mul, smul_zero, smul_zero]
  let g : GL (Fin 2) ℚ_[5] :=
    ⟨1 + c • sampleNilpSL2, 1 - c • sampleNilpSL2,
      by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [sampleNilpSL2, Matrix.mul_apply, Fin.sum_univ_two],
      by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [sampleNilpSL2, Matrix.mul_apply, Fin.sum_univ_two]⟩
  refine ⟨hsum, g, ?_, ?_⟩
  · exact (padicMatrixExp_smul_nilp c).symm
  · apply subset_closure
    change Matrix.GeneralLinearGroup.det g = 1
    apply Units.ext
    change (1 + c • sampleNilpSL2).det = 1
    rw [Matrix.det_fin_two]
    simp [sampleNilpSL2]

/-- Example 4.6: `zariskiIdentityComponent` is genuinely bounded by `G` (does not collapse to `⊤`),
vanishes on `⊥`, and satisfies `O_n(K, Q)^∘ ≤ SO_n(K, Q)` when `Q` is invertible! -/
theorem zariskiIdentityComponent_bot (K : Type*) [Field K] (n : ℕ) :
    zariskiIdentityComponent (⊥ : Subgroup (GL (Fin n) K)) = ⊥ :=
  le_bot_iff.mp (zariskiIdentityComponent_le ⊥)

theorem so_isZariskiClosed (K : Type*) [Field K] (n : ℕ) (Q : Matrix (Fin n) (Fin n) K) :
    IsZariskiClosedGL ((SOSubgroup K n Q : Subgroup (GL (Fin n) K)) : Set (GL (Fin n) K)) := by
  let polyMat : Matrix (Fin n) (Fin n) (MvPolynomial (Option (Fin n × Fin n)) K) :=
    (genericMatrix K n).transpose * Q.map MvPolynomial.C * genericMatrix K n - Q.map MvPolynomial.C
  refine ⟨{(genericMatrix K n).det - 1} ∪ Set.range (fun p : Fin n × Fin n => polyMat p.1 p.2), ?_⟩
  ext g
  have hmap : (genericMatrix K n).map (glCoordEval g).toRingHom = (g : Matrix (Fin n) (Fin n) K) := by
    ext i j; simp [genericMatrix, glCoordEval]
  have hQ : (Q.map MvPolynomial.C).map (glCoordEval g).toRingHom = Q := by
    ext i j; simp [glCoordEval]
  have hdet : glCoordEval g (genericMatrix K n).det = (g : Matrix (Fin n) (Fin n) K).det := by
    change (glCoordEval g).toRingHom (genericMatrix K n).det = _
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap]
  have hpoly : ∀ i j : Fin n, glCoordEval g (polyMat i j) =
      ((g : Matrix (Fin n) (Fin n) K).transpose * Q * g - Q) i j := by
    intro i j
    have htr : ((genericMatrix K n).transpose).map (glCoordEval g).toRingHom =
        (g : Matrix (Fin n) (Fin n) K).transpose := by
      ext r c; simp [genericMatrix, glCoordEval]
    have heval : polyMat.map (glCoordEval g).toRingHom =
        (g : Matrix (Fin n) (Fin n) K).transpose * Q * g - Q := by
      change (glCoordEval g).toRingHom.mapMatrix polyMat = _
      simp only [polyMat, map_sub, map_mul, RingHom.mapMatrix_apply, htr, hmap, hQ]
    exact congr_fun (congr_fun heval i) j
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Set.mem_range,
    SetLike.mem_coe, SOSubgroup, Subgroup.mem_mk]
  constructor
  · rintro ⟨hd, hq⟩ f (rfl | ⟨⟨i, j⟩, rfl⟩)
    · simp only [map_sub, map_one, hdet, sub_eq_zero]
      exact congr_arg Units.val hd
    · rw [hpoly, hq, sub_self]; rfl
  · intro h
    refine ⟨Units.ext ?_, ?_⟩
    · have h0 := h _ (Or.inl rfl)
      simp only [map_sub, map_one, hdet, sub_eq_zero] at h0
      exact h0
    · ext i j
      have h0 := h _ (Or.inr ⟨(i, j), rfl⟩)
      rw [hpoly, Matrix.sub_apply, sub_eq_zero] at h0
      exact h0

theorem zariskiIdentityComponent_O_le_SO (K : Type*) [Field K] (n : ℕ)
    (Q : Matrix (Fin n) (Fin n) K) (hQ : IsUnit Q.det) :
    zariskiIdentityComponent (OSubgroup K n Q) ≤ SOSubgroup K n Q := by
  classical
  have hle : SOSubgroup K n Q ≤ OSubgroup K n Q := fun g hg => hg.2
  -- Show `[O_n(K, Q) : SO_n(K, Q)] ≤ 2` via `det : O_n(K, Q) →* {±1}`
  let detHom : OSubgroup K n Q →* Units ℤ :=
    { toFun := fun g =>
        if Matrix.GeneralLinearGroup.det g.1 = 1 then 1 else -1
      map_one' := by simp
      map_mul' := fun a b => by
        have hsq : ∀ x : OSubgroup K n Q, (x.1 : Matrix (Fin n) (Fin n) K).det ^ 2 = 1 := fun x => by
          have hx : (x.1 : Matrix (Fin n) (Fin n) K).transpose * Q * x.1 = Q := x.2
          have hd := congr_arg Matrix.det hx
          rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hd
          have hd' : ((x.1 : Matrix (Fin n) (Fin n) K).det ^ 2) * Q.det = 1 * Q.det := by
            simpa [sq, mul_assoc, mul_left_comm, mul_comm] using hd
          exact mul_right_cancel₀ hQ.ne_zero hd'
        have hpm : ∀ x : OSubgroup K n Q,
            Matrix.GeneralLinearGroup.det x.1 = 1 ∨ Matrix.GeneralLinearGroup.det x.1 = -1 := fun x => by
          rcases sq_eq_one_iff.mp (hsq x) with h1 | hm1
          · exact Or.inl (Units.ext h1)
          · exact Or.inr (Units.ext hm1)
        rcases hpm a with ha | ha <;> rcases hpm b with hb | hb <;>
          by_cases hneg : (-1 : Kˣ) = 1 <;> simp [ha, hb, hneg] }
  have hker : detHom.ker ≤ (SOSubgroup K n Q).subgroupOf (OSubgroup K n Q) := by
    intro g hg
    change Matrix.GeneralLinearGroup.det g.1 = 1 ∧ _
    refine ⟨?_, g.2⟩
    by_contra hne
    have : detHom g = -1 := by simp [detHom, hne]
    rw [MonoidHom.mem_ker] at hg
    rw [hg] at this
    exact absurd this (by decide)
  have : detHom.ker.FiniteIndex := Subgroup.finiteIndex_ker detHom
  have : ((SOSubgroup K n Q).subgroupOf (OSubgroup K n Q)).FiniteIndex :=
    Subgroup.finiteIndex_of_le hker
  exact le_trans inf_le_right
    (iInf₂_le_of_le (SOSubgroup K n Q) hle
      (iInf₂_le_of_le (so_isZariskiClosed K n Q) inferInstance le_rfl))

end P102_1D.Monodromy
