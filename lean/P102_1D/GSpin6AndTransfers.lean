-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import P102_1D.AutomorphicGL
public import P102_1D.MonodromyAndLie
public import P102_1D.PartialLFunctions

@[expose] public section

/-!
# Object 5: Split GSpin_6(A_F), Discrete Spectrum, GSO_6(C) Dual Group, and ∧² : GL_4 → GL_6 Transfer

Textbook-faithful definitions of:
- Split `GSpin_6(R) = {(t, g) ∈ GL_1(R) × GL_4(R) : t^2 = det g}` (`[AsC, (2.7), (2.10)]`;
  the paper §5.1) and its adelic group `AdelicGSpin6 F`;
- Dual projection / standard representation `GSO_6(ℂ) ≃ (ℂ^× × GL_4(ℂ)) / {(z⁻², z I_4)} → GL_6(ℂ)`
  given by `(s, g) ↦ s · ∧² g` (`[AsC, (2.25), (2.27)]`), with proved kernel containment;
- Automorphic forms and discrete automorphic representations (`L^2` modulo center) of
  `GSpin_6(𝔸_F)` (`[HS]`, `[GT]`);
- Standard transfer from `GSpin_6` to `GL_6` (`IsStandardTransferGSpin6ToGL6`) and
  Kim's exterior-square transfer `∧² : GL_4 → GL_6` (`IsExtSquareTransfer`,
  `IsTwistedExtSquareTransfer`, `[Ki, Thm 5.3.1]`, the paper Theorem B);
- Concrete compiled examples (`sampleGSpin6Rat : GSpin6 ℚ`, `gso6StdRep_kernel_elem`,
  trivial discrete automorphic form on `AdelicGSpin6 ℚ`).
-/

noncomputable section

open NumberField IsDedekindDomain MeasureTheory P102_1D.Automorphic P102_1D.Monodromy
  P102_1D.LFunctions

namespace P102_1D.GSpin6

/-! ### 1. Split GSpin_6(R) and Adelic GSpin_6(A_F) -/

/-- Split general spin group `GSpin_6(R) = {(t, g) ∈ R^× × GL_4(R) : t^2 = det g}`
(`[AsC, (2.7), (2.10)]`, the paper §5.1). -/
def GSpin6Group (R : Type*) [CommRing R] : Subgroup (Rˣ × GL (Fin 4) R) where
  carrier := {p | p.1 ^ 2 = Matrix.GeneralLinearGroup.det p.2}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change (a.1 * b.1) ^ 2 = Matrix.GeneralLinearGroup.det (a.2 * b.2)
    rw [mul_pow, map_mul, ha, hb]
  inv_mem' {a} ha := by
    change (a.1⁻¹) ^ 2 = Matrix.GeneralLinearGroup.det a.2⁻¹
    rw [inv_pow, map_inv, ha]

/-- Functorial ring homomorphism map on `GSpin_6`. -/
def mapGSpin6 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    GSpin6Group R →* GSpin6Group S where
  toFun p :=
    ⟨(Units.map f.toMonoidHom p.1.1, Matrix.GeneralLinearGroup.map f p.1.2), by
      change (Units.map f.toMonoidHom p.1.1) ^ 2 =
        Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map f p.1.2)
      ext
      have hp := congr_arg Units.val p.2
      change (f (p.1.1 : R)) ^ 2 = ((p.1.2 : Matrix (Fin 4) (Fin 4) R).map f).det
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, ← map_pow]
      exact congr_arg f hp⟩
  map_one' := by
    apply Subtype.ext
    apply Prod.ext <;> simp
  map_mul' a b := by
    apply Subtype.ext
    apply Prod.ext <;> simp

/-- Adelic group `GSpin_6(𝔸_F) = GSpin_6(F_∞) × GSpin_6(𝔸_F^f)`. -/
abbrev AdelicGSpin6 (F : Type*) [Field F] [NumberField F] :=
  GSpin6Group (InfAdeles F) × GSpin6Group (FinAdeles F)

/-- Diagonal embedding of rational points `GSpin_6(F) → GSpin_6(𝔸_F)`. -/
def rationalPointGSpin6 (F : Type*) [Field F] [NumberField F] :
    GSpin6Group F →* AdelicGSpin6 F where
  toFun γ := (mapGSpin6 (algebraMap F (InfAdeles F)) γ, mapGSpin6 (algebraMap F (FinAdeles F)) γ)
  map_one' := by simp
  map_mul' a b := by simp

/-- Similitude character `sim : GSpin_6(R) →* R^×`, `(t, g) ↦ t` (`[AsC, §2]`). -/
def similitudeChar (R : Type*) [CommRing R] : GSpin6Group R →* Rˣ where
  toFun p := p.1.1
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Projection `GSpin_6(R) →* GL_4(R)`, `(t, g) ↦ g`. -/
def projGL4 (R : Type*) [CommRing R] : GSpin6Group R →* GL (Fin 4) R where
  toFun p := p.1.2
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Center embedding `𝔸_F^× → GSpin_6(𝔸_F)` via `z ↦ (z^2, z · I_4)` (since `(z^2)^2 = z^4 = det(z I_4)`). -/
def centerGSpin6 {R : Type*} [CommRing R] : Rˣ →* GSpin6Group R where
  toFun z :=
    ⟨(z ^ 2,
      ⟨Matrix.scalar (Fin 4) (z : R), Matrix.scalar (Fin 4) ((z⁻¹ : Rˣ) : R),
        by rw [← map_mul]; simp,
        by rw [← map_mul]; simp⟩),
     by
      ext
      change ((z : R) ^ 2) ^ 2 = (Matrix.scalar (Fin 4) (z : R)).det
      rw [Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_four]
      ring⟩
  map_one' := by
    apply Subtype.ext
    apply Prod.ext
    · simp
    · apply Units.ext; simp
  map_mul' a b := by
    apply Subtype.ext
    apply Prod.ext
    · simp [mul_pow]
    · apply Units.ext
      change Matrix.scalar (Fin 4) ((a * b : Rˣ) : R) =
        Matrix.scalar (Fin 4) (a : R) * Matrix.scalar (Fin 4) (b : R)
      rw [← map_mul]; rfl

/-! ### 2. Dual Group GSO_6(ℂ) and Standard 6-Dimensional Representation -/

/-- Standard 6-dimensional representation `(s, g) ↦ s · ∧² g` of `ℂ^× × GL_4(ℂ)` into `GL_6(ℂ)`
whose quotient by `{(z⁻², z · I_4) : z ∈ ℂ^×}` is the dual group `GSO_6(ℂ)`
(`[AsC, (2.25), (2.27)]`, the paper §5.1). -/
def gso6StdRep : ℂˣ × GL (Fin 4) ℂ →* GL (Fin 6) ℂ where
  toFun p :=
    let sc : GL (Fin 6) ℂ :=
      ⟨Matrix.scalar (Fin 6) (p.1 : ℂ), Matrix.scalar (Fin 6) ((p.1⁻¹ : ℂˣ) : ℂ),
        by rw [← map_mul]; simp,
        by rw [← map_mul]; simp⟩
    sc * wedge2GL4 p.2
  map_one' := by
    ext i j
    simp [Matrix.scalar_apply, Matrix.one_apply, wedge2GL4, wedge2Mat_one]
  map_mul' a b := by
    ext i j
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Units.val_mul, Matrix.mul_apply,
      Matrix.scalar_apply, Matrix.diagonal_apply]
    simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    simp [Finset.mul_sum, mul_assoc, mul_left_comm]

/-- The exact kernel element `(z⁻², z · I_4)` of `ℂ^× × GL_4(ℂ) → GSO_6(ℂ)` lies in `ker gso6StdRep`. -/
theorem gso6StdRep_kernel_elem (z : ℂˣ) :
    gso6StdRep (z⁻¹ ^ 2,
      ⟨Matrix.scalar (Fin 4) (z : ℂ), Matrix.scalar (Fin 4) ((z⁻¹ : ℂˣ) : ℂ),
        by rw [← map_mul]; simp,
        by rw [← map_mul]; simp⟩) = 1 := by
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [gso6StdRep, wedge2GL4, wedge2Mat, wedgePair, Matrix.mul_apply,
      Matrix.scalar_apply, Fin.sum_univ_six, sq] <;> field_simp

/-! ### 3. Automorphic Forms and Discrete Spectrum of GSpin_6(A_F) -/

/-- Right translation on `GSpin_6(𝔸_F)` by finite and infinite elements. -/
def rightFinGSpin6 {F : Type*} [Field F] [NumberField F]
    (h : GSpin6Group (FinAdeles F)) (φ : AdelicGSpin6 F → ℂ) : AdelicGSpin6 F → ℂ :=
  fun g => φ (g.1, g.2 * h)

def rightInfGSpin6 {F : Type*} [Field F] [NumberField F]
    (k : GSpin6Group (InfAdeles F)) (φ : AdelicGSpin6 F → ℂ) : AdelicGSpin6 F → ℂ :=
  fun g => φ (g.1 * k, g.2)

/-- Maximal compact subgroup `K_∞` of `GSpin_6(F_∞)`: pairs `(t, k)` with `|t_v| = 1` and
`k ∈ K_∞(GL_4(F_∞))`. -/
def IsMaximalCompactGSpin6 {F : Type*} [Field F] [NumberField F]
    (k : GSpin6Group (InfAdeles F)) : Prop :=
  (∀ v : InfinitePlace F, ‖k.1.1.val v‖ = 1) ∧ IsMaximalCompactInf k.1.2

open Classical in
/-- Smooth automorphic form on `GSpin_6(𝔸_F)` (left `GSpin_6(F)`-invariant, `C^∞` at `∞`,
locally constant at finite places, `K_∞`-finite, moderate growth in ambient `GL_1 × GL_4` height). -/
structure IsAutomorphicFormGSpin6 (F : Type*) [Field F] [NumberField F]
    (φ : AdelicGSpin6 F → ℂ) : Prop where
  rational : ∀ (γ : GSpin6Group F) (g : AdelicGSpin6 F), φ (rationalPointGSpin6 F γ * g) = φ g
  smooth : ∀ h : GSpin6Group (FinAdeles F),
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ArchCoordSpace F 1 × ArchCoordSpace F 4 =>
        if hp : IsUnit (infMatOfCoords p.1) ∧ IsUnit (infMatOfCoords p.2) then
          if hdet : (hp.1.unit.val 0 0) ^ 2 = Matrix.GeneralLinearGroup.det hp.2.unit then
            φ (⟨(⟨hp.1.unit.val 0 0, hp.1.unit.inv 0 0,
                by have h1 := congr_fun (congr_fun hp.1.unit.val_inv 0) 0; simpa [Matrix.mul_apply] using h1,
                by have h2 := congr_fun (congr_fun hp.1.unit.inv_val 0) 0; simpa [Matrix.mul_apply] using h2⟩,
              hp.2.unit), Units.ext hdet⟩, h)
          else 0
        else 0)
      {p | ∃ hp : IsUnit (infMatOfCoords p.1) ∧ IsUnit (infMatOfCoords p.2),
        (hp.1.unit.val 0 0) ^ 2 = Matrix.GeneralLinearGroup.det hp.2.unit}
  locallyConstant : ∃ U : Subgroup (GSpin6Group (FinAdeles F)),
    IsOpen (U : Set (GSpin6Group (FinAdeles F))) ∧ ∀ h ∈ U, rightFinGSpin6 h φ = φ
  kFinite : FiniteDimensional ℂ
    (Submodule.span ℂ {ψ | ∃ k : GSpin6Group (InfAdeles F),
      IsMaximalCompactGSpin6 k ∧ ψ = rightInfGSpin6 k φ})
  moderate : ∀ h : GSpin6Group (FinAdeles F), ∃ (C : ℝ) (N : ℕ),
    ∀ g : GSpin6Group (InfAdeles F),
      ‖φ (g, h)‖ ≤ C * infHeight g.1.2 ^ N

/-- Matrix exponential in `GSpin_6(F_v)` at an archimedean place `v` along a Lie algebra element
`X ∈ M_4(F_v)` (paired with `t = exp(tr(X)/2)` so `t^2 = exp(tr X) = det(exp X)`): we parameterize
directly via `(a, X)` with `exp(a)^2 = det(exp X)`. -/
def expInfGSpin6At {F : Type*} [Field F] [NumberField F]
    (v : InfinitePlace F) (a : v.Completion) (X : Matrix (Fin 4) (Fin 4) v.Completion)
    (hdet : (expInfAt v (Matrix.diagonal (fun _ : Fin 1 => a)) : GL (Fin 1) (InfAdeles F)).val 0 0 ^ 2 =
      Matrix.GeneralLinearGroup.det (expInfAt v X)) : GSpin6Group (InfAdeles F) :=
  ⟨(⟨(expInfAt v (Matrix.diagonal (fun _ : Fin 1 => a))).val 0 0,
     (expInfAt v (Matrix.diagonal (fun _ : Fin 1 => a))).inv 0 0,
     by
       have h := congr_fun (congr_fun (expInfAt v (Matrix.diagonal (fun _ : Fin 1 => a))).val_inv 0) 0
       simpa [Matrix.mul_apply] using h,
     by
       have h := congr_fun (congr_fun (expInfAt v (Matrix.diagonal (fun _ : Fin 1 => a))).inv_val 0) 0
       simpa [Matrix.mul_apply] using h⟩,
    expInfAt v X),
   by
     change _ = Matrix.GeneralLinearGroup.det (expInfAt v X)
     exact Units.ext hdet⟩

/-- Right Lie derivative on `GSpin_6(𝔸_F)` along a 1-parameter subgroup `γ : ℝ → GSpin_6(F_∞)`. -/
def lieDerivCurveGSpin6 {F : Type*} [Field F] [NumberField F]
    (γ : ℝ → GSpin6Group (InfAdeles F)) (φ : AdelicGSpin6 F → ℂ) : AdelicGSpin6 F → ℂ :=
  fun g => deriv (fun t : ℝ => φ (g.1 * γ t, g.2)) 0

/-- Smooth 1-parameter archimedean subgroup `γ : ℝ → GSpin_6(F_∞)`: a group homomorphism from
`(ℝ, +)` whose `GL_1(F_∞)` and `GL_4(F_∞)` coordinates are `C^∞` curves in `ArchCoordSpace`. -/
def IsSmoothOneParamGSpin6 {F : Type*} [Field F] [NumberField F]
    (γ : ℝ → GSpin6Group (InfAdeles F)) : Prop :=
  γ 0 = 1 ∧ (∀ s t : ℝ, γ (s + t) = γ s * γ t) ∧
  ∃ (c1 : ℝ → ArchCoordSpace F 1) (c4 : ℝ → ArchCoordSpace F 4),
    ContDiff ℝ (⊤ : ℕ∞) c1 ∧ ContDiff ℝ (⊤ : ℕ∞) c4 ∧
    ∀ t : ℝ,
      infMatOfCoords (c1 t) 0 0 = (γ t).1.1.val ∧
      infMatOfCoords (c4 t) = (γ t).1.2.val

/-- Full center `Z(GSpin_6)(𝔸_F) = {(t, z I_4) : t^2 = z^4}` (including finite-order central
elements such as `(-1, I_4)`). -/
def fullCenterGSpin6 (F : Type*) [Field F] [NumberField F] : Subgroup (AdelicGSpin6 F) where
  carrier := {z | (∃ c₁ : (InfAdeles F)ˣ, z.1.1.2.val = Matrix.scalar (Fin 4) (c₁ : InfAdeles F)) ∧
                  (∃ c₂ : (FinAdeles F)ˣ, z.2.1.2.val = Matrix.scalar (Fin 4) (c₂ : FinAdeles F))}
  one_mem' := ⟨⟨1, by ext i j; simp [Matrix.scalar_apply, Matrix.one_apply]⟩,
               ⟨1, by ext i j; simp [Matrix.scalar_apply, Matrix.one_apply]⟩⟩
  mul_mem' := by
    rintro a b ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ ⟨⟨d₁, hd₁⟩, ⟨d₂, hd₂⟩⟩
    refine ⟨⟨c₁ * d₁, ?_⟩, ⟨c₂ * d₂, ?_⟩⟩
    · change a.1.1.2.val * b.1.1.2.val = _; rw [hc₁, hd₁, ← map_mul]; rfl
    · change a.2.1.2.val * b.2.1.2.val = _; rw [hc₂, hd₂, ← map_mul]; rfl
  inv_mem' := by
    rintro a ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩
    refine ⟨⟨c₁⁻¹, ?_⟩, ⟨c₂⁻¹, ?_⟩⟩
    · have h : a.1.1.2.val * Matrix.scalar (Fin 4) ((c₁⁻¹ : (InfAdeles F)ˣ) : InfAdeles F) = 1 := by
        rw [hc₁, ← map_mul]; simp
      have h2 := congrArg (fun M => a.1.1.2.inv * M) h
      simpa [← Matrix.mul_assoc, a.1.1.2.inv_val] using h2.symm
    · have h : a.2.1.2.val * Matrix.scalar (Fin 4) ((c₂⁻¹ : (FinAdeles F)ˣ) : FinAdeles F) = 1 := by
        rw [hc₂, ← map_mul]; simp
      have h2 := congrArg (fun M => a.2.1.2.inv * M) h
      simpa [← Matrix.mul_assoc, a.2.1.2.inv_val] using h2.symm

/-- Subgroup `Z(GSpin_6)(𝔸_F) · GSpin_6(F) ≤ GSpin_6(𝔸_F)`. -/
def centerAndRationalGSpin6 (F : Type*) [Field F] [NumberField F] : Subgroup (AdelicGSpin6 F) :=
  fullCenterGSpin6 F ⊔ (rationalPointGSpin6 F).range

/-- Right-coset equivalence relation for `Z(GSpin_6)(𝔸_F) GSpin_6(F) \ GSpin_6(𝔸_F)`. -/
def rightCosetSetoidGSpin6 (F : Type*) [Field F] [NumberField F] : Setoid (AdelicGSpin6 F) where
  r g₁ g₂ := g₁ * g₂⁻¹ ∈ centerAndRationalGSpin6 F
  iseqv :=
    { refl := fun g => by simp [(centerAndRationalGSpin6 F).one_mem]
      symm := fun {g₁ g₂} h => by
        have h' := (centerAndRationalGSpin6 F).inv_mem h
        simpa [mul_inv_rev] using h'
      trans := fun {g₁ g₂ g₃} h₁₂ h₂₃ => by
        have h' := (centerAndRationalGSpin6 F).mul_mem h₁₂ h₂₃
        simpa [mul_assoc] using h' }

/-- Homogeneous quotient space `Z(GSpin_6)(𝔸_F) GSpin_6(F) \ GSpin_6(𝔸_F)`. -/
def GSpin6ModCenter (F : Type*) [Field F] [NumberField F] : Type _ :=
  Quotient (rightCosetSetoidGSpin6 F)

instance (F : Type*) [Field F] [NumberField F] :
    MulAction (AdelicGSpin6 F)ᵐᵒᵖ (GSpin6ModCenter F) where
  smul g q := Quotient.liftOn q
    (fun x => Quotient.mk (rightCosetSetoidGSpin6 F) (x * g.unop))
    (fun a b hab => by
      apply Quotient.sound
      change (a * g.unop) * (b * g.unop)⁻¹ ∈ centerAndRationalGSpin6 F
      have h1 : (a * g.unop) * (b * g.unop)⁻¹ = a * b⁻¹ := by group
      rw [h1]; exact hab)
  one_smul q := Quotient.inductionOn q fun x => by
    change Quotient.mk (rightCosetSetoidGSpin6 F) (x * 1) = Quotient.mk (rightCosetSetoidGSpin6 F) x
    simp
  mul_smul g₁ g₂ q := Quotient.inductionOn q fun x => by
    change Quotient.mk (rightCosetSetoidGSpin6 F) (x * (g₂.unop * g₁.unop)) =
      Quotient.mk (rightCosetSetoidGSpin6 F) ((x * g₂.unop) * g₁.unop)
    rw [mul_assoc]

instance (F : Type*) [Field F] [NumberField F] : TopologicalSpace (GSpin6ModCenter F) :=
  instTopologicalSpaceQuotient

/-- An automorphic form `φ` on `GSpin_6(𝔸_F)` is square-integrable modulo the full center
`Z(GSpin_6)(𝔸_F)`: it transforms by a unitary character `ω_Z` of `Z(GSpin_6)(𝔸_F)` and `‖φ‖^2` is
integrable against every nonzero finite right-`GSpin_6(𝔸_F)`-invariant Borel measure `μ` on
`Z(GSpin_6)(𝔸_F) GSpin_6(F) \ GSpin_6(𝔸_F)` (excluding continuous-spectrum Eisenstein series). -/
def IsSquareIntegrableModCenterGSpin6 (F : Type*) [Field F] [NumberField F]
    (φ : AdelicGSpin6 F → ℂ) : Prop :=
  IsAutomorphicFormGSpin6 F φ ∧
  ∃ ω_Z : fullCenterGSpin6 F →* ℂˣ,
    (∀ z, ‖(ω_Z z : ℂ)‖ = 1) ∧
    (∀ (z : fullCenterGSpin6 F) (g : AdelicGSpin6 F), φ (z.1 * g) = (ω_Z z : ℂ) * φ g) ∧
    letI : MeasurableSpace (GSpin6ModCenter F) := borel (GSpin6ModCenter F)
    ∀ (f : GSpin6ModCenter F → ℝ),
      (∀ g : AdelicGSpin6 F, f (Quotient.mk (rightCosetSetoidGSpin6 F) g) = ‖φ g‖ ^ 2) →
      ∀ (μ : Measure (GSpin6ModCenter F)),
        μ ≠ 0 → IsFiniteMeasure μ →
        SMulInvariantMeasure (AdelicGSpin6 F)ᵐᵒᵖ (GSpin6ModCenter F) μ →
        Integrable f μ

/-- Stability of a subspace of automorphic forms on `GSpin_6(𝔸_F)` under `GSpin_6(𝔸_F^f)`,
`K_∞`, and smooth 1-parameter archimedean Lie derivatives. -/
def IsStableGSpin6 (F : Type*) [Field F] [NumberField F]
    (V : Submodule ℂ (AdelicGSpin6 F → ℂ)) : Prop :=
  (∀ φ ∈ V, ∀ h, rightFinGSpin6 h φ ∈ V) ∧
  (∀ φ ∈ V, ∀ k, IsMaximalCompactGSpin6 k → rightInfGSpin6 k φ ∈ V) ∧
  (∀ φ ∈ V, ∀ γ, IsSmoothOneParamGSpin6 γ → lieDerivCurveGSpin6 γ φ ∈ V)

/-- Discrete automorphic representation of `GSpin_6(𝔸_F)` (`[HS]`, `[GT]`): irreducible
subrepresentation (`W = ⊥`) of square-integrable automorphic forms modulo the full center
`Z(GSpin_6)(𝔸_F)`, stable under the full `(𝔤_∞, K_∞) × GSpin_6(𝔸_F^f)`-action with a genuine
positive-definite invariant Hermitian sesquilinear pairing. -/
def IsDiscreteAutomorphicRepGSpin6 (F : Type*) [Field F] [NumberField F]
    (V W : Submodule ℂ (AdelicGSpin6 F → ℂ)) : Prop :=
  (∀ φ ∈ V, IsSquareIntegrableModCenterGSpin6 F φ) ∧
  IsStableGSpin6 F V ∧ IsStableGSpin6 F W ∧ W = ⊥ ∧ W < V ∧
  (∀ U : Submodule ℂ (AdelicGSpin6 F → ℂ), IsStableGSpin6 F U → W ≤ U → U ≤ V → U = W ∨ U = V) ∧
  ∃ H : V → V → ℂ,
    (∀ φ₁ φ₂ ψ, H (φ₁ + φ₂) ψ = H φ₁ ψ + H φ₂ ψ) ∧
    (∀ (c : ℂ) φ ψ, H (c • φ) ψ = c * H φ ψ) ∧
    (∀ φ ψ, φ.1 ∈ W → H φ ψ = 0) ∧
    (∀ φ, φ.1 ∉ W → 0 < (H φ φ).re ∧ (H φ φ).im = 0) ∧
    (∀ φ ψ, H ψ φ = starRingEnd ℂ (H φ ψ)) ∧
    (∀ (h : GSpin6Group (FinAdeles F)) (φ ψ : V)
       (hφ : rightFinGSpin6 h φ.1 ∈ V) (hψ : rightFinGSpin6 h ψ.1 ∈ V),
      H ⟨rightFinGSpin6 h φ.1, hφ⟩ ⟨rightFinGSpin6 h ψ.1, hψ⟩ = H φ ψ) ∧
    (∀ (k : GSpin6Group (InfAdeles F)) (_ : IsMaximalCompactGSpin6 k) (φ ψ : V)
       (hφ : rightInfGSpin6 k φ.1 ∈ V) (hψ : rightInfGSpin6 k ψ.1 ∈ V),
      H ⟨rightInfGSpin6 k φ.1, hφ⟩ ⟨rightInfGSpin6 k ψ.1, hψ⟩ = H φ ψ) ∧
    (∀ (γ : ℝ → GSpin6Group (InfAdeles F)), IsSmoothOneParamGSpin6 γ →
       ∀ (φ ψ : V) (hφ : lieDerivCurveGSpin6 γ φ.1 ∈ V) (hψ : lieDerivCurveGSpin6 γ ψ.1 ∈ V),
      H ⟨lieDerivCurveGSpin6 γ φ.1, hφ⟩ ψ + H φ ⟨lieDerivCurveGSpin6 γ ψ.1, hψ⟩ = 0)

/-! ### 4. Full Cartier–Iwasawa Spherical Hecke Operators on GSpin_6, Standard Transfer, and ∧² : GL_4 → GL_6 -/

/-- Local maximal compact subgroup `K_{G, v} = GSpin_6(𝓞_{F_v}) ≤ GSpin_6(𝔸_F^f)`. -/
def localMaximalCompactGSpin6 {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) : Set (GSpin6Group (FinAdeles F)) :=
  {h | h.1.2 ∈ localMaximalCompact v ∧
       (∀ w, w ≠ v → (h.1.1 : FinAdeles F) w = 1) ∧
       (h.1.1 : FinAdeles F) v ∈ v.adicCompletionIntegers F ∧
       ((h.1.1⁻¹ : (FinAdeles F)ˣ) : FinAdeles F) v ∈ v.adicCompletionIntegers F}

/-- `h ∈ GSpin_6(𝔸_F^f)` is supported at a single finite place `v` (equal to `1` at all `w ≠ v`). -/
def IsSupportedAtGSpin6 {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (h : GSpin6Group (FinAdeles F)) : Prop :=
  (∀ w, w ≠ v → (h.1.1 : FinAdeles F) w = 1) ∧
  (∀ w, w ≠ v → finComponent w h.1.2 = 1)

/-- `b ∈ GSpin_6(𝔸_F^f)` is upper-triangular at `v` (Borel subgroup `B(F_v) ≤ GSpin_6(F_v)`). -/
def IsUpperTriGSpin6 {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (b : GSpin6Group (FinAdeles F)) : Prop :=
  IsSupportedAtGSpin6 v b ∧
    ∀ i j : Fin 4, j < i → finComponent v b.1.2 i j = 0

/-- Additive valuation `v(x) ∈ ℤ` on `F_v` with `v(ϖ) = 1` (zero on `0`). -/
def finPlaceAddVal {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) : ℤ :=
  if h : Valued.v x = 0 then 0
  else -(Multiplicative.toAdd (WithZero.unzero h))

/-- Similitude valuation `a(b) = v(t) ∈ ℤ` of an upper-triangular `b = (t, U) ∈ B(F_v)`. -/
def gspin6ValSim {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (b : GSpin6Group (FinAdeles F)) : ℤ :=
  finPlaceAddVal v ((b.1.1 : FinAdeles F) v)

/-- Diagonal valuations `b_i(b) = v(U_{ii}) ∈ ℤ` (`i : Fin 4`) of `b = (t, U) ∈ B(F_v)`. -/
def gspin6ValDiag {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (b : GSpin6Group (FinAdeles F)) (i : Fin 4) : ℤ :=
  finPlaceAddVal v (finComponent v b.1.2 i i)

/-- Single Iwasawa-Satake summand for an upper-triangular representative `b` with valuations
`(a; b_0, b_1, b_2, b_3)` evaluated at the diagonal `GSO_6(ℂ)` parameter `(s, diag(α_0..α_3))`:
`s^a · (∏_i α_i^{b_i}) · q_v^{-(3 b_0 + b_1 - b_2 - 3 b_3)/2}`
(exact Cartier spherical Satake transform on `GSpin_6(F_v)`, where `2ρ = (0; 3, 1, -1, -3)`). -/
def gspin6IwasawaTerm (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (s : ℂˣ) (α : Fin 4 → ℂˣ)
    (a : ℤ) (b : Fin 4 → ℤ) : ℂ :=
  (s : ℂ) ^ a * (∏ i : Fin 4, (α i : ℂ) ^ (b i)) *
    ((placeNorm F v : ℂ) ^ (-((3 * b 0 + b 1 - b 2 - 3 * b 3 : ℤ) : ℂ) / 2))

/-- Double coset `K_{G,v} h K_{G,v}` in `GSpin_6(𝔸_F^f)`. -/
def heckeDoubleCosetGSpin6 {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (h : GSpin6Group (FinAdeles F)) :
    Set (GSpin6Group (FinAdeles F)) :=
  {x | ∃ κ₁ ∈ localMaximalCompactGSpin6 v, ∃ κ₂ ∈ localMaximalCompactGSpin6 v,
       x = κ₁ * h * κ₂}

/-- Complete set of left `K_{G,v}`-coset representatives for a double coset in `GSpin_6(𝔸_F^f)`. -/
def IsHeckeCosetRepsGSpin6 {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (S : Set (GSpin6Group (FinAdeles F)))
    (R : Finset (GSpin6Group (FinAdeles F))) : Prop :=
  (∀ r ∈ R, r ∈ S) ∧
    ∀ x ∈ S, ∃! r, r ∈ R ∧ r⁻¹ * x ∈ localMaximalCompactGSpin6 v

/-- `(V_G, W_G)` is unramified at `v` with diagonal `GSO_6(ℂ)` Satake parameter
`(s, diag(α_0, α_1, α_2, α_3))` (`[AsC, §2]`): for EVERY spherical double coset `K_{G,v} h K_{G,v}`
supported at `v` and every complete set `R` of left `K_{G,v}`-coset reps with Iwasawa
upper-triangular representatives `b(r) ∈ B(F_v)` (`b(r)⁻¹ r ∈ K_{G,v}`), the spherical Hecke
operator `∑_{r ∈ R} rightFinGSpin6 r` acts on every `K_{G,v}`-invariant vector in `V_G / W_G` by
the exact Cartier–Satake eigenvalue `∑_{r ∈ R} gspin6IwasawaTerm F v s α (gspin6ValSim v (b r)) (gspin6ValDiag v (b r))`.
This pins ALL 4 independent Satake invariants of `GSO_6(ℂ)` simultaneously and matches `q_v^2` on
the standard coweight `(ϖ, diag(ϖ, ϖ, 1, 1))`. -/
def SatakeAtGSpin6 (F : Type*) [Field F] [NumberField F]
    (V_G W_G : Submodule ℂ (AdelicGSpin6 F → ℂ))
    (v : HeightOneSpectrum (𝓞 F)) (s : ℂˣ) (α : Fin 4 → ℂˣ) : Prop :=
  (∃ φ ∈ V_G, φ ∉ W_G ∧ ∀ h ∈ localMaximalCompactGSpin6 v, rightFinGSpin6 h φ - φ ∈ W_G) ∧
  ∀ (h : GSpin6Group (FinAdeles F)), IsSupportedAtGSpin6 v h →
    ∀ (R : Finset (GSpin6Group (FinAdeles F))),
      IsHeckeCosetRepsGSpin6 v (heckeDoubleCosetGSpin6 v h) R →
      ∀ (b : GSpin6Group (FinAdeles F) → GSpin6Group (FinAdeles F)),
        (∀ r ∈ R, IsUpperTriGSpin6 v (b r) ∧ (b r)⁻¹ * r ∈ localMaximalCompactGSpin6 v) →
        ∀ φ ∈ V_G, (∀ κ ∈ localMaximalCompactGSpin6 v, rightFinGSpin6 κ φ - φ ∈ W_G) →
          (∑ r ∈ R, rightFinGSpin6 r φ) -
            (∑ r ∈ R, gspin6IwasawaTerm F v s α (gspin6ValSim v (b r)) (gspin6ValDiag v (b r))) • φ ∈ W_G

/-- Diagonal `GL_4(ℂ)` matrix formed from a 4-tuple of complex units `α : Fin 4 → ℂˣ`. -/
def diagGL4 (α : Fin 4 → ℂˣ) : GL (Fin 4) ℂ :=
  ⟨Matrix.diagonal (fun i => (α i : ℂ)), Matrix.diagonal (fun i => (((α i)⁻¹ : ℂˣ) : ℂ)),
    by ext i j; by_cases h : i = j <;> simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply, h],
    by ext i j; by_cases h : i = j <;> simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply, h]⟩

/-- Standard transfer from a discrete automorphic representation `(V_G, W_G)` of `GSpin_6(𝔸_F)`
to an irreducible automorphic representation `(V_6, W_6)` of `GL_6(𝔸_F)` (`[HS]`, `[GT]`, the paper §5.1):
at all finite places outside `S`, `(V_G, W_G)` is unramified with full Cartier–Satake parameter
`(s_v, α_v)` (`SatakeAtGSpin6`), and `gso6StdRep (s_v, diag(α_v))` has the exact characteristic
polynomial of the Satake parameters of `V_6 / W_6`. -/
def IsStandardTransferGSpin6ToGL6 (F : Type*) [Field F] [NumberField F]
    (V_G W_G : Submodule ℂ (AdelicGSpin6 F → ℂ))
    (V_6 W_6 : Submodule ℂ (AdelicGL F 6 → ℂ)) : Prop :=
  IsDiscreteAutomorphicRepGSpin6 F V_G W_G ∧
  IsAutomorphicRep F 6 V_6 W_6 ∧
  ∃ (S : Finset (HeightOneSpectrum (𝓞 F)))
    (sG : HeightOneSpectrum (𝓞 F) → ℂˣ)
    (αG : HeightOneSpectrum (𝓞 F) → Fin 4 → ℂˣ),
    ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      SatakeAtGSpin6 F V_G W_G v (sG v) (αG v) ∧
      ∃ (α : Fin 6 → ℂ), SatakeAt F 6 V_6 W_6 v α ∧
        Matrix.charpoly (gso6StdRep (sG v, diagGL4 (αG v))).val =
          ∏ i : Fin 6, (Polynomial.X - Polynomial.C (α i))

/-- Kim's exterior-square transfer `R = ∧² P` (`[Ki, Thm 5.3.1]`; the paper §5.1):
at all finite places outside a finite set `S`, both representations are unramified and the Satake
multiset of `R` equals `∧² P_v`. -/
def IsExtSquareTransfer (F : Type*) [Field F] [NumberField F]
    (V_6 W_6 : Submodule ℂ (AdelicGL F 6 → ℂ))
    (V_4 W_4 : Submodule ℂ (AdelicGL F 4 → ℂ)) : Prop :=
  ∃ S : Finset (HeightOneSpectrum (𝓞 F)),
    ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      (∃ β : Fin 4 → ℂ, SatakeAt F 4 V_4 W_4 v β) ∧
      ∀ (β : Fin 4 → ℂ), SatakeAt F 4 V_4 W_4 v β →
        ∃ (α : Fin 6 → ℂ), SatakeAt F 6 V_6 W_6 v α ∧
          stdSpectrum α = ext2Spectrum β

/-- `R` is a Hecke twist `η ⊗ ∧² P` of the exterior-square transfer of a representation `P` of
`GL_4(𝔸_F)` (the paper Theorem B & (5.1)). -/
def IsTwistedExtSquareTransfer (F : Type*) [Field F] [NumberField F]
    (V_6 W_6 : Submodule ℂ (AdelicGL F 6 → ℂ))
    (η : HeckeChar F)
    (V_4 W_4 : Submodule ℂ (AdelicGL F 4 → ℂ)) : Prop :=
  ∃ S : Finset (HeightOneSpectrum (𝓞 F)),
    ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      IsHeckeCharUnramifiedAt η v ∧
      (∃ β : Fin 4 → ℂ, SatakeAt F 4 V_4 W_4 v β) ∧
      ∀ (β : Fin 4 → ℂ), SatakeAt F 4 V_4 W_4 v β →
        ∃ (α : Fin 6 → ℂ), SatakeAt F 6 V_6 W_6 v α ∧
          stdSpectrum α = twistSpectrum (heckeLocalVal F η v) (ext2Spectrum β)

/-! ### 5. Concrete Compiled Examples -/

/-- Example 5.1: Concrete nontrivial element `(2, diag(2, 2, 1, 1)) ∈ GSpin_6(ℚ)` satisfying
`2^2 = 4 = det(diag(2, 2, 1, 1))`. -/
def sampleGSpin6Rat : GSpin6Group ℚ :=
  ⟨(Units.mk0 (2 : ℚ) (by norm_num),
    ⟨Matrix.diagonal ![2, 2, 1, 1], Matrix.diagonal ![2⁻¹, 2⁻¹, 1, 1],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]⟩),
   by
    ext
    change (2 : ℚ) ^ 2 = (Matrix.diagonal ![(2 : ℚ), 2, 1, 1]).det
    rw [Matrix.det_diagonal, Fin.prod_univ_four]
    norm_num⟩

/-- Example 5.2: The constant function `φ ≡ 1` on `GSpin_6(𝔸_ℚ)` is a genuine automorphic form
and generates the trivial 1-dimensional discrete automorphic representation of `GSpin_6(𝔸_ℚ)`. -/
def constOneGSpin6 : AdelicGSpin6 ℚ → ℂ := fun _ => 1

theorem constOneGSpin6_isAutomorphic : IsAutomorphicFormGSpin6 ℚ constOneGSpin6 where
  rational _ _ := rfl
  smooth _ := by
    refine ContDiffOn.congr (f := fun _ => (1 : ℂ)) (contDiffOn_const (c := (1 : ℂ))) ?_
    intro p hp
    rcases hp with ⟨hp12, hdet⟩
    rw [dite_eq_left hp12, dite_eq_left hdet]
    rfl
  locallyConstant := ⟨⊤, isOpen_univ, fun _ _ => rfl⟩
  kFinite := by
    have hle : Submodule.span ℂ {ψ | ∃ k : GSpin6Group (InfAdeles ℚ),
        IsMaximalCompactGSpin6 k ∧ ψ = rightInfGSpin6 k constOneGSpin6} ≤
        Submodule.span ℂ ({constOneGSpin6} : Set (AdelicGSpin6 ℚ → ℂ)) := by
      rw [Submodule.span_le]
      rintro ψ ⟨k, _, rfl⟩
      exact Submodule.subset_span (Set.mem_singleton _)
    have : FiniteDimensional ℂ (Submodule.span ℂ ({constOneGSpin6} : Set (AdelicGSpin6 ℚ → ℂ))) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
    exact Submodule.finiteDimensional_of_le hle
  moderate _ := ⟨1, 0, fun _ => by simp [constOneGSpin6]⟩

/-- The trivial 1-dimensional discrete automorphic representation `V = ℂ · 1`, `W = ⊥` of
`GSpin_6(𝔸_ℚ)`. -/
def trivialGSpin6Submodule : Submodule ℂ (AdelicGSpin6 ℚ → ℂ) :=
  Submodule.span ℂ ({constOneGSpin6} : Set (AdelicGSpin6 ℚ → ℂ))

theorem trivialGSpin6_isDiscreteAutomorphicRep :
    IsDiscreteAutomorphicRepGSpin6 ℚ trivialGSpin6Submodule ⊥ := by
  have hforms : ∀ φ ∈ trivialGSpin6Submodule, IsAutomorphicFormGSpin6 ℚ φ := by
    intro φ hφ
    rw [trivialGSpin6Submodule, Submodule.mem_span_singleton] at hφ
    rcases hφ with ⟨c, rfl⟩
    exact
      { rational := fun _ _ => rfl
        smooth := fun _ => by
          refine ContDiffOn.congr (f := fun _ => c) (contDiffOn_const (c := c)) ?_
          intro p hp
          rcases hp with ⟨hp12, hdet⟩
          rw [dite_eq_left hp12, dite_eq_left hdet]
          simp [constOneGSpin6]
        locallyConstant := ⟨⊤, isOpen_univ, fun _ _ => rfl⟩
        kFinite := by
          have hle : Submodule.span ℂ {ψ | ∃ k : GSpin6Group (InfAdeles ℚ),
              IsMaximalCompactGSpin6 k ∧ ψ = rightInfGSpin6 k (c • constOneGSpin6)} ≤
              Submodule.span ℂ ({c • constOneGSpin6} : Set (AdelicGSpin6 ℚ → ℂ)) := by
            rw [Submodule.span_le]
            rintro ψ ⟨k, _, rfl⟩
            exact Submodule.subset_span (Set.mem_singleton _)
          have : FiniteDimensional ℂ (Submodule.span ℂ ({c • constOneGSpin6} : Set (AdelicGSpin6 ℚ → ℂ))) :=
            FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
          exact Submodule.finiteDimensional_of_le hle
        moderate := fun _ => ⟨‖c‖, 0, fun _ => by simp [constOneGSpin6]⟩ }
  have hl2 : ∀ φ ∈ trivialGSpin6Submodule, IsSquareIntegrableModCenterGSpin6 ℚ φ := by
    intro φ hφ
    refine ⟨hforms φ hφ, 1, fun _ => by simp, ?_, ?_⟩
    · rw [trivialGSpin6Submodule, Submodule.mem_span_singleton] at hφ
      rcases hφ with ⟨c, rfl⟩
      intro z g; simp [constOneGSpin6]
    · intro f hf μ _ hfin _
      rw [trivialGSpin6Submodule, Submodule.mem_span_singleton] at hφ
      rcases hφ with ⟨c, rfl⟩
      have hfconst : f = fun _ => ‖c‖ ^ 2 := by
        funext q
        refine Quotient.inductionOn q fun g => ?_
        simpa [constOneGSpin6] using hf g
      rw [hfconst]
      exact integrable_const (‖c‖ ^ 2)
  refine ⟨hl2, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro φ hφ h
      rw [trivialGSpin6Submodule, Submodule.mem_span_singleton] at hφ ⊢
      rcases hφ with ⟨c, rfl⟩; exact ⟨c, rfl⟩
    · intro φ hφ k _
      rw [trivialGSpin6Submodule, Submodule.mem_span_singleton] at hφ ⊢
      rcases hφ with ⟨c, rfl⟩; exact ⟨c, rfl⟩
    · intro φ hφ γ _
      rw [trivialGSpin6Submodule, Submodule.mem_span_singleton] at hφ ⊢
      rcases hφ with ⟨c, rfl⟩
      refine ⟨0, ?_⟩
      ext g
      simp [lieDerivCurveGSpin6, constOneGSpin6, deriv_const]
  · refine ⟨?_, ?_, ?_⟩ <;> intro φ hφ <;> rw [Submodule.mem_bot] at hφ <;> subst hφ
    · intro h; ext g; rfl
    · intro k _; ext g; rfl
    · intro γ _; ext g; simp [lieDerivCurveGSpin6, deriv_const]
  · rw [bot_lt_iff_ne_bot]
    intro h
    have h1 : constOneGSpin6 ∈ trivialGSpin6Submodule :=
      Submodule.subset_span (Set.mem_singleton _)
    rw [h, Submodule.mem_bot] at h1
    have := congr_fun h1 1
    simp [constOneGSpin6] at this
  · intro U _ _ hUle
    by_cases hU : U = ⊥
    · exact Or.inl hU
    · right
      refine le_antisymm hUle ?_
      rw [trivialGSpin6Submodule, Submodule.span_singleton_le_iff_mem]
      obtain ⟨φ, hφU, hφ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
      have hφV := hUle hφU
      rw [trivialGSpin6Submodule, Submodule.mem_span_singleton] at hφV
      rcases hφV with ⟨c, rfl⟩
      have hc : c ≠ 0 := fun hc0 => hφ0 (by simp [hc0])
      have := U.smul_mem c⁻¹ hφU
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  · refine ⟨fun φ ψ => φ.1 1 * starRingEnd ℂ (ψ.1 1), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro φ₁ φ₂ ψ; simp [add_mul]
    · intro c φ ψ; simp [mul_assoc]
    · intro φ ψ hφ; rw [Submodule.mem_bot] at hφ; simp [hφ]
    · intro φ hφ
      have hmem : φ.1 ∈ trivialGSpin6Submodule := φ.2
      unfold trivialGSpin6Submodule at hmem
      rw [Submodule.mem_span_singleton] at hmem
      rcases hmem with ⟨c, hc⟩
      have hc0 : c ≠ 0 := fun h0 => hφ (by rw [Submodule.mem_bot, ← hc, h0, zero_smul])
      have hval : φ.1 1 = c := by
        have := congr_fun hc 1; simpa [constOneGSpin6] using this.symm
      dsimp only
      rw [hval, Complex.mul_conj]
      exact ⟨Complex.normSq_pos.mpr hc0, by simp⟩
    · intro φ ψ; simp [mul_comm]
    · intro h φ ψ _ _
      have h1 : φ.1 ∈ trivialGSpin6Submodule := φ.2
      have h2 : ψ.1 ∈ trivialGSpin6Submodule := ψ.2
      unfold trivialGSpin6Submodule at h1 h2
      rw [Submodule.mem_span_singleton] at h1 h2
      rcases h1 with ⟨c₁, hc₁⟩; rcases h2 with ⟨c₂, hc₂⟩
      have hv1 : ∀ g, φ.1 g = c₁ := fun g => by
        have := congr_fun hc₁ g; simpa [constOneGSpin6] using this.symm
      have hv2 : ∀ g, ψ.1 g = c₂ := fun g => by
        have := congr_fun hc₂ g; simpa [constOneGSpin6] using this.symm
      simp [rightFinGSpin6, hv1, hv2]
    · intro k _ φ ψ _ _
      have h1 : φ.1 ∈ trivialGSpin6Submodule := φ.2
      have h2 : ψ.1 ∈ trivialGSpin6Submodule := ψ.2
      unfold trivialGSpin6Submodule at h1 h2
      rw [Submodule.mem_span_singleton] at h1 h2
      rcases h1 with ⟨c₁, hc₁⟩; rcases h2 with ⟨c₂, hc₂⟩
      have hv1 : ∀ g, φ.1 g = c₁ := fun g => by
        have := congr_fun hc₁ g; simpa [constOneGSpin6] using this.symm
      have hv2 : ∀ g, ψ.1 g = c₂ := fun g => by
        have := congr_fun hc₂ g; simpa [constOneGSpin6] using this.symm
      simp [rightInfGSpin6, hv1, hv2]
    · intro γ _ φ ψ _ _
      have h1 : φ.1 ∈ trivialGSpin6Submodule := φ.2
      have h2 : ψ.1 ∈ trivialGSpin6Submodule := ψ.2
      unfold trivialGSpin6Submodule at h1 h2
      rw [Submodule.mem_span_singleton] at h1 h2
      rcases h1 with ⟨c₁, hc₁⟩; rcases h2 with ⟨c₂, hc₂⟩
      have hd1 : lieDerivCurveGSpin6 γ φ.1 1 = 0 := by
        have hv1 : ∀ g, φ.1 g = c₁ := fun g => by
          have := congr_fun hc₁ g; simpa [constOneGSpin6] using this.symm
        simp [lieDerivCurveGSpin6, hv1, deriv_const]
      have hd2 : lieDerivCurveGSpin6 γ ψ.1 1 = 0 := by
        have hv2 : ∀ g, ψ.1 g = c₂ := fun g => by
          have := congr_fun hc₂ g; simpa [constOneGSpin6] using this.symm
        simp [lieDerivCurveGSpin6, hv2, deriv_const]
      simp [hd1, hd2]

/-- Example 5.3 (Sanity check of Cartier–Iwasawa `SatakeAtGSpin6` normalization):
on `trivialGSpin6Submodule` at any finite place `v` of `ℚ` (with `q_v = placeNorm ℚ v > 0`),
the trivial representation has exact Satake parameter
`s = 1`, `α = (q_v^{3/2}, q_v^{1/2}, q_v^{-1/2}, q_v^{-3/2})` (every Iwasawa summand equals `1`,
so every double coset `K_{G,v} h K_{G,v}` acts with exact eigenvalue `|R|`). -/
theorem trivialGSpin6_satakeAt (v : HeightOneSpectrum (𝓞 ℚ)) (hq : 0 < placeNorm ℚ v) :
    let q : ℂ := (placeNorm ℚ v : ℂ)
    let hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
    let qhalf : ℂ := q ^ ((1 : ℂ) / 2)
    let hqh0 : qhalf ≠ 0 := by
      intro h
      have hsq : qhalf ^ 2 = q := by
        dsimp only [qhalf]
        rw [← Complex.cpow_nat_mul]
        norm_num
      rw [h, zero_pow (by decide : 2 ≠ 0)] at hsq
      exact hq0 hsq.symm
    let α : Fin 4 → ℂˣ :=
      ![Units.mk0 (qhalf ^ 3) (pow_ne_zero 3 hqh0),
        Units.mk0 qhalf hqh0,
        Units.mk0 qhalf⁻¹ (inv_ne_zero hqh0),
        Units.mk0 (qhalf ^ 3)⁻¹ (inv_ne_zero (pow_ne_zero 3 hqh0))]
    SatakeAtGSpin6 ℚ trivialGSpin6Submodule ⊥ v 1 α := by
  intro q hq0 qhalf hqh0 α
  refine ⟨⟨constOneGSpin6, Submodule.subset_span (Set.mem_singleton _), ?_, ?_⟩, ?_⟩
  · intro h
    rw [Submodule.mem_bot] at h
    have := congr_fun h 1
    simp [constOneGSpin6] at this
  · intro h _
    rw [Submodule.mem_bot]
    ext g; simp [rightFinGSpin6, constOneGSpin6]
  · intro h _ R _ b _ φ hφ _
    unfold trivialGSpin6Submodule at hφ
    rw [Submodule.mem_span_singleton] at hφ
    rcases hφ with ⟨c, rfl⟩
    rw [Submodule.mem_bot]
    have hterm : ∀ r ∈ R,
        gspin6IwasawaTerm ℚ v 1 α (gspin6ValSim v (b r)) (gspin6ValDiag v (b r)) = 1 := by
      intro r _
      unfold gspin6IwasawaTerm
      set d := gspin6ValDiag v (b r)
      have hprod : (∏ i : Fin 4, ((α i : ℂ) ^ (d i))) =
          q ^ (((3 * d 0 + d 1 - d 2 - 3 * d 3 : ℤ) : ℂ) / 2) := by
        rw [Fin.prod_univ_four]
        have h0 : ((α 0 : ℂ) ^ (d 0)) = q ^ ((3 * (d 0 : ℂ)) / 2) := by
          change (qhalf ^ 3) ^ (d 0) = _
          dsimp only [qhalf]
          rw [← Complex.cpow_nat_mul, ← Complex.cpow_int_mul]
          congr 1; ring
        have h1 : ((α 1 : ℂ) ^ (d 1)) = q ^ ((d 1 : ℂ) / 2) := by
          change qhalf ^ (d 1) = _
          dsimp only [qhalf]
          rw [← Complex.cpow_int_mul]
          congr 1; ring
        have h2 : ((α 2 : ℂ) ^ (d 2)) = q ^ (-(d 2 : ℂ) / 2) := by
          change qhalf⁻¹ ^ (d 2) = _
          dsimp only [qhalf]
          rw [inv_zpow, ← Complex.cpow_int_mul, ← Complex.cpow_neg]
          congr 1; ring
        have h3 : ((α 3 : ℂ) ^ (d 3)) = q ^ (-(3 * (d 3 : ℂ)) / 2) := by
          change (qhalf ^ 3)⁻¹ ^ (d 3) = _
          dsimp only [qhalf]
          rw [inv_zpow, ← Complex.cpow_nat_mul, ← Complex.cpow_int_mul, ← Complex.cpow_neg]
          congr 1; ring
        rw [h0, h1, h2, h3, ← Complex.cpow_add _ _ hq0, ← Complex.cpow_add _ _ hq0,
          ← Complex.cpow_add _ _ hq0]
        congr 1
        push_cast
        ring
      rw [Units.val_one, one_zpow, one_mul, hprod, ← Complex.cpow_add _ _ hq0]
      have hzero : (((3 * d 0 + d 1 - d 2 - 3 * d 3 : ℤ) : ℂ) / 2) +
          (-((3 * d 0 + d 1 - d 2 - 3 * d 3 : ℤ) : ℂ) / 2) = 0 := by ring
      rw [hzero, Complex.cpow_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    ext g
    simp [rightFinGSpin6, constOneGSpin6, Finset.sum_const, nsmul_eq_mul]

end P102_1D.GSpin6
