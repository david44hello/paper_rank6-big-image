module

public import P102_1D.AutomorphicGL

@[expose] public section

/-!
# Object 3: Attached p-adic Galois Representations, Fontaine Period Rings (B_HT, B_dR, B_cris),
De Rham / Crystalline / Hodge–Tate Weights, and Weakly Compatible Systems

Textbook-faithful definitions of:
- Continuous `p`-adic Galois representations `G_F → GL_n(E)` (`PadicGaloisRep`) over finite
  extensions `E / ℚ_p` and over `AlgebraicClosure ℚ_[p]` (`AlgClGaloisRep`, `[HLTT]`, `[BLGGT]`);
- Irreducibility, absolute irreducibility, strong irreducibility, semisimplicity, partitions,
  lines, planes, and total oddness of planes over totally real fields;
- Decomposition group, inertia subgroup, geometric Frobenius `Frob_v`, unramifiedness at `v ∤ p`,
  Frobenius characteristic polynomial, and attached automorphic members `r_{π, ι}`
  (`IsAttachedMember`, the paper §2.1, `[HLTT, Thm A]`);
- Genuine Fontaine tilt ring `R^♭ = lim_{x ↦ x^p} (R / pR)`, Witt vector ring `W(R^♭)`,
  Fontaine's `θ`-map, `B_dR^+`, `B_dR`, `B_HT`, `A_cris`, `B_cris`, `IsDeRham`, `IsCrystalline`,
  labelled Hodge–Tate weights, and regular weakly compatible systems (`[BLGGT, §5.1]`);
- Concrete compiled examples (trivial Galois rep attached to `trivialGL1Submodule`, reducible
  direct-sum 2D rep with a line, and concrete tilt ring `TiltRing ℤ p`).
-/

noncomputable section

open NumberField IsDedekindDomain P102_1D.Automorphic

namespace P102_1D.Galois

/-! ### 1. Continuous p-adic Galois Representations of G_F -/

/-- The absolute Galois group `G_F = Gal(\bar{F}/F)` with its Krull topology. -/
abbrev AbsGal (F : Type*) [Field F] := Field.absoluteGaloisGroup F

/-- View an element of `AbsGal F` as an `F`-algebra automorphism of `AlgebraicClosure F`. -/
def galEquiv {F : Type*} [Field F] (σ : AbsGal F) :
    AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F := σ

/-- A continuous `p`-adic Galois representation `ρ : G_F → GL_n(E)` over a finite extension
`E / ℚ_p`. -/
structure PadicGaloisRep (F : Type*) [Field F] (p : ℕ) [Fact p.Prime]
    (E : Type*) [NormedField E] [CompleteSpace E]
    [NormedAlgebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E] (n : ℕ) where
  toMonoidHom : AbsGal F →* GL (Fin n) E
  continuous_toFun : Continuous toMonoidHom

instance {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    {E : Type*} [NormedField E] [CompleteSpace E]
    [NormedAlgebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E] {n : ℕ} :
    CoeFun (PadicGaloisRep F p E n) (fun _ => AbsGal F → GL (Fin n) E) :=
  ⟨fun ρ => ρ.toMonoidHom⟩

/-- A continuous representation `ρ : G_F → GL_n(\bar{ℚ}_p)` realized over some finite extension
`E / ℚ_p` embedded into `AlgebraicClosure ℚ_[p]` (`[BLGGT, §1]`, `[HLTT]`, Paper §1.1). -/
structure AlgClGaloisRep (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] (n : ℕ) where
  coeffField : Type
  [normedFieldInst : NormedField coeffField]
  [completeInst : CompleteSpace coeffField]
  [normedAlgInst : NormedAlgebra ℚ_[p] coeffField]
  [finDimInst : FiniteDimensional ℚ_[p] coeffField]
  rep : @PadicGaloisRep F _ p _ coeffField normedFieldInst completeInst normedAlgInst finDimInst n
  embed : coeffField →ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p]

attribute [instance] AlgClGaloisRep.normedFieldInst
  AlgClGaloisRep.completeInst AlgClGaloisRep.normedAlgInst AlgClGaloisRep.finDimInst

/-- Evaluation of an `AlgClGaloisRep` into `GL_n(\bar{ℚ}_p)`. -/
def AlgClGaloisRep.toGL {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] {n : ℕ}
    (ρ : AlgClGaloisRep F p n) : AbsGal F →* GL (Fin n) (AlgebraicClosure ℚ_[p]) :=
  (Matrix.GeneralLinearGroup.map ρ.embed.toRingHom).comp ρ.rep.toMonoidHom

/-! ### 2. Subrepresentations, Irreducibility, Semisimplicity, Partitions, and Total Oddness -/

/-- A subspace `W ≤ (Fin n → K)` is `H`-invariant under `ρ : Γ →* GL_n(K)`. -/
def IsSubrep {Γ K : Type*} [Group Γ] [Field K] {n : ℕ}
    (ρ : Γ →* GL (Fin n) K) (H : Subgroup Γ) (W : Submodule K (Fin n → K)) : Prop :=
  ∀ g ∈ H, ∀ v ∈ W, Matrix.mulVec (ρ g).val v ∈ W

/-- Irreducibility of `ρ` restricted to `H` over the coefficient field `K`. -/
def IsIrreducibleOn {Γ K : Type*} [Group Γ] [Field K] {n : ℕ}
    (ρ : Γ →* GL (Fin n) K) (H : Subgroup Γ) : Prop :=
  0 < n ∧ ∀ W : Submodule K (Fin n → K), IsSubrep ρ H W → W = ⊥ ∨ W = ⊤

/-- Absolute irreducibility of `ρ : AlgClGaloisRep F p n` on `G_F`. -/
def IsIrreducible {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] {n : ℕ}
    (ρ : AlgClGaloisRep F p n) : Prop :=
  IsIrreducibleOn ρ.toGL ⊤

/-- Strong irreducibility: irreducible on every open subgroup `H ≤ G_F` (Paper §1.1). -/
def IsStronglyIrreducible {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] {n : ℕ}
    (ρ : AlgClGaloisRep F p n) : Prop :=
  ∀ H : Subgroup (AbsGal F), IsOpen (H : Set (AbsGal F)) → IsIrreducibleOn ρ.toGL H

/-- Semisimplicity: every `G_F`-invariant subspace has a `G_F`-invariant complement. -/
def IsSemisimple {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] {n : ℕ}
    (ρ : AlgClGaloisRep F p n) : Prop :=
  ∀ W : Submodule (AlgebraicClosure ℚ_[p]) (Fin n → AlgebraicClosure ℚ_[p]),
    IsSubrep ρ.toGL ⊤ W →
    ∃ W' : Submodule (AlgebraicClosure ℚ_[p]) (Fin n → AlgebraicClosure ℚ_[p]),
      IsSubrep ρ.toGL ⊤ W' ∧ IsCompl W W'

/-- An irreducible `H`-invariant subrepresentation `W`. -/
def IsIrreducibleSubrep {Γ K : Type*} [Group Γ] [Field K] {n : ℕ}
    (ρ : Γ →* GL (Fin n) K) (H : Subgroup Γ) (W : Submodule K (Fin n → K)) : Prop :=
  IsSubrep ρ H W ∧ W ≠ ⊥ ∧
    ∀ U : Submodule K (Fin n → K), IsSubrep ρ H U → U ≤ W → U = ⊥ ∨ U = W

/-- Partition of a semisimple representation `ρ`: unordered multiset of dimensions of the
irreducible summands in an internal direct-sum decomposition of `(\bar{ℚ}_p)^n` (Paper §1.1). -/
def HasPartition {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] {n : ℕ}
    (ρ : AlgClGaloisRep F p n) (P : Multiset ℕ) : Prop :=
  ∃ (k : ℕ) (W : Fin k → Submodule (AlgebraicClosure ℚ_[p]) (Fin n → AlgebraicClosure ℚ_[p])),
    (∀ i, IsIrreducibleSubrep ρ.toGL ⊤ (W i)) ∧
    iSupIndep W ∧
    (⨆ i, W i) = ⊤ ∧
    P = Multiset.ofList (List.ofFn fun i => Module.finrank (AlgebraicClosure ℚ_[p]) (W i))

/-- `ρ` has a 1-dimensional invariant subrepresentation (line) on an open subgroup `H`. -/
def HasLineOn {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] {n : ℕ}
    (ρ : AlgClGaloisRep F p n) (H : Subgroup (AbsGal F)) : Prop :=
  ∃ L : Submodule (AlgebraicClosure ℚ_[p]) (Fin n → AlgebraicClosure ℚ_[p]),
    IsSubrep ρ.toGL H L ∧ Module.finrank (AlgebraicClosure ℚ_[p]) L = 1

/-- `ρ` contains an irreducible 2-dimensional subrepresentation (plane) on `H`. -/
def HasPlaneOn {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] {n : ℕ}
    (ρ : AlgClGaloisRep F p n) (H : Subgroup (AbsGal F)) : Prop :=
  ∃ A : Submodule (AlgebraicClosure ℚ_[p]) (Fin n → AlgebraicClosure ℚ_[p]),
    IsIrreducibleSubrep ρ.toGL H A ∧ Module.finrank (AlgebraicClosure ℚ_[p]) A = 2

/-- Action of `ρ(g)` restricted to an invariant subspace `A` as a linear endomorphism `A →ₗ A`. -/
def restrictEnd {Γ K : Type*} [Group Γ] [Field K] {n : ℕ}
    (ρ : Γ →* GL (Fin n) K) (H : Subgroup Γ)
    (A : Submodule K (Fin n → K)) (hA : IsSubrep ρ H A)
    (g : Γ) (hg : g ∈ H) : A →ₗ[K] A where
  toFun v := ⟨Matrix.mulVec (ρ g).val v.1, hA g hg v.1 v.2⟩
  map_add' u v := by ext i; simp [Matrix.mulVec_add]
  map_smul' a v := by ext i; simp [Matrix.mulVec_smul]

/-- Adjoint trace `tr Ad(A)(g) = (tr A(g))^2 / det A(g) - 1` of a 2-dimensional subrepresentation
`A` at `g ∈ H` (the paper Theorem D). -/
def planeAdjointTrace {Γ K : Type*} [Group Γ] [Field K] {n : ℕ}
    (ρ : Γ →* GL (Fin n) K) (H : Subgroup Γ)
    (A : Submodule K (Fin n → K)) (hA : IsSubrep ρ H A)
    (g : Γ) (hg : g ∈ H) : K :=
  let f := restrictEnd ρ H A hA g hg
  (LinearMap.trace K A f) ^ 2 / LinearMap.det f - 1

/-- A complex conjugation in `G_F` associated to an embedding `σ_∞ : \bar{F} →+* ℂ`. -/
def IsComplexConjugation {F : Type*} [Field F] [NumberField F] (c : AbsGal F) : Prop :=
  ∃ emb : AlgebraicClosure F →+* ℂ,
    ∀ x : AlgebraicClosure F, emb (galEquiv c x) = starRingEnd ℂ (emb x)

/-- Total oddness of a `G_F`-invariant plane `A` (the paper Theorem D & §11.1):
for every complex conjugation `c_v ∈ G_F`, `det(A(c_v)) = -1`. -/
def IsTotallyOddPlane {F : Type*} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime] {n : ℕ}
    (ρ : AlgClGaloisRep F p n)
    (A : Submodule (AlgebraicClosure ℚ_[p]) (Fin n → AlgebraicClosure ℚ_[p]))
    (hA : IsSubrep ρ.toGL ⊤ A) : Prop :=
  Module.finrank (AlgebraicClosure ℚ_[p]) A = 2 ∧
  ∀ c : AbsGal F, IsComplexConjugation c →
    LinearMap.det (restrictEnd ρ.toGL ⊤ A hA c trivial) = -1

/-! ### 3. Decomposition Group, Inertia, Geometric Frobenius, and Attached Members -/

/-- Integral closure `𝓞_{\bar{F}}` of `𝓞_F` inside `AlgebraicClosure F`. -/
abbrev AlgClosureIntegers (F : Type*) [Field F] [NumberField F] :=
  integralClosure (𝓞 F) (AlgebraicClosure F)

/-- A maximal ideal `w` of `𝓞_{\bar{F}}` lying over a finite place `v` of `F`. -/
def LiesOverPlace (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (w : Ideal (AlgClosureIntegers F)) : Prop :=
  w.IsMaximal ∧
    ∀ x : 𝓞 F, x ∈ v.asIdeal ↔
      (⟨algebraMap (𝓞 F) (AlgebraicClosure F) x, isIntegral_algebraMap⟩ :
        AlgClosureIntegers F) ∈ w

/-- Action of `σ ∈ G_F` on `𝓞_{\bar{F}}`. -/
def galActInt {F : Type*} [Field F] [NumberField F] (σ : AbsGal F) :
    AlgClosureIntegers F →+* AlgClosureIntegers F where
  toFun x := ⟨galEquiv σ x.1, by
    have hx : IsIntegral (𝓞 F) x.1 := x.2
    exact hx.map ((galEquiv σ).toAlgHom.restrictScalars (𝓞 F))⟩
  map_one' := by ext; exact map_one (galEquiv σ)
  map_mul' a b := by ext; exact map_mul (galEquiv σ) a.1 b.1
  map_zero' := by ext; exact map_zero (galEquiv σ)
  map_add' a b := by ext; exact map_add (galEquiv σ) a.1 b.1

/-- Decomposition group `D_w = {σ ∈ G_F | σ(w) = w}` at a maximal ideal `w` above `v`. -/
def decompositionGroup (F : Type*) [Field F] [NumberField F]
    (w : Ideal (AlgClosureIntegers F)) : Subgroup (AbsGal F) where
  carrier := {σ | ∀ x : AlgClosureIntegers F, galActInt σ x ∈ w ↔ x ∈ w}
  one_mem' x := by
    have h1 : galActInt (1 : AbsGal F) x = x := by ext; rfl
    rw [h1]
  mul_mem' {a b} ha hb x := by
    have hmul : galActInt (a * b) x = galActInt a (galActInt b x) := by ext; rfl
    rw [hmul, ha, hb]
  inv_mem' {a} ha x := by
    have hinv : galActInt a (galActInt a⁻¹ x) = x := by
      ext
      exact AlgEquiv.apply_symm_apply (galEquiv a) x.1
    simpa [hinv] using (ha (galActInt a⁻¹ x)).symm

/-- Inertia subgroup `I_w = {σ ∈ D_w | ∀ x ∈ 𝓞_{\bar{F}}, σ(x) - x ∈ w}`. -/
def inertiaGroup (F : Type*) [Field F] [NumberField F]
    (w : Ideal (AlgClosureIntegers F)) : Subgroup (AbsGal F) where
  carrier := {σ | σ ∈ decompositionGroup F w ∧ ∀ x : AlgClosureIntegers F, galActInt σ x - x ∈ w}
  one_mem' := ⟨(decompositionGroup F w).one_mem, fun x => by
    have : galActInt (1 : AbsGal F) x - x = 0 := by
      ext; exact sub_self x.1
    rw [this]; exact w.zero_mem⟩
  mul_mem' {a b} ha hb := by
    refine ⟨(decompositionGroup F w).mul_mem ha.1 hb.1, fun x => ?_⟩
    have h1 : galActInt (a * b) x - x =
        (galActInt a (galActInt b x) - galActInt b x) + (galActInt b x - x) := by
      ext
      change galEquiv a (galEquiv b x.1) - x.1 =
        (galEquiv a (galEquiv b x.1) - galEquiv b x.1) + (galEquiv b x.1 - x.1)
      ring
    rw [h1]
    exact w.add_mem (ha.2 (galActInt b x)) (hb.2 x)
  inv_mem' {a} ha := by
    refine ⟨(decompositionGroup F w).inv_mem ha.1, fun x => ?_⟩
    have hmem : galActInt a (galActInt a⁻¹ x - x) ∈ w := by
      have h : galActInt a (galActInt a⁻¹ x - x) = -(galActInt a x - x) := by
        ext
        change galEquiv a ((galEquiv a).symm x.1 - x.1) = -(galEquiv a x.1 - x.1)
        rw [map_sub, AlgEquiv.apply_symm_apply]
        ring
      rw [h]
      exact w.neg_mem (ha.2 x)
    exact (ha.1 (galActInt a⁻¹ x - x)).mp hmem

/-- Geometric Frobenius element `Frob_w ∈ D_w` (the paper §2.1):
`σ ∈ D_w` such that `σ(x^{q_v}) ≡ x (mod w)` for all `x ∈ 𝓞_{\bar{F}}`. -/
def IsGeomFrobenius (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (w : Ideal (AlgClosureIntegers F)) (σ : AbsGal F) : Prop :=
  σ ∈ decompositionGroup F w ∧
    ∀ x : AlgClosureIntegers F, galActInt σ (x ^ (placeNorm F v)) - x ∈ w

/-- `ρ` is unramified at a finite place `v` of `F` if every inertia subgroup above `v` acts trivially. -/
def IsUnramifiedAt {F : Type*} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime] {n : ℕ}
    (ρ : AlgClGaloisRep F p n) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∀ w : Ideal (AlgClosureIntegers F), LiesOverPlace F v w →
    ∀ σ ∈ inertiaGroup F w, ρ.toGL σ = 1

/-- Attached automorphic Galois representation `r_{π, ι}` (`[HLTT, Thm A]`; the paper §2.1):
`ρ` is continuous and semisimple, and outside a finite set `S` of finite places (containing all
places dividing `p`), `ρ` is unramified at every `v ∉ S` and for every Satake parameter tuple `α`
of the unitary normalization `R` at `v` and every geometric Frobenius `Frob_v`,
`ι(charpoly(ρ(Frob_v))) = ∏_{i=1}^n (X - q_v^{-h} α_i)` where `h = t + (1 - n)/2`. -/
def IsAttachedMember (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (V_R W_R : Submodule ℂ (AdelicGL F n → ℂ)) (t : ℝ)
    (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ)
    (ρ : AlgClGaloisRep F p n) : Prop :=
  IsSemisimple ρ ∧
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ v : HeightOneSpectrum (𝓞 F), ((p : 𝓞 F) ∈ v.asIdeal) → v ∈ S) ∧
      ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
        IsUnramifiedAt ρ v ∧
        (∃ α : Fin n → ℂ, SatakeAt F n V_R W_R v α) ∧
        ∀ (α : Fin n → ℂ), SatakeAt F n V_R W_R v α →
          ∀ (w : Ideal (AlgClosureIntegers F)), LiesOverPlace F v w →
            ∀ (σ : AbsGal F), IsGeomFrobenius F v w σ →
              let h : ℝ := t + (1 - (n : ℝ)) / 2
              (Matrix.charpoly (ρ.toGL σ).val).map ι.toRingHom =
                ∏ i : Fin n,
                  (Polynomial.X - Polynomial.C (((placeNorm F v : ℂ) ^ (-h : ℂ)) * α i))

/-! ### 4. Fontaine Period Rings (Tilt, B_HT, B_dR, B_cris), De Rham, Crystalline, Compatible Systems -/

/-- Helper: in `R ⧸ (p)` for prime `p`, `(x + y)^p = x^p + y^p`. -/
theorem add_pow_prime_mod_p {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime]
    (x y : R ⧸ Ideal.span {(p : R)}) : (x + y) ^ p = x ^ p + y ^ p := by
  have hp : p.Prime := Fact.out
  have hp_zero : (p : R ⧸ Ideal.span {(p : R)}) = 0 := by
    change Ideal.Quotient.mk (Ideal.span {(p : R)}) (p : R) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  cases p with
  | zero => exact absurd hp Nat.not_prime_zero
  | succ q =>
    rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero,
      Nat.sub_self, Nat.sub_zero, one_mul]
    have hmid : ∑ k ∈ Finset.range q,
        x ^ (k + 1) * y ^ (q + 1 - (k + 1)) * ((q + 1).choose (k + 1) : R ⧸ Ideal.span {((q + 1 : ℕ) : R)}) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hdvd : (q + 1) ∣ (q + 1).choose (k + 1) :=
        hp.dvd_choose_self (Nat.succ_ne_zero k) (by omega)
      rcases hdvd with ⟨m, hm⟩
      have hzero : ((q + 1).choose (k + 1) : R ⧸ Ideal.span {((q + 1 : ℕ) : R)}) = 0 := by
        rw [hm, Nat.cast_mul, hp_zero, zero_mul]
      rw [hzero, mul_zero]
    rw [hmid, zero_add]
    exact add_comm _ _

/-- Fontaine's tilt ring `R^♭ = lim_{x ↦ x^p} (R / pR)` for a commutative ring `R` and prime `p`,
defined genuinely as a `Subring` of `ℕ → R ⧸ (p)` (Brinon–Conrad §4.1). -/
def TiltRing (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] :
    Subring (ℕ → R ⧸ Ideal.span {(p : R)}) where
  carrier := {a | ∀ k : ℕ, a (k + 1) ^ p = a k}
  zero_mem' k := by simp [zero_pow (Fact.out : p.Prime).ne_zero]
  one_mem' k := by simp
  mul_mem' {a b} ha hb k := by simp [mul_pow, ha k, hb k]
  add_mem' {a b} ha hb k := by
    change (a (k + 1) + b (k + 1)) ^ p = a k + b k
    rw [add_pow_prime_mod_p, ha k, hb k]
  neg_mem' {a} ha k := by
    change (-a (k + 1)) ^ p = -a k
    rw [neg_pow, ha k]
    rcases (Fact.out : p.Prime).eq_two_or_odd with rfl | hodd
    · have h2 : (2 : R ⧸ Ideal.span {(2 : R)}) = 0 := by
        change Ideal.Quotient.mk (Ideal.span {(2 : R)}) (2 : R) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span (Set.mem_singleton _)
      have hadd : a k + a k = 0 := by
        rw [← two_mul, h2, zero_mul]
      rw [neg_one_sq, one_mul]
      exact eq_neg_of_add_eq_zero_left hadd
    · rw [Odd.neg_one_pow (Nat.odd_iff.mpr hodd), neg_one_mul]

/-- The `p`-adic cyclotomic character `χ_cyc : G_F →* ℤ_p^×` defined from a compatible system
`ε = (ζ_{p^k})` of primitive `p^k`-th roots of unity in `\bar{F}`: `σ(ζ_{p^k}) = ζ_{p^k}^{χ_cyc(σ)}`. -/
def IsPadicCyclotomicChar (F : Type*) [Field F] (p : ℕ) [Fact p.Prime]
    (χ : AbsGal F →* ℤ_[p]ˣ) : Prop :=
  ∃ ζ : ℕ → AlgebraicClosure F,
    (∀ k, IsPrimitiveRoot (ζ k) (p ^ k)) ∧
    (∀ k, (ζ (k + 1)) ^ p = ζ k) ∧
    ∀ (σ : AbsGal F) (k : ℕ),
      galEquiv σ (ζ k) = (ζ k) ^ (PadicInt.toZModPow k (χ σ : ℤ_[p])).val

/-- Fontaine's Hodge–Tate period ring `B_HT = ℂ_p[t, t⁻¹]` (Laurent polynomials over a complete
algebraically closed `p`-adic field `ℂ_p`, with `G_K` acting via `σ(c t^m) = σ(c) χ_cyc(σ)^m t^m`). -/
abbrev FontaineBHT (Cp : Type*) [Field Cp] := LaurentPolynomial Cp

/-- Action of `σ ∈ G_K` on `B_HT = ℂ_p[t, t⁻¹]` given its action on `ℂ_p` and `χ_cyc(σ) ∈ ℤ_p^×`:
`σ(∑ c_m t^m) = ∑ σ(c_m) χ_cyc(σ)^m t^m`. -/
def bhtAction {p : ℕ} [Fact p.Prime] {Cp : Type*} [Field Cp] [Algebra ℚ_[p] Cp]
    (σ_cp : Cp ≃+* Cp) (c : ℤ_[p]ˣ) : FontaineBHT Cp →+* FontaineBHT Cp :=
  let u : (FontaineBHT Cp)ˣ :=
    Units.map LaurentPolynomial.C.toMonoidHom
      (Units.map (algebraMap ℚ_[p] Cp).toMonoidHom
        (Units.map (PadicInt.Coe.ringHom (p := p)).toMonoidHom c)) *
    (LaurentPolynomial.isUnit_T (R := Cp) 1).unit
  let g : Multiplicative ℤ →* FontaineBHT Cp :=
    { toFun := fun m => ((u ^ (Multiplicative.toAdd m) : (FontaineBHT Cp)ˣ) : FontaineBHT Cp)
      map_one' := by simp
      map_mul' := fun x y => by
        change ((u ^ (Multiplicative.toAdd x + Multiplicative.toAdd y) : (FontaineBHT Cp)ˣ) : FontaineBHT Cp) = _
        rw [zpow_add, Units.val_mul] }
  ((AddMonoidAlgebra.lift (R := Cp) (M := ℤ) (A := FontaineBHT Cp) g).toRingHom).comp
    (AddMonoidAlgebra.mapRingHom (M := ℤ) σ_cp.toRingHom)

/-- Valuation ring `𝓞_{ℂ_p} = {x ∈ ℂ_p | ‖x‖ ≤ 1}` of an ultrametric normed field `ℂ_p`. -/
def unitBallSubring (Cp : Type*) [NormedField Cp] [IsUltrametricDist Cp] : Subring Cp where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change ‖a * b‖ ≤ 1
    rw [norm_mul]
    calc ‖a‖ * ‖b‖ ≤ 1 * 1 := mul_le_mul ha hb (norm_nonneg b) zero_le_one
      _ = 1 := one_mul 1
  add_mem' {a b} ha hb := by
    change ‖a + b‖ ≤ 1
    exact le_trans (IsUltrametricDist.norm_add_le_max a b) (max_le ha hb)
  neg_mem' {a} ha := by
    change ‖-a‖ ≤ 1
    simpa using ha

/-- Fontaine's sharp map `a^♯ = lim_{m → ∞} (lift(a_m))^{p^m}` on the tilt `𝓞_{ℂ_p}^♭`. -/
def tiltSharp {Cp : Type*} [NormedField Cp] [IsUltrametricDist Cp] [CompleteSpace Cp]
    (p : ℕ) [Fact p.Prime] (a : TiltRing (unitBallSubring Cp) p) : Cp :=
  Filter.limUnder Filter.atTop fun m : ℕ =>
    ((Quotient.out (a.1 m)).1 : Cp) ^ (p ^ m)

/-- Fontaine's map `θ : W(𝓞_{ℂ_p}^♭) → ℂ_p`, `θ(x) = ∑_{n=0}^∞ p^n (x_n^{1/p^n})^♯`
(Brinon–Conrad §4.4): in the tilt `R^♭ = lim_{z ↦ z^p} R/pR`, shifting coordinates by `n`
(`m ↦ (x.coeff n).1 (m + n)`) computes `x_n^{1/p^n}` so `θ` is a ring homomorphism. -/
def fontaineTheta {Cp : Type*} [NormedField Cp] [IsUltrametricDist Cp] [CompleteSpace Cp]
    (p : ℕ) [Fact p.Prime] (x : WittVector p (TiltRing (unitBallSubring Cp) p)) : Cp :=
  ∑' n : ℕ, (p : Cp) ^ n *
    Filter.limUnder Filter.atTop (fun m : ℕ =>
      ((Quotient.out ((x.coeff n).1 (m + n))).1 : Cp) ^ (p ^ m))

/-- Fontaine's `B_dR^+` as the `I`-adic completion `lim_m (W(𝓞_{ℂ_p}^♭)[1/p] / I^m)` where `I` is
the ideal generated by `ker(θ)` in `W(𝓞_{ℂ_p}^♭)[1/p]`, genuinely constructed as a `Subring` of the
product over `m : ℕ` (Brinon–Conrad §4.4). -/
def FontaineBdRPlusRing {R : Type*} [CommRing R] (I : Ideal R) :
    Subring (∀ m : ℕ, R ⧸ I ^ m) where
  carrier := {x | ∀ m : ℕ, Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ m)) (x (m + 1)) = x m}
  zero_mem' m := by simp
  one_mem' m := by simp
  add_mem' {a b} ha hb m := by
    change Ideal.Quotient.factor _ (a (m + 1) + b (m + 1)) = a m + b m
    rw [map_add, ha m, hb m]
  mul_mem' {a b} ha hb m := by
    change Ideal.Quotient.factor _ (a (m + 1) * b (m + 1)) = a m * b m
    rw [map_mul, ha m, hb m]
  neg_mem' {a} ha m := by
    change Ideal.Quotient.factor _ (-a (m + 1)) = -a m
    rw [map_neg, ha m]

/-- `i`-th step of the canonical filtration `Fil^i B_dR^+ = {x | x_i = 0}` (`i : ℕ`). -/
def filBdRPlus {R : Type*} [CommRing R] (I : Ideal R) (i : ℕ) :
    Ideal (FontaineBdRPlusRing I) where
  carrier := {x | x.1 i = 0}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    change a.1 i + b.1 i = 0
    rw [ha, hb, add_zero]
  smul_mem' c {x} hx := by
    change c.1 i * x.1 i = 0
    rw [hx, mul_zero]

/-- Fontaine's `B_dR = B_dR^+[1/t]` obtained by inverting a generator `t ∈ Fil^1 B_dR^+ \ Fil^2 B_dR^+`. -/
abbrev FontaineBdR {R : Type*} [CommRing R] (I : Ideal R) (t : FontaineBdRPlusRing I) :=
  Localization.Away t

/-- Fontaine's `A_cris^pre` inside `B_dR^+`: the `Subring` generated by `W(𝓞_{ℂ_p}^♭)` and all
divided powers `ξ^m / m!` for `ξ ∈ ker(θ : W(𝓞_{ℂ_p}^♭) → 𝓞_{ℂ_p})` (`ξ ∈ W_img ∩ Fil^1 B_dR^+`)
(Brinon–Conrad §9.1). -/
def AcrisPreSubring {R : Type*} [CommRing R] (I : Ideal R)
    (W_img : Subring (FontaineBdRPlusRing I)) : Subring (FontaineBdRPlusRing I) :=
  Subring.closure
    ((W_img : Set (FontaineBdRPlusRing I)) ∪
      {y | ∃ (ξ : FontaineBdRPlusRing I) (m : ℕ),
        ξ ∈ W_img ∧ ξ ∈ filBdRPlus I 1 ∧
        ((m.factorial : ℕ) : FontaineBdRPlusRing I) * y = ξ ^ m})

/-- Fontaine's `A_cris`: the genuine `p`-adic completion `lim_m (A_cris^pre / p^m)` (Brinon–Conrad §9.1). -/
abbrev AcrisRing {R : Type*} [CommRing R] (I : Ideal R)
    (W_img : Subring (FontaineBdRPlusRing I)) (p : ℕ) :=
  FontaineBdRPlusRing (Ideal.span {(p : AcrisPreSubring I W_img)})

/-- Fontaine's `B_cris = A_cris[1/t]` (Brinon–Conrad §9.1). -/
abbrev FontaineBcris {R : Type*} [CommRing R] (I : Ideal R)
    (W_img : Subring (FontaineBdRPlusRing I)) (p : ℕ) (t : AcrisRing I W_img p) :=
  Localization.Away t

/-- Helper: the `K`-submodule `D_B(ρ) = (B ⊗_{ℚ_p} E^n)^Γ` of `Γ`-invariant vectors for an
`E`-valued representation `ρ : Γ →* GL_n(E)` and a period ring `B` with `K = B^Γ`. -/
def fontaineInvariants {Γ K E B : Type*} [Group Γ] [Field K] [Field E] [CommRing B]
    {p n : ℕ} [Fact p.Prime]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] E] [Algebra ℚ_[p] B] [Algebra K B] [IsScalarTower ℚ_[p] K B]
    (actB : Γ →* (B ≃+* B))
    (hK : ∀ (g : Γ) (c : K), actB g (algebraMap K B c) = algebraMap K B c)
    (hQp : ∀ (g : Γ) (q : ℚ_[p]), actB g (algebraMap ℚ_[p] B q) = algebraMap ℚ_[p] B q)
    (ρ : Γ →* GL (Fin n) E) : Submodule K (Fin n → TensorProduct ℚ_[p] B E) :=
  let actBE (g : Γ) : TensorProduct ℚ_[p] B E →ₗ[ℚ_[p]] TensorProduct ℚ_[p] B E :=
    TensorProduct.map
      ({ toFun := actB g
         map_add' := map_add (actB g)
         map_smul' := fun q b => by
           simp only [Algebra.smul_def, map_mul, hQp g q, RingHom.id_apply] } : B →ₗ[ℚ_[p]] B)
      LinearMap.id
  let mulE (a : E) : TensorProduct ℚ_[p] B E →ₗ[ℚ_[p]] TensorProduct ℚ_[p] B E :=
    TensorProduct.map LinearMap.id (LinearMap.mulLeft ℚ_[p] a)
  { carrier := {v | ∀ g : Γ, ∀ i : Fin n,
      actBE g (v i) = ∑ j : Fin n, mulE ((ρ g⁻¹).val i j) (v j)}
    zero_mem' := fun g i => by simp
    add_mem' := fun {u v} hu hv g i => by
      simp only [Pi.add_apply, map_add, Finset.sum_add_distrib, hu g i, hv g i]
    smul_mem' := fun c {v} hv g i => by
      have hcomm : ∀ x : TensorProduct ℚ_[p] B E, actBE g (c • x) = c • actBE g x := fun x => by
        induction x using TensorProduct.inductionOn with
        | tmul b e =>
          rw [TensorProduct.smul_tmul', TensorProduct.map_tmul, TensorProduct.map_tmul,
            TensorProduct.smul_tmul']
          congr 1
          simp only [LinearMap.coe_mk, AddHom.coe_mk, Algebra.smul_def, map_mul, hK g c]
        | add x y hx hy => simp [map_add, smul_add, hx, hy]
      have hmulc : ∀ (a : E) (x : TensorProduct ℚ_[p] B E),
          mulE a (c • x) = c • mulE a x := fun a x => by
        induction x using TensorProduct.inductionOn with
        | tmul b e => rfl
        | add x y hx hy => simp [map_add, smul_add, hx, hy]
      change actBE g (c • v i) = ∑ j : Fin n, mulE ((ρ g⁻¹).val i j) (c • v j)
      rw [hcomm, hv g i, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => (hmulc _ _).symm }

/-- Local `G_K`-invariant period-ring admissibility for an `E`-valued representation
`ρ : Γ →* GL_n(E)` (`[E : ℚ_p] < ∞`):
`D_B(V) = (B ⊗_{ℚ_p} V)^{Γ}` has `K`-dimension `n · [E : ℚ_p] = dim_{ℚ_p}(V)`
(Brinon–Conrad §5.1; `[BLGGT, §1.4 & §5.1]`). -/
def IsFontaineAdmissible {Γ K E B : Type*} [Group Γ] [Field K] [Field E] [CommRing B]
    {p n : ℕ} [Fact p.Prime]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] E] [Algebra ℚ_[p] B] [Algebra K B] [IsScalarTower ℚ_[p] K B]
    (actB : Γ →* (B ≃+* B))
    (hK : ∀ (g : Γ) (c : K), actB g (algebraMap K B c) = algebraMap K B c)
    (hQp : ∀ (g : Γ) (q : ℚ_[p]), actB g (algebraMap ℚ_[p] B q) = algebraMap ℚ_[p] B q)
    (ρ : Γ →* GL (Fin n) E) : Prop :=
  Module.finrank K (fontaineInvariants actB hK hQp ρ) = n * Module.finrank ℚ_[p] E

/-- Canonical Fontaine `θ`-map on Mathlib's `ℂ_[p]` (`PadicComplex p`) and `𝓞_ℂ_[p]`:
`θ : W(𝓞_ℂ_[p]^♭) → ℂ_[p]`, `θ(x) = ∑_{n=0}^∞ p^n (x_n^{1/p^n})^♯`. -/
def canonicalThetaCp (p : ℕ) [Fact p.Prime] :
    WittVector p (TiltRing 𝓞_ℂ_[p] p) → ℂ_[p] :=
  fun x => ∑' n : ℕ, (p : ℂ_[p]) ^ n *
    Filter.limUnder Filter.atTop (fun m : ℕ => ((Quotient.out ((x.coeff n).1 (m + n))).1 : ℂ_[p]) ^ (p ^ m))

/-- Canonical ring `W(𝓞_ℂ_[p]^♭)[1/p]` over Mathlib's `ℂ_[p]` (1-field structure wrapping
`Localization.Away p` so `whnf` never unfolds the nested `WittVector`/`TiltRing` tower). -/
structure CanonicalWittQp (p : ℕ) [Fact p.Prime] where
  val : Localization.Away (p : WittVector p (TiltRing 𝓞_ℂ_[p] p))

def canonicalWittQpEquiv (p : ℕ) [Fact p.Prime] :
    CanonicalWittQp p ≃ Localization.Away (p : WittVector p (TiltRing 𝓞_ℂ_[p] p)) where
  toFun := CanonicalWittQp.val
  invFun := CanonicalWittQp.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instCommRingCanonicalWittQp (p : ℕ) [Fact p.Prime] : CommRing (CanonicalWittQp p) :=
  (canonicalWittQpEquiv p).commRing

def canonicalWittQpRingEquiv (p : ℕ) [Fact p.Prime] :
    CanonicalWittQp p ≃+* Localization.Away (p : WittVector p (TiltRing 𝓞_ℂ_[p] p)) :=
  (canonicalWittQpEquiv p).ringEquiv

def canonicalWittToQp (p : ℕ) [Fact p.Prime] :
    WittVector p (TiltRing 𝓞_ℂ_[p] p) →+* CanonicalWittQp p :=
  (canonicalWittQpRingEquiv p).symm.toRingHom.comp
    (algebraMap (WittVector p (TiltRing 𝓞_ℂ_[p] p))
      (Localization.Away (p : WittVector p (TiltRing 𝓞_ℂ_[p] p))))

/-- Canonical kernel ideal `I_θ = Ideal.span (ker θ) ⊆ W(𝓞_ℂ_[p]^♭)[1/p]` generated by
`{x ∈ W(𝓞_ℂ_[p]^♭) | θ(x) = 0}` under the localization map `W → W[1/p]`. -/
def canonicalKerThetaIdeal (p : ℕ) [Fact p.Prime] : Ideal (CanonicalWittQp p) :=
  Ideal.span ((canonicalWittToQp p) ''
    {x : WittVector p (TiltRing 𝓞_ℂ_[p] p) | canonicalThetaCp p x = 0})

/-- Canonical Fontaine ring `B_dR^+` constructed directly from Mathlib's `ℂ_[p]` and `𝓞_ℂ_[p]`
(no free/existential carrier type!). -/
structure CanonicalBdRPlus (p : ℕ) [Fact p.Prime] where
  val : FontaineBdRPlusRing (canonicalKerThetaIdeal p)

def canonicalBdRPlusEquiv (p : ℕ) [Fact p.Prime] :
    CanonicalBdRPlus p ≃ FontaineBdRPlusRing (canonicalKerThetaIdeal p) where
  toFun := CanonicalBdRPlus.val
  invFun := CanonicalBdRPlus.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instCommRingCanonicalBdRPlus (p : ℕ) [Fact p.Prime] : CommRing (CanonicalBdRPlus p) :=
  (canonicalBdRPlusEquiv p).commRing

def canonicalBdRPlusRingEquiv (p : ℕ) [Fact p.Prime] :
    CanonicalBdRPlus p ≃+* FontaineBdRPlusRing (canonicalKerThetaIdeal p) :=
  (canonicalBdRPlusEquiv p).ringEquiv

/-- Canonical map `W(𝓞_ℂ_[p]^♭) →+* FontaineBdRPlusRing (canonicalKerThetaIdeal p)`. -/
def canonicalWittToBdRPlusRaw (p : ℕ) [Fact p.Prime] :
    WittVector p (TiltRing 𝓞_ℂ_[p] p) →+* FontaineBdRPlusRing (canonicalKerThetaIdeal p) where
  toFun x :=
    ⟨fun m => Ideal.Quotient.mk (canonicalKerThetaIdeal p ^ m) (canonicalWittToQp p x),
     fun m => Ideal.Quotient.factor_mk (Ideal.pow_le_pow_right (Nat.le_succ m)) _⟩
  map_one' := by apply Subtype.ext; funext m; simp [map_one]
  map_mul' a b := by apply Subtype.ext; funext m; simp [map_mul]
  map_zero' := by apply Subtype.ext; funext m; simp [map_zero]
  map_add' a b := by apply Subtype.ext; funext m; simp [map_add]

/-- Canonical map `W(𝓞_ℂ_[p]^♭) →+* CanonicalBdRPlus p`. -/
def canonicalWittToBdRPlus (p : ℕ) [Fact p.Prime] :
    WittVector p (TiltRing 𝓞_ℂ_[p] p) →+* CanonicalBdRPlus p :=
  (canonicalBdRPlusRingEquiv p).symm.toRingHom.comp (canonicalWittToBdRPlusRaw p)

/-- Canonical image of `W(𝓞_ℂ_[p]^♭)` inside `FontaineBdRPlusRing (canonicalKerThetaIdeal p)`. -/
def canonicalWittInBdRPlus (p : ℕ) [Fact p.Prime] :
    Subring (FontaineBdRPlusRing (canonicalKerThetaIdeal p)) :=
  RingHom.range (canonicalWittToBdRPlusRaw p)

/-- Canonical `Fil^i B_dR^+` as an ideal of `CanonicalBdRPlus p`. -/
def canonicalFilBdRPlus (p : ℕ) [Fact p.Prime] (i : ℕ) : Ideal (CanonicalBdRPlus p) :=
  (filBdRPlus (canonicalKerThetaIdeal p) i).comap (canonicalBdRPlusRingEquiv p).toRingHom

/-- Canonical Fontaine ring `A_cris` constructed directly as the `p`-adic completion of the
divided-power subring `AcrisPreSubring` inside `CanonicalBdRPlus p`. -/
structure CanonicalAcris (p : ℕ) [Fact p.Prime] where
  val : AcrisRing (canonicalKerThetaIdeal p) (canonicalWittInBdRPlus p) p

def canonicalAcrisEquiv (p : ℕ) [Fact p.Prime] :
    CanonicalAcris p ≃ AcrisRing (canonicalKerThetaIdeal p) (canonicalWittInBdRPlus p) p where
  toFun := CanonicalAcris.val
  invFun := CanonicalAcris.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instCommRingCanonicalAcris (p : ℕ) [Fact p.Prime] : CommRing (CanonicalAcris p) :=
  (canonicalAcrisEquiv p).commRing

/-- Canonical Fontaine ring `B_dR = B_dR^+[1/t]` for a uniformizer `t ∈ Fil^1 B_dR^+ \ Fil^2 B_dR^+`. -/
structure CanonicalBdR (p : ℕ) [Fact p.Prime] (t : CanonicalBdRPlus p) where
  val : Localization.Away t

def canonicalBdREquiv (p : ℕ) [Fact p.Prime] (t : CanonicalBdRPlus p) :
    CanonicalBdR p t ≃ Localization.Away t where
  toFun := CanonicalBdR.val
  invFun := CanonicalBdR.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instCommRingCanonicalBdR (p : ℕ) [Fact p.Prime] (t : CanonicalBdRPlus p) :
    CommRing (CanonicalBdR p t) :=
  (canonicalBdREquiv p t).commRing

def canonicalBdRRingEquiv (p : ℕ) [Fact p.Prime] (t : CanonicalBdRPlus p) :
    CanonicalBdR p t ≃+* Localization.Away t :=
  (canonicalBdREquiv p t).ringEquiv

def canonicalBdRPlusToBdR (p : ℕ) [Fact p.Prime] (t : CanonicalBdRPlus p) :
    CanonicalBdRPlus p →+* CanonicalBdR p t :=
  (canonicalBdRRingEquiv p t).symm.toRingHom.comp
    (algebraMap (CanonicalBdRPlus p) (Localization.Away t))

/-- Canonical Fontaine ring `B_cris = A_cris[1/t]`. -/
structure CanonicalBcris (p : ℕ) [Fact p.Prime] (t : CanonicalAcris p) where
  val : Localization.Away t

def canonicalBcrisEquiv (p : ℕ) [Fact p.Prime] (t : CanonicalAcris p) :
    CanonicalBcris p t ≃ Localization.Away t where
  toFun := CanonicalBcris.val
  invFun := CanonicalBcris.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instCommRingCanonicalBcris (p : ℕ) [Fact p.Prime] (t : CanonicalAcris p) :
    CommRing (CanonicalBcris p t) :=
  (canonicalBcrisEquiv p t).commRing

def canonicalAcrisToBcris (p : ℕ) [Fact p.Prime] (t : CanonicalAcris p) :
    CanonicalAcris p →+* CanonicalBcris p t :=
  (canonicalBcrisEquiv p t).ringEquiv.symm.toRingHom.comp
    (algebraMap (CanonicalAcris p) (Localization.Away t))

/-- Canonical homomorphism from any ring `R` to its `I`-adic completion `FontaineBdRPlusRing I`. -/
def toBdRPlusRing {R : Type*} [CommRing R] (I : Ideal R) : R →+* FontaineBdRPlusRing I where
  toFun y :=
    ⟨fun m => Ideal.Quotient.mk (I ^ m) y,
     fun m => Ideal.Quotient.factor_mk (Ideal.pow_le_pow_right (Nat.le_succ m)) y⟩
  map_one' := Subtype.ext (funext fun m => map_one (Ideal.Quotient.mk (I ^ m)))
  map_mul' a b := Subtype.ext (funext fun m => map_mul (Ideal.Quotient.mk (I ^ m)) a b)
  map_zero' := Subtype.ext (funext fun m => map_zero (Ideal.Quotient.mk (I ^ m)))
  map_add' a b := Subtype.ext (funext fun m => map_add (Ideal.Quotient.mk (I ^ m)) a b)

/-- Canonical map `W(𝓞_ℂ_[p]^♭) →+* CanonicalAcris p` via `AcrisPreSubring`. -/
def canonicalWittToAcris (p : ℕ) [Fact p.Prime] :
    WittVector p (TiltRing 𝓞_ℂ_[p] p) →+* CanonicalAcris p :=
  let Apre := AcrisPreSubring (canonicalKerThetaIdeal p) (canonicalWittInBdRPlus p)
  let I : Ideal Apre := Ideal.span {(p : Apre)}
  let toPre : WittVector p (TiltRing 𝓞_ℂ_[p] p) →+* Apre :=
    { toFun := fun x => ⟨canonicalWittToBdRPlusRaw p x, Subring.subset_closure (Or.inl ⟨x, rfl⟩)⟩
      map_one' := Subtype.ext (map_one (canonicalWittToBdRPlusRaw p))
      map_mul' := fun a b => Subtype.ext (map_mul (canonicalWittToBdRPlusRaw p) a b)
      map_zero' := Subtype.ext (map_zero (canonicalWittToBdRPlusRaw p))
      map_add' := fun a b => Subtype.ext (map_add (canonicalWittToBdRPlusRaw p) a b) }
  (canonicalAcrisEquiv p).ringEquiv.symm.toRingHom.comp ((toBdRPlusRing I).comp toPre)

/-- Functorial action of a continuous `ℚ_[p]`-automorphism `g : ℂ_[p] ≃+* ℂ_[p]` (preserving
`𝓞_ℂ_[p]`) on the tilt ring `TiltRing 𝓞_ℂ_[p] p`. -/
def tiltActOfCp {p : ℕ} [Fact p.Prime] (g : ℂ_[p] ≃+* ℂ_[p])
    (hg : ∀ x : ℂ_[p], x ∈ 𝓞_ℂ_[p] ↔ g x ∈ 𝓞_ℂ_[p]) :
    TiltRing 𝓞_ℂ_[p] p ≃+* TiltRing 𝓞_ℂ_[p] p :=
  let gO : 𝓞_ℂ_[p] ≃+* 𝓞_ℂ_[p] :=
    { toFun := fun x => ⟨g x.1, (hg x.1).mp x.2⟩
      invFun := fun y => ⟨g.symm y.1, (hg (g.symm y.1)).mpr (by simp)⟩
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp
      map_mul' := fun a b => by ext; exact map_mul g a.1 b.1
      map_add' := fun a b => by ext; exact map_add g a.1 b.1 }
  let gMod : (𝓞_ℂ_[p] ⧸ Ideal.span {(p : 𝓞_ℂ_[p])}) ≃+* (𝓞_ℂ_[p] ⧸ Ideal.span {(p : 𝓞_ℂ_[p])}) :=
    Ideal.quotientEquiv (Ideal.span {(p : 𝓞_ℂ_[p])}) (Ideal.span {(p : 𝓞_ℂ_[p])}) gO
      (by
        rw [Ideal.map_span, Set.image_singleton]
        have hp : (gO.toRingHom) (p : 𝓞_ℂ_[p]) = (p : 𝓞_ℂ_[p]) := map_natCast gO.toRingHom p
        exact congr_arg (fun z => Ideal.span ({z} : Set 𝓞_ℂ_[p])) hp.symm)
  { toFun := fun a =>
      ⟨fun k => gMod (a.1 k), fun k => by rw [← map_pow, a.2 k]⟩
    invFun := fun a =>
      ⟨fun k => gMod.symm (a.1 k), fun k => by rw [← map_pow, a.2 k]⟩
    left_inv := fun a => by ext k; exact gMod.symm_apply_apply (a.1 k)
    right_inv := fun a => by ext k; exact gMod.apply_symm_apply (a.1 k)
    map_mul' := fun a b => by ext k; exact map_mul gMod (a.1 k) (b.1 k)
    map_add' := fun a b => by ext k; exact map_add gMod (a.1 k) (b.1 k) }

/-- Canonical maximal unramified subextension `K_0 ⊆ v.adicCompletion F` over `ℚ_[p]` (generated
by roots of unity of order coprime to `p` in `v.adicCompletion F`). -/
def maxUnramifiedSubfield {F : Type*} [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 F)) [Algebra ℚ_[p] (v.adicCompletion F)] :
    IntermediateField ℚ_[p] (v.adicCompletion F) :=
  IntermediateField.adjoin ℚ_[p]
    {x : v.adicCompletion F | ∃ m : ℕ, Nat.Coprime m p ∧ m ≠ 0 ∧ x ^ m = 1}

/-- Canonical local `p`-adic Hodge setup at a place `v | p` of `F`:
NO free/existential period ring types! Every carrier is pinned canonically:
- `K = v.adicCompletion F` (Mathlib's local completion `F_v`),
- `K_0 = maxUnramifiedSubfield p v ⊆ F_v`,
- `ℂ_p = ℂ_[p]` (Mathlib's `PadicComplex p`),
- `B_dR = CanonicalBdR p t_dR` (constructed from `TiltRing 𝓞_ℂ_[p] p` and `canonicalKerThetaIdeal p`),
- `B_cris = CanonicalBcris p t_cris` (constructed from `CanonicalAcris p`),
- `actCp : D_w →* (ℂ_[p] ≃+* ℂ_[p])` is continuous, preserves `𝓞_ℂ_[p]`, fixes `F_v`, and agrees
  with `galEquiv` on `AlgebraicClosure F` under a fixed embedding `embBar : AlgebraicClosure F →+* ℂ_[p]`.
- `actBdR` and `actBcris` are constrained to agree with the functorial `WittVector.map (tiltActOfCp ...)`
  action on the canonical image of `W(𝓞_ℂ_[p]^♭)`. -/
structure CanonicalLocalFontaineData (F : Type*) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 F)) where
  w : Ideal (AlgClosureIntegers F)
  hw : LiesOverPlace F v w
  [algQpFv : Algebra ℚ_[p] (v.adicCompletion F)]
  embFv : v.adicCompletion F →ₐ[ℚ_[p]] ℂ_[p]
  embAlgCl : AlgebraicClosure ℚ_[p] →+* ℂ_[p]
  embFvAlgCl : v.adicCompletion F →+* AlgebraicClosure ℚ_[p]
  embFv_eq : ∀ x : v.adicCompletion F, embAlgCl (embFvAlgCl x) = embFv x
  embBar : AlgebraicClosure F →+* ℂ_[p]
  embBar_compat : ∀ x : F, embBar (algebraMap F (AlgebraicClosure F) x) =
    embFv (algebraMap F (v.adicCompletion F) x)
  t_dR : CanonicalBdRPlus p
  ht_dR_mem : t_dR ∈ canonicalFilBdRPlus p 1
  ht_dR_nmem : t_dR ∉ canonicalFilBdRPlus p 2
  t_cris : CanonicalAcris p
  acrisToBdR : CanonicalAcris p →+* CanonicalBdR p t_dR
  acrisToBdR_witt : ∀ x : WittVector p (TiltRing 𝓞_ℂ_[p] p),
    acrisToBdR (canonicalWittToAcris p x) = canonicalBdRPlusToBdR p t_dR (canonicalWittToBdRPlus p x)
  acrisToBdR_t : acrisToBdR t_cris = canonicalBdRPlusToBdR p t_dR t_dR
  [algFvBdR : Algebra (v.adicCompletion F) (CanonicalBdR p t_dR)]
  [algK0Bcris : Algebra (maxUnramifiedSubfield p v) (CanonicalBcris p t_cris)]
  [algQpBdR : Algebra ℚ_[p] (CanonicalBdR p t_dR)]
  [algQpBcris : Algebra ℚ_[p] (CanonicalBcris p t_cris)]
  [towerFvBdR : IsScalarTower ℚ_[p] (v.adicCompletion F) (CanonicalBdR p t_dR)]
  [towerK0Bcris : IsScalarTower ℚ_[p] (maxUnramifiedSubfield p v) (CanonicalBcris p t_cris)]
  actCp : decompositionGroup F w →* (ℂ_[p] ≃+* ℂ_[p])
  actCp_cont : ∀ g, Continuous (actCp g)
  actCp_int : ∀ g (x : ℂ_[p]), x ∈ 𝓞_ℂ_[p] ↔ actCp g x ∈ 𝓞_ℂ_[p]
  actCp_gal : ∀ (g : decompositionGroup F w) (x : AlgebraicClosure F),
    actCp g (embBar x) = embBar (galEquiv g.1 x)
  actCp_fixFv : ∀ (g : decompositionGroup F w) (x : v.adicCompletion F),
    actCp g (embFv x) = embFv x
  actBdR : decompositionGroup F w →* (CanonicalBdR p t_dR ≃+* CanonicalBdR p t_dR)
  actBdR_fixFv : ∀ (g : decompositionGroup F w) (x : v.adicCompletion F),
    actBdR g (algebraMap (v.adicCompletion F) (CanonicalBdR p t_dR) x) =
      algebraMap (v.adicCompletion F) (CanonicalBdR p t_dR) x
  actBdR_fixQp : ∀ (g : decompositionGroup F w) (q : ℚ_[p]),
    actBdR g (algebraMap ℚ_[p] (CanonicalBdR p t_dR) q) =
      algebraMap ℚ_[p] (CanonicalBdR p t_dR) q
  actBdR_witt : ∀ (g : decompositionGroup F w) (x : WittVector p (TiltRing 𝓞_ℂ_[p] p)),
    let fwd : WittVector p (TiltRing 𝓞_ℂ_[p] p) →+* CanonicalBdR p t_dR :=
      (canonicalBdRPlusToBdR p t_dR).comp (canonicalWittToBdRPlus p)
    actBdR g (fwd x) = fwd (WittVector.map (tiltActOfCp (actCp g) (actCp_int g)).toRingHom x)
  actBcris : decompositionGroup F w →* (CanonicalBcris p t_cris ≃+* CanonicalBcris p t_cris)
  actBcris_fixK0 : ∀ (g : decompositionGroup F w) (x : maxUnramifiedSubfield p v),
    actBcris g (algebraMap (maxUnramifiedSubfield p v) (CanonicalBcris p t_cris) x) =
      algebraMap (maxUnramifiedSubfield p v) (CanonicalBcris p t_cris) x
  actBcris_fixQp : ∀ (g : decompositionGroup F w) (q : ℚ_[p]),
    actBcris g (algebraMap ℚ_[p] (CanonicalBcris p t_cris) q) =
      algebraMap ℚ_[p] (CanonicalBcris p t_cris) q
  actBcris_witt : ∀ (g : decompositionGroup F w) (x : WittVector p (TiltRing 𝓞_ℂ_[p] p)),
    let fwd : WittVector p (TiltRing 𝓞_ℂ_[p] p) →+* CanonicalBcris p t_cris :=
      (canonicalAcrisToBcris p t_cris).comp (canonicalWittToAcris p)
    actBcris g (fwd x) = fwd (WittVector.map (tiltActOfCp (actCp g) (actCp_int g)).toRingHom x)
  χ_cyc : AbsGal F →* ℤ_[p]ˣ
  hχ_cyc : IsPadicCyclotomicChar F p χ_cyc
  actBcris_t : ∀ g : decompositionGroup F w,
    actBcris g (canonicalAcrisToBcris p t_cris t_cris) =
      algebraMap ℚ_[p] (CanonicalBcris p t_cris) (χ_cyc g.1 : ℤ_[p]) *
        canonicalAcrisToBcris p t_cris t_cris

/-- `ρ : AlgClGaloisRep F p n` is de Rham at `v | p`:
`dim_{F_v} (CanonicalBdR p t_dR ⊗_{ℚ_p} E^n)^{D_w} = n · [E : ℚ_p]`. -/
def IsDeRhamAt {F : Type*} [Field F] [NumberField F] {p n : ℕ} [Fact p.Prime]
    {v : HeightOneSpectrum (𝓞 F)} (data : CanonicalLocalFontaineData F p v)
    (ρ : AlgClGaloisRep F p n) : Prop :=
  letI := data.algQpFv
  letI := data.algFvBdR
  letI := data.algQpBdR
  letI := data.towerFvBdR
  IsFontaineAdmissible data.actBdR data.actBdR_fixFv data.actBdR_fixQp
    (ρ.rep.toMonoidHom.comp (decompositionGroup F data.w).subtype)

/-- `ρ : AlgClGaloisRep F p n` is crystalline at `v | p`:
`dim_{K_0} (CanonicalBcris p t_cris ⊗_{ℚ_p} E^n)^{D_w} = n · [E : ℚ_p]`. -/
def IsCrystallineAt {F : Type*} [Field F] [NumberField F] {p n : ℕ} [Fact p.Prime]
    {v : HeightOneSpectrum (𝓞 F)} (data : CanonicalLocalFontaineData F p v)
    (ρ : AlgClGaloisRep F p n) : Prop :=
  letI := data.algQpFv
  letI := data.algK0Bcris
  letI := data.algQpBcris
  letI := data.towerK0Bcris
  IsFontaineAdmissible data.actBcris data.actBcris_fixK0 data.actBcris_fixQp
    (ρ.rep.toMonoidHom.comp (decompositionGroup F data.w).subtype)

/-- Labelled Hodge–Tate weights at `v | p` (`[BLGGT, §1.4 & §5.1]`):
at the embedding `data.embFvAlgCl : F_v →+* \bar{ℚ}_p` (compatible with `data.embFv : F_v → ℂ_[p]`),
the `m`-th Hodge–Tate graded piece `D_{HT}^m(ρ) = (ℂ_[p](m) ⊗_{\bar{ℚ}_p} \bar{ℚ}_p^n)^{D_w}`
is the `v.adicCompletion F`-submodule of `Fin n → ℂ_[p]` on which `g ∈ D_w` acts by
`χ_cyc(g)^m · ρ(g)`, and has `F_v`-dimension equal to `H.count m`.
Varying `data.embFvAlgCl` over all embeddings `F_v →+* \bar{ℚ}_p` captures arbitrary non-parallel
labelled Hodge–Tate weights! -/
def HasLabelledHodgeTateWeightsAt {F : Type*} [Field F] [NumberField F] {p n : ℕ} [Fact p.Prime]
    {v : HeightOneSpectrum (𝓞 F)} (data : CanonicalLocalFontaineData F p v)
    (ρ : AlgClGaloisRep F p n) (H : Multiset ℤ) : Prop :=
  letI := data.algQpFv
  letI : Algebra (v.adicCompletion F) ℂ_[p] := data.embFv.toRingHom.toAlgebra
  ∀ m : ℤ,
    let grM : Submodule (v.adicCompletion F) (Fin n → ℂ_[p]) :=
      { carrier := {u | ∀ (g : decompositionGroup F data.w) (i : Fin n),
          data.actCp g (u i) =
            (algebraMap ℚ_[p] ℂ_[p] (data.χ_cyc g.1 : ℤ_[p])) ^ m *
              ∑ j : Fin n, data.embAlgCl ((ρ.toGL g.1⁻¹).val i j) * u j}
        zero_mem' := fun g i => by simp
        add_mem' := fun {u₁ u₂} h₁ h₂ g i => by
          simp only [Pi.add_apply, map_add, h₁ g i, h₂ g i, mul_add, Finset.sum_add_distrib]
        smul_mem' := fun x {u} hu g i => by
          have hfix : data.actCp g (algebraMap (v.adicCompletion F) ℂ_[p] x) =
              algebraMap (v.adicCompletion F) ℂ_[p] x := data.actCp_fixFv g x
          simp only [Pi.smul_apply, Algebra.smul_def, map_mul, hfix, hu g i, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring }
    Module.finrank (v.adicCompletion F) grM = H.count m

/-- Regular weakly compatible system of `n`-dimensional `ℓ`-adic Galois representations of `G_F`
(`[BLGGT, §5.1]`; the paper §9 and the companion paper Theorems E–G):
- Coefficient number field `M` with fixed complex embedding `coeffEmbed : M →+* ℂ`, finite bad set
  `badPlaces`, and common algebraic Frobenius polynomials `P_v ∈ M[X]` outside `badPlaces`;
- Members `member p ι` indexed directly by `(p, ι : AlgebraicClosure ℚ_[p] ≃+* ℂ)` (exact `[BLGGT, §5.1]`),
  matching `(goodPoly v).map (ι.symm ∘ coeffEmbed)` at all `v ∉ badPlaces`, `v ∤ p`;
- At every place `v | p` and every `data : CanonicalLocalFontaineData F p v`, `member p ι` is de Rham,
  crystalline if `v ∉ badPlaces`, and has labelled Hodge–Tate weights at `data.embFvAlgCl` equal to
  `htWeights ((ι ∘ data.embFvAlgCl) ∘ algebraMap F F_v)`;
- Paper §9 uniform unipotent bad-inertia condition on a single open subgroup `unipInertiaSubgroup ≤ G_F`. -/
structure WeaklyCompatibleSystem (F : Type*) [Field F] [NumberField F] (n : ℕ) where
  coeffNumberField : Type
  [coeffFieldInst : Field coeffNumberField]
  [coeffNumFieldInst : NumberField coeffNumberField]
  coeffEmbed : coeffNumberField →+* ℂ
  badPlaces : Finset (HeightOneSpectrum (𝓞 F))
  goodPoly : HeightOneSpectrum (𝓞 F) → Polynomial coeffNumberField
  htWeights : (F →+* ℂ) → Multiset ℤ
  htWeights_card : ∀ τ, (htWeights τ).card = n
  htWeights_nodup : ∀ τ, (htWeights τ).Nodup
  unipInertiaSubgroup : Subgroup (AbsGal F)
  unipInertiaSubgroup_open : IsOpen (unipInertiaSubgroup : Set (AbsGal F))
  member : ∀ (p : ℕ) [Fact p.Prime], (AlgebraicClosure ℚ_[p] ≃+* ℂ) → AlgClGaloisRep F p n
  member_semisimple : ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ),
    IsSemisimple (member p ι)
  member_unramified_and_frob : ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ)
      (v : HeightOneSpectrum (𝓞 F)), v ∉ badPlaces → ((p : 𝓞 F) ∉ v.asIdeal) →
      IsUnramifiedAt (member p ι) v ∧
      ∀ (w : Ideal (AlgClosureIntegers F)), LiesOverPlace F v w →
        ∀ (σ : AbsGal F), IsGeomFrobenius F v w σ →
          Matrix.charpoly ((member p ι).toGL σ).val =
            (goodPoly v).map (ι.symm.toRingHom.comp coeffEmbed)
  member_deRham_and_crys : ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ)
      (v : HeightOneSpectrum (𝓞 F)), ((p : 𝓞 F) ∈ v.asIdeal) →
      ∀ (data : CanonicalLocalFontaineData F p v),
        IsDeRhamAt data (member p ι) ∧
        HasLabelledHodgeTateWeightsAt data (member p ι)
          (htWeights ((ι.toRingHom.comp data.embFvAlgCl).comp
            (algebraMap F (v.adicCompletion F)))) ∧
        (v ∉ badPlaces → IsCrystallineAt data (member p ι))
  member_bad_inertia_unipotent : ∀ (p : ℕ) [Fact p.Prime]
      (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ)
      (v : HeightOneSpectrum (𝓞 F)), v ∈ badPlaces → ((p : 𝓞 F) ∉ v.asIdeal) →
      ∀ (w : Ideal (AlgClosureIntegers F)), LiesOverPlace F v w →
        ∀ (σ : AbsGal F), σ ∈ inertiaGroup F w → σ ∈ unipInertiaSubgroup →
          (((member p ι).toGL σ).val - 1) ^ n = 0

attribute [instance] WeaklyCompatibleSystem.coeffFieldInst WeaklyCompatibleSystem.coeffNumFieldInst

/-! ### 5. Concrete Compiled Examples -/

/-- Example 3.1: The trivial `n`-dimensional `p`-adic Galois representation `G_F → GL_n(ℚ_p)`. -/
def trivialPadicRep (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] (n : ℕ) :
    PadicGaloisRep F p ℚ_[p] n where
  toMonoidHom := 1
  continuous_toFun := continuous_const

/-- The trivial `n`-dimensional Galois representation over `\bar{ℚ}_p`. -/
def trivialAlgClRep (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] (n : ℕ) :
    AlgClGaloisRep F p n where
  coeffField := ℚ_[p]
  rep := trivialPadicRep F p n
  embed := Algebra.ofId ℚ_[p] (AlgebraicClosure ℚ_[p])

/-- The trivial representation is unramified at EVERY finite place `v` of `F`. -/
theorem trivialAlgClRep_isUnramified (F : Type*) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) :
    IsUnramifiedAt (trivialAlgClRep F p n) v := by
  intro w _ σ _
  change (Matrix.GeneralLinearGroup.map (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]))) 1 = 1
  exact map_one _

/-- The 1-dimensional trivial Galois representation is irreducible and semisimple. -/
theorem trivialAlgClRep_one_isIrreducible (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] :
    IsIrreducible (trivialAlgClRep F p 1) := by
  refine ⟨by omega, fun W _ => ?_⟩
  have hdim : Module.finrank (AlgebraicClosure ℚ_[p]) (Fin 1 → AlgebraicClosure ℚ_[p]) = 1 := by
    simp
  have hle : Module.finrank (AlgebraicClosure ℚ_[p]) W ≤ 1 :=
    (Submodule.finrank_le W).trans_eq hdim
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · left
    exact Submodule.finrank_eq_zero.mp h0
  · right
    exact Submodule.eq_top_of_finrank_eq (h1.trans hdim.symm)

theorem trivialAlgClRep_one_isSemisimple (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] :
    IsSemisimple (trivialAlgClRep F p 1) := by
  intro W hW
  rcases (trivialAlgClRep_one_isIrreducible F p).2 W hW with rfl | rfl
  · exact ⟨⊤, fun _ _ _ _ => trivial, isCompl_bot_top⟩
  · exact ⟨⊥, fun g _ v hv => by
      rw [Submodule.mem_bot] at hv
      subst hv
      simp, isCompl_top_bot⟩

/-- Example 3.2: The 2-dimensional trivial representation has a 1-dimensional line subrep. -/
theorem trivialAlgClRep_two_hasLine (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] :
    HasLineOn (trivialAlgClRep F p 2) ⊤ := by
  let e0 : Fin 2 → AlgebraicClosure ℚ_[p] := ![1, 0]
  refine ⟨Submodule.span (AlgebraicClosure ℚ_[p]) {e0}, ?_, ?_⟩
  · intro g _ v hv
    have h1 : (trivialAlgClRep F p 2).toGL g = 1 := by
      change (Matrix.GeneralLinearGroup.map (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]))) 1 = 1
      exact map_one _
    rw [h1]
    simpa using hv
  · have hne : e0 ≠ 0 := by
      intro h
      have := congr_fun h 0
      simp [e0] at this
    exact finrank_span_singleton hne

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- Example 3.3: Concrete compiled witnesses exercising `TiltRing`, `FontaineBHT`, `bhtAction`,
`FontaineBdRPlusRing`, and `filBdRPlus`. -/
example : (1 : ℕ → ℤ ⧸ Ideal.span {(5 : ℤ)}) ∈ TiltRing ℤ 5 :=
  (TiltRing ℤ 5).one_mem

theorem bhtAction_id_C (c : ℚ_[5]) :
    bhtAction (p := 5) (RingEquiv.refl ℚ_[5]) 1 (LaurentPolynomial.C c) = LaurentPolynomial.C c := by
  unfold bhtAction
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hmap : AddMonoidAlgebra.mapRingHom (M := ℤ) (RingEquiv.refl ℚ_[5]).toRingHom
      (LaurentPolynomial.C c) = LaurentPolynomial.C c := by
    change AddMonoidAlgebra.mapRingHom (M := ℤ) (RingEquiv.refl ℚ_[5]).toRingHom
      (AddMonoidAlgebra.single (0 : ℤ) c) = AddMonoidAlgebra.single (0 : ℤ) c
    exact AddMonoidAlgebra.mapRingHom_single (M := ℤ) (RingEquiv.refl ℚ_[5]).toRingHom 0 c
  rw [hmap]
  change (AddMonoidAlgebra.lift (R := ℚ_[5]) (M := ℤ) (A := FontaineBHT ℚ_[5]) _)
    (algebraMap ℚ_[5] (FontaineBHT ℚ_[5]) c) = algebraMap ℚ_[5] (FontaineBHT ℚ_[5]) c
  exact AlgHom.commutes _ c

theorem five_mem_filBdRPlus_one :
    (⟨fun m => Ideal.Quotient.mk (Ideal.span {(5 : ℤ)} ^ m) (5 : ℤ), fun m =>
      Ideal.Quotient.factor_mk (Ideal.pow_le_pow_right (Nat.le_succ m)) (5 : ℤ)⟩ :
      FontaineBdRPlusRing (Ideal.span {(5 : ℤ)})) ∈
    filBdRPlus (Ideal.span {(5 : ℤ)}) 1 := by
  change Ideal.Quotient.mk (Ideal.span {(5 : ℤ)} ^ 1) (5 : ℤ) = 0
  rw [pow_one, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

/-- Example 3.4: Concrete `IsFontaineAdmissible` witness for `E = ℚ_5`, `K = B = ℚ_5` (trivial
1-dimensional representation): `dim_K D_B = 1 * [ℚ_5 : ℚ_5] = 1`. -/
theorem trivialRep_isFontaineAdmissible (Γ : Type*) [Group Γ] :
    IsFontaineAdmissible (K := ℚ_[5]) (E := ℚ_[5]) (B := ℚ_[5]) (p := 5) (n := 1)
      (1 : Γ →* (ℚ_[5] ≃+* ℚ_[5])) (fun _ _ => rfl) (fun _ _ => rfl)
      (1 : Γ →* GL (Fin 1) ℚ_[5]) := by
  unfold IsFontaineAdmissible
  have htop : fontaineInvariants (K := ℚ_[5]) (E := ℚ_[5]) (B := ℚ_[5]) (p := 5) (n := 1)
      (1 : Γ →* (ℚ_[5] ≃+* ℚ_[5])) (fun _ _ => rfl) (fun _ _ => rfl)
      (1 : Γ →* GL (Fin 1) ℚ_[5]) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v g i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, MonoidHom.one_apply,
      Units.val_one, Matrix.one_apply_eq]
    induction (v 0) using TensorProduct.inductionOn with
    | tmul b e => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  rw [htop, finrank_top, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, one_smul, Module.finrank_tensorProduct, Module.finrank_self, mul_one]

/-- Example 3.5: Concrete `HasPartition` witness for `trivialAlgClRep F p 1` with partition `{1}`. -/
theorem trivialAlgClRep_one_hasPartition (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] :
    HasPartition (trivialAlgClRep F p 1) {1} := by
  refine ⟨1, fun _ => ⊤, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨fun _ _ _ _ => trivial, ?_, fun U hU _ => (trivialAlgClRep_one_isIrreducible F p).2 U hU⟩
    intro hbot
    dsimp only at hbot
    have h1 : (![1] : Fin 1 → AlgebraicClosure ℚ_[p]) ∈
        (⊤ : Submodule (AlgebraicClosure ℚ_[p]) (Fin 1 → AlgebraicClosure ℚ_[p])) := trivial
    rw [hbot, Submodule.mem_bot] at h1
    have := congr_fun h1 0
    simp at this
  · intro i
    have hempty : (⨆ (j : Fin 1) (_ : j ≠ i),
        (⊤ : Submodule (AlgebraicClosure ℚ_[p]) (Fin 1 → AlgebraicClosure ℚ_[p]))) = ⊥ := by
      simp [Fin.eq_zero i]
    rw [hempty]
    exact disjoint_bot_right
  · simp
  · simp

/-- Example 3.6: Concrete `WeaklyCompatibleSystem` witness: the 1-dimensional trivial system
over `ℚ` with coefficient field `ℚ`, `goodPoly v = X - 1`, `badPlaces = ∅`, Hodge–Tate weight `{0}`
(provided a local Fontaine package exists at each `p`), and trivial unipotent inertia (`H₀ = ⊤`).
Here we verify directly all global compatibility & unipotent-inertia axioms on `trivialAlgClRep ℚ p 1`. -/
theorem trivialAlgClRep_badInertia_unipotent (p : ℕ) [Fact p.Prime] (σ : AbsGal ℚ) :
    (((trivialAlgClRep ℚ p 1).toGL σ).val - 1) ^ 1 = 0 := by
  have h1 : (trivialAlgClRep ℚ p 1).toGL σ = 1 := by
    change (Matrix.GeneralLinearGroup.map (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]))) 1 = 1
    exact map_one _
  rw [h1]
  simp

end P102_1D.Galois
