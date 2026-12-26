-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import P102_1D.AutomorphicGL
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.NumberTheory.LSeries.RiemannZeta

@[expose] public section

/-!
# Object 2: Partial Automorphic L-Functions for GL_n(A_F) and Meromorphic Pole Calculus

Textbook-faithful definitions of:
- Symmetric-square, exterior-square, exterior-cube, Rankin–Selberg, and character-twisted
  Satake spectra (`sym2Spectrum`, `ext2Spectrum`, `ext3Spectrum`, `rankinSpectrum`, `twistSpectrum`);
- Local inverse Euler polynomials `∏_{α ∈ U} (1 - α q_v^{-s})⁻¹`;
- Global partial automorphic `L`-functions over an arbitrary number field `F` with finite omission
  set `S`: standard `L^S(s, π)`, Hecke `L^S(s, χ)`, Dedekind zeta `ζ_F^S(s)`, Rankin–Selberg
  `L^S(s, P₁ × P₂)`, twisted symmetric square `L^S(s, R, Sym² ⊗ χ)` (`[Sh]`, `[Ta]`), twisted
  exterior square `L^S(s, R, ∧² ⊗ χ)` (`[Sh]`, `[Be]`), and twisted exterior cube
  `L^S(s, R, ∧³ ⊗ ν)` on `GL_6` (`[GiR]`);
- Meromorphic continuation, pole order, simple poles, holomorphy, and units at `s₀ ∈ ℂ`
  via Mathlib's `MeromorphicAt` and `meromorphicOrderAt`;
- Concrete compiled examples including exact `Sym² · ∧² = R × R` local factorization and
  Riemann zeta (`n = 1`, `F = ℚ`) with a proved simple pole at `s = 1`.
-/

noncomputable section

open Finset IsDedekindDomain NumberField P102_1D.Automorphic

namespace P102_1D.LFunctions

/-! ### 1. Functorial Operations on Satake Parameter Multisets -/

/-- Standard Satake spectrum multiset `{α_0, ..., α_{n-1}}`. -/
def stdSpectrum {n : ℕ} (α : Fin n → ℂ) : Multiset ℂ :=
  Multiset.ofList (List.ofFn α)

/-- Symmetric-square Satake spectrum `{α_i α_j : 0 ≤ i ≤ j < n}` (cardinality `n(n+1)/2`). -/
def sym2Spectrum {n : ℕ} (α : Fin n → ℂ) : Multiset ℂ :=
  ((Finset.univ.product Finset.univ).filter fun p : Fin n × Fin n => p.1 ≤ p.2).val.map
    fun p => α p.1 * α p.2

/-- Exterior-square Satake spectrum `{α_i α_j : 0 ≤ i < j < n}` (cardinality `n(n-1)/2`). -/
def ext2Spectrum {n : ℕ} (α : Fin n → ℂ) : Multiset ℂ :=
  ((Finset.univ.product Finset.univ).filter fun p : Fin n × Fin n => p.1 < p.2).val.map
    fun p => α p.1 * α p.2

/-- Exterior-cube Satake spectrum `{α_i α_j α_k : 0 ≤ i < j < k < n}` (cardinality `C(n, 3)`). -/
def ext3Spectrum {n : ℕ} (α : Fin n → ℂ) : Multiset ℂ :=
  (((Finset.univ.product Finset.univ).product Finset.univ).filter
    fun t : (Fin n × Fin n) × Fin n => t.1.1 < t.1.2 ∧ t.1.2 < t.2).val.map
    fun t => α t.1.1 * α t.1.2 * α t.2

/-- Rankin–Selberg product spectrum `{α_i β_j : i ∈ Fin n, j ∈ Fin m}`. -/
def rankinSpectrum {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) : Multiset ℂ :=
  (Finset.univ.product Finset.univ).val.map fun p : Fin n × Fin m => α p.1 * β p.2

/-- Contragredient (reciprocal) spectrum `{α_i⁻¹}`. -/
def dualSpectrum {n : ℕ} (α : Fin n → ℂ) : Multiset ℂ :=
  (stdSpectrum α).map Inv.inv

/-- Twist a spectrum multiset by a scalar `c ∈ ℂ`. -/
def twistSpectrum (c : ℂ) (U : Multiset ℂ) : Multiset ℂ :=
  U.map (fun a => c * a)

/-! ### 2. Local Euler Factors and Partial Automorphic L-Functions -/

/-- Local Euler factor `∏_{a ∈ U} (1 - a q^{-s})⁻¹` (the paper §2.3). -/
def localEulerFactor (U : Multiset ℂ) (q : ℕ) (s : ℂ) : ℂ :=
  (U.map fun a => (1 - a * (q : ℂ) ^ (-s))⁻¹).prod

/-- A finite-place Satake parameter family `α` on places outside a finite omission set `S`. -/
abbrev SatakeFamily (F : Type*) [Field F] [NumberField F] (n : ℕ) :=
  HeightOneSpectrum (𝓞 F) → Fin n → ℂ

/-- A Satake family matches an automorphic representation `(V, W)` outside `S`. -/
def IsSatakeFamilyOf (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (V W : Submodule ℂ (AdelicGL F n → ℂ))
    (S : Finset (HeightOneSpectrum (𝓞 F))) (α : SatakeFamily F n) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → SatakeAt F n V W v (α v)

/-- Partial standard `L`-function `L^S(s, π) = ∏_{v ∉ S} ∏_{i} (1 - α_{v,i} q_v^{-s})⁻¹`. -/
def partialStandardL (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F))) (α : SatakeFamily F n) (s : ℂ) : ℂ :=
  ∏' v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S},
    localEulerFactor (stdSpectrum (α v.1)) (placeNorm F v.1) s

open Classical in
/-- Local scalar value of an unramified Hecke character `χ` at `v` (chosen from any uniformizer
when unramified; well-defined independently of the uniformizer by unramifiedness). -/
def heckeLocalVal (F : Type*) [Field F] [NumberField F]
    (χ : HeckeChar F) (v : HeightOneSpectrum (𝓞 F)) : ℂ :=
  if h : ∃ c : ℂ, HeckeCharAtPlace χ v c then h.choose else 0

/-- Partial Hecke `L`-function `L^S(s, χ) = ∏_{v ∉ S} (1 - χ(ϖ_v) q_v^{-s})⁻¹`. -/
def partialHeckeL (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (χ : HeckeChar F) (s : ℂ) : ℂ :=
  ∏' v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S},
    localEulerFactor {heckeLocalVal F χ v.1} (placeNorm F v.1) s

/-- Partial Dedekind zeta function `ζ_F^S(s) = ∏_{v ∉ S} (1 - q_v^{-s})⁻¹`. -/
def partialDedekindZeta (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (s : ℂ) : ℂ :=
  ∏' v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S},
    localEulerFactor {(1 : ℂ)} (placeNorm F v.1) s

/-- Partial Rankin–Selberg `L`-function `L^S(s, P₁ × P₂)` (`[Co]`). -/
def partialRankinSelbergL (F : Type*) [Field F] [NumberField F] {n m : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : SatakeFamily F n) (β : SatakeFamily F m) (s : ℂ) : ℂ :=
  ∏' v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S},
    localEulerFactor (rankinSpectrum (α v.1) (β v.1)) (placeNorm F v.1) s

/-- Partial twisted symmetric-square `L`-function `L^S(s, R, Sym² ⊗ χ)` (`[Sh]`, `[Ta]`, Thm B). -/
def partialSym2L (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : SatakeFamily F n) (χ : HeckeChar F) (s : ℂ) : ℂ :=
  ∏' v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S},
    localEulerFactor (twistSpectrum (heckeLocalVal F χ v.1) (sym2Spectrum (α v.1)))
      (placeNorm F v.1) s

/-- Partial twisted exterior-square `L`-function `L^S(s, R, ∧² ⊗ χ)` (`[Sh]`, `[Be]`). -/
def partialExt2L (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : SatakeFamily F n) (χ : HeckeChar F) (s : ℂ) : ℂ :=
  ∏' v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S},
    localEulerFactor (twistSpectrum (heckeLocalVal F χ v.1) (ext2Spectrum (α v.1)))
      (placeNorm F v.1) s

/-- Partial twisted exterior-cube `L`-function `L^S(s, R, ∧³ ⊗ ν)` (`[GiR]`, Paper §2.3 & §4.1). -/
def partialExt3L (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : SatakeFamily F n) (ν : HeckeChar F) (s : ℂ) : ℂ :=
  ∏' v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S},
    localEulerFactor (twistSpectrum (heckeLocalVal F ν v.1) (ext3Spectrum (α v.1)))
      (placeNorm F v.1) s

/-! ### 3. Meromorphic Continuation, Poles, and Units -/

/-- `L_ext` is a genuine Euler-product meromorphic continuation of a local factor family
`factor : {v ∉ S} → ℂ → ℂ` from a right half-plane `{Re(s) > σ₀}` (where the Euler product is
genuinely `Multipliable` — never silently defaulting to `1`!) to a connected open domain `U`
containing `{Re(s) > σ₀}` and `s₀`. -/
def IsEulerContinuationAt {F : Type*} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (factor : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} → ℂ → ℂ)
    (L_ext : ℂ → ℂ) (s₀ : ℂ) : Prop :=
  ∃ (σ₀ : ℝ) (U : Set ℂ),
    IsOpen U ∧ IsPreconnected U ∧ s₀ ∈ U ∧
    {s : ℂ | σ₀ < s.re} ⊆ U ∧
    MeromorphicOn L_ext U ∧
    ∀ s : ℂ, σ₀ < s.re →
      Multipliable (fun v => factor v s) ∧ L_ext s = ∏' v, factor v s

/-- Euler-product pole predicate: `L_ext` is a genuine `Multipliable` Euler continuation with
`meromorphicOrderAt L_ext s₀ < 0`. -/
def HasEulerPoleAt {F : Type*} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (factor : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} → ℂ → ℂ) (s₀ : ℂ) : Prop :=
  ∃ L_ext : ℂ → ℂ, IsEulerContinuationAt S factor L_ext s₀ ∧ meromorphicOrderAt L_ext s₀ < 0

/-- Local Euler factor family of `L^S(s, R, Sym² ⊗ χ)`. -/
def sym2LocalFactors (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F))) (α : SatakeFamily F n) (χ : HeckeChar F) :
    {v : HeightOneSpectrum (𝓞 F) // v ∉ S} → ℂ → ℂ :=
  fun v s => localEulerFactor (twistSpectrum (heckeLocalVal F χ v.1) (sym2Spectrum (α v.1)))
    (placeNorm F v.1) s

/-- Local Euler factor family of `L^S(s, R, ∧² ⊗ χ)`. -/
def ext2LocalFactors (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F))) (α : SatakeFamily F n) (χ : HeckeChar F) :
    {v : HeightOneSpectrum (𝓞 F) // v ∉ S} → ℂ → ℂ :=
  fun v s => localEulerFactor (twistSpectrum (heckeLocalVal F χ v.1) (ext2Spectrum (α v.1)))
    (placeNorm F v.1) s

/-- Local Euler factor family of `L^S(s, R, ∧³ ⊗ ν)`. -/
def ext3LocalFactors (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F))) (α : SatakeFamily F n) (ν : HeckeChar F) :
    {v : HeightOneSpectrum (𝓞 F) // v ∉ S} → ℂ → ℂ :=
  fun v s => localEulerFactor (twistSpectrum (heckeLocalVal F ν v.1) (ext3Spectrum (α v.1)))
    (placeNorm F v.1) s

/-- `L_ext` is a meromorphic continuation of `L` from a right half-plane `{Re(s) > σ₀}` to a
connected open domain `U ⊆ ℂ` containing `{Re(s) > σ₀}` and `s₀`. -/
def IsMeromorphicContinuationAt (L L_ext : ℂ → ℂ) (s₀ : ℂ) : Prop :=
  ∃ (σ₀ : ℝ) (U : Set ℂ),
    IsOpen U ∧ IsPreconnected U ∧ s₀ ∈ U ∧
    {s : ℂ | σ₀ < s.re} ⊆ U ∧
    MeromorphicOn L_ext U ∧
    ∀ s : ℂ, σ₀ < s.re → L_ext s = L s

/-- `L` has a pole at `s₀` (i.e. `meromorphicOrderAt L_ext s₀ < 0`). -/
def HasPoleAt (L : ℂ → ℂ) (s₀ : ℂ) : Prop :=
  ∃ L_ext : ℂ → ℂ, IsMeromorphicContinuationAt L L_ext s₀ ∧ meromorphicOrderAt L_ext s₀ < 0

/-- `L` has a simple pole at `s₀` (`meromorphicOrderAt L_ext s₀ = -1`). -/
def HasSimplePoleAt (L : ℂ → ℂ) (s₀ : ℂ) : Prop :=
  ∃ L_ext : ℂ → ℂ, IsMeromorphicContinuationAt L L_ext s₀ ∧
    meromorphicOrderAt L_ext s₀ = (-1 : ℤ)

/-- `L` is holomorphic at `s₀` (`0 ≤ meromorphicOrderAt L_ext s₀`). -/
def IsHolomorphicAt (L : ℂ → ℂ) (s₀ : ℂ) : Prop :=
  ∃ L_ext : ℂ → ℂ, IsMeromorphicContinuationAt L L_ext s₀ ∧
    (0 : WithTop ℤ) ≤ meromorphicOrderAt L_ext s₀

/-- `L` is a unit (holomorphic and nonvanishing) at `s₀` (`meromorphicOrderAt L_ext s₀ = 0`). -/
def IsUnitAt (L : ℂ → ℂ) (s₀ : ℂ) : Prop :=
  ∃ L_ext : ℂ → ℂ, IsMeromorphicContinuationAt L L_ext s₀ ∧
    meromorphicOrderAt L_ext s₀ = (0 : ℤ)

/-! ### 4. Concrete Compiled Examples and Identities -/

/-- Example 2.1: Exact local identity `L_v(s, Sym²) · L_v(s, ∧²) = L_v(s, R × R)` (Paper §2.3(2)). -/
theorem localEulerFactor_sym2_mul_ext2 {n : ℕ} (α : Fin n → ℂ) (q : ℕ) (s : ℂ) :
    localEulerFactor (sym2Spectrum α) q s * localEulerFactor (ext2Spectrum α) q s =
      localEulerFactor (rankinSpectrum α α) q s := by
  unfold localEulerFactor sym2Spectrum ext2Spectrum rankinSpectrum
  rw [← Multiset.prod_add, ← Multiset.map_add]
  congr 1
  -- Partition `Fin n × Fin n` into `{p.1 ≤ p.2}` and `{p.2 < p.1}` (bijecting `{p.1 < p.2}` via `Prod.swap`)
  have hdisj : Disjoint
      ((Finset.univ.product Finset.univ).filter fun p : Fin n × Fin n => p.1 ≤ p.2)
      ((Finset.univ.product Finset.univ).filter fun p : Fin n × Fin n => p.2 < p.1) := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    exact not_lt_of_ge h1 h2
  have hpart : (Finset.univ.product Finset.univ : Finset (Fin n × Fin n)) =
      Finset.disjUnion
        ((Finset.univ.product Finset.univ).filter fun p : Fin n × Fin n => p.1 ≤ p.2)
        ((Finset.univ.product Finset.univ).filter fun p : Fin n × Fin n => p.2 < p.1) hdisj := by
    ext p
    simp [le_or_gt]
  have hswap : (((Finset.univ.product Finset.univ).filter fun p : Fin n × Fin n => p.1 < p.2).val.map
        fun p : Fin n × Fin n => α p.1 * α p.2) =
      (((Finset.univ.product Finset.univ).filter fun p : Fin n × Fin n => p.2 < p.1).val.map
        fun p : Fin n × Fin n => α p.1 * α p.2) := by
    have himg : ((Finset.univ.product Finset.univ).filter fun p : Fin n × Fin n => p.2 < p.1) =
        ((Finset.univ.product Finset.univ).filter fun p : Fin n × Fin n => p.1 < p.2).image
          Prod.swap := by
      ext ⟨i, j⟩
      simp [Prod.swap]
    rw [himg, Finset.image_val_of_injOn (fun a _ b _ h => Prod.swap_injective h), Multiset.map_map]
    refine Multiset.map_congr rfl fun p _ => ?_
    simp [Function.comp_apply, mul_comm]
  rw [hswap, ← Multiset.map_add, ← Finset.disjUnion_val (h := hdisj), ← hpart]

/-- Example 2.2: For `n = 1`, `ext2Spectrum` and `ext3Spectrum` are empty, so
`partialExt2L = 1` and `partialExt3L = 1`, while `sym2Spectrum α = {α 0 * α 0}`. -/
theorem ext2Spectrum_one (α : Fin 1 → ℂ) : ext2Spectrum α = 0 := by
  unfold ext2Spectrum
  have hempty : ((Finset.univ.product Finset.univ : Finset (Fin 1 × Fin 1)).filter
      fun p => p.1 < p.2) = ∅ := by
    ext ⟨i, j⟩
    fin_cases i; fin_cases j; simp
  rw [hempty]; rfl

theorem ext3Spectrum_one (α : Fin 1 → ℂ) : ext3Spectrum α = 0 := by
  unfold ext3Spectrum
  have hempty : ((((Finset.univ.product Finset.univ).product Finset.univ :
      Finset ((Fin 1 × Fin 1) × Fin 1))).filter
      fun t => t.1.1 < t.1.2 ∧ t.1.2 < t.2) = ∅ := by
    ext ⟨⟨i, j⟩, k⟩
    fin_cases i; fin_cases j; fin_cases k; simp
  rw [hempty]; rfl

theorem partialExt2L_rank1 (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (α : SatakeFamily F 1) (χ : HeckeChar F) (s : ℂ) :
    partialExt2L F S α χ s = 1 := by
  unfold partialExt2L
  simp [ext2Spectrum_one, twistSpectrum, localEulerFactor]

theorem partialExt3L_rank1 (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (α : SatakeFamily F 1) (ν : HeckeChar F) (s : ℂ) :
    partialExt3L F S α ν s = 1 := by
  unfold partialExt3L
  simp [ext3Spectrum_one, twistSpectrum, localEulerFactor]

/-- Example 2.3: For `n = 6` (the paper), `sym2Spectrum` has 21 factors, `ext2Spectrum`
has 15 factors, and `ext3Spectrum` has 20 factors. -/
theorem sym2Spectrum_card_six (α : Fin 6 → ℂ) : (sym2Spectrum α).card = 21 := by
  unfold sym2Spectrum
  rw [Multiset.card_map]
  decide

theorem ext2Spectrum_card_six (α : Fin 6 → ℂ) : (ext2Spectrum α).card = 15 := by
  unfold ext2Spectrum
  rw [Multiset.card_map]
  decide

theorem ext3Spectrum_card_six (α : Fin 6 → ℂ) : (ext3Spectrum α).card = 20 := by
  unfold ext3Spectrum
  rw [Multiset.card_map]
  decide

/-- Example 2.4: Genuine meromorphic simple pole witness — the classical Riemann zeta function
`riemannZeta` satisfies `meromorphicOrderAt riemannZeta 1 = -1` (hence `HasSimplePoleAt` at `s = 1`). -/
theorem riemannZeta_hasSimplePoleAt_one :
    HasSimplePoleAt riemannZeta 1 := by
  have hres : Filter.Tendsto (fun z : ℂ => (z - 1) * riemannZeta z) (nhdsWithin 1 {1}ᶜ) (nhds 1) :=
    riemannZeta_residue_one
  have hana : AnalyticAt ℂ (Function.update (fun z => (z - 1) * riemannZeta z) 1 1) 1 := by
    refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      (continuousAt_update_same.mpr hres)
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hne : z ≠ 1 := hz
    exact (((differentiableAt_id.sub (differentiableAt_const 1)).mul
      (differentiableAt_riemannZeta hne)).congr_of_eventuallyEq
      (by filter_upwards [isOpen_ne.mem_nhds hne] with w hw; simp [Function.update, hw]))
  have heq : riemannZeta =ᶠ[nhdsWithin 1 {1}ᶜ]
      fun z => (z - 1) ^ (-1 : ℤ) * Function.update (fun w => (w - 1) * riemannZeta w) 1 1 z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hne : z ≠ 1 := hz
    have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hne
    simp [Function.update, hne, inv_mul_cancel_left₀ hsub]
  have h1 : MeromorphicAt (fun z : ℂ => (z - 1) ^ (-1 : ℤ)) 1 :=
    (analyticAt_id.sub analyticAt_const).meromorphicAt.zpow (-1)
  have h2 : MeromorphicAt (Function.update (fun w => (w - 1) * riemannZeta w) 1 1) 1 :=
    hana.meromorphicAt
  have hmer1 : MeromorphicAt riemannZeta 1 := (h1.mul h2).congr heq.symm
  refine ⟨riemannZeta, ⟨1, Set.univ, isOpen_univ, isPreconnected_univ, Set.mem_univ _,
    fun _ _ => Set.mem_univ _, ?_, fun _ _ => rfl⟩, ?_⟩
  · intro s _
    by_cases hs : s = 1
    · subst hs
      exact hmer1
    · have hdo : DifferentiableOn ℂ riemannZeta {1}ᶜ :=
        fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt
      exact (hdo.analyticAt (isOpen_ne.mem_nhds hs)).meromorphicAt
  · rw [meromorphicOrderAt_eq_int_iff hmer1]
    refine ⟨Function.update (fun w => (w - 1) * riemannZeta w) 1 1, hana, by simp, ?_⟩
    filter_upwards [heq] with z hz
    simpa [smul_eq_mul] using hz

end P102_1D.LFunctions
