-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import P102_1D.PartialLFunctions
public import Rank6BigImage.Defs.Spectra

@[expose] public section

/-!
# Virtual-List L-Function Pole-Order Calculus (The paper, Section 2.3)

Unconditional pure-Mathlib proofs bridging the virtual-list group ring `Rank6BigImage.VList ℂˣ`
(`ℤ[ℂˣ]`) directly to `localEulerFactor`, `Multipliable` partial Euler products, and
`meromorphicOrderAt` conservation on connected open domains in `ℂ`.

Main results proved here (completely proved, no custom axioms):
- `meromorphicOrderAt_eq_of_eq_on_halfPlane`: global meromorphic identity principle on any
  preconnected open set `U ⊆ ℂ` containing `{Re(s) > σ₀}` and `s₀`.
- `multiset_eq_of_vlist_sum_eq`: equality of sums of `vl (U i)` in `VList M` forces exact
  multiset equality `∑ i, U i = ∑ j, V j`.
- `localEulerFactor_prod_eq_of_vlist_sum_eq`: equality in `VList ℂˣ` yields exact equality of
  products of `localEulerFactor` at every place `v` and every `s ∈ ℂ`.
- `meromorphicOrderAt_sum_eq_of_local_prod_eq`: exact conservation of `∑ meromorphicOrderAt`
  at `s₀` whenever two finite products of `Multipliable` partial Euler products have equal local
  Euler factors outside `S`.
-/

noncomputable section

open Filter Finset Multiset IsDedekindDomain NumberField
open P102_1D.Automorphic P102_1D.LFunctions Rank6BigImage

namespace P102_1D.VirtualL

/-! ### 1. Global Meromorphic Identity Principle on Connected Domains -/

/-- If `F` and `G` are meromorphic on a preconnected open set `U ⊆ ℂ` containing `s₀` and a
right half-plane `{s : ℂ | σ₀ < s.re}`, and `F s = G s` for all `s` with `σ₀ < s.re`, then
`meromorphicOrderAt F s₀ = meromorphicOrderAt G s₀`. -/
theorem meromorphicOrderAt_eq_of_eq_on_halfPlane {F G : ℂ → ℂ} {U : Set ℂ} {σ₀ : ℝ} {s₀ : ℂ}
    (hF : MeromorphicOn F U) (hG : MeromorphicOn G U)
    (hU : IsPreconnected U) (hs₀ : s₀ ∈ U) (hhalf : {s : ℂ | σ₀ < s.re} ⊆ U)
    (heq : ∀ s : ℂ, σ₀ < s.re → F s = G s) :
    meromorphicOrderAt F s₀ = meromorphicOrderAt G s₀ := by
  let s₁ : ℂ := ⟨σ₀ + 1, 0⟩
  have hs₁_half : σ₀ < s₁.re := by simp [s₁]
  have hs₁_U : s₁ ∈ U := hhalf hs₁_half
  have hopen_half : IsOpen {s : ℂ | σ₀ < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hev_s₁ : (F - G) =ᶠ[nhdsWithin s₁ {s₁}ᶜ] (0 : ℂ → ℂ) := by
    have hnhds : {s : ℂ | σ₀ < s.re} ∈ nhds s₁ := hopen_half.mem_nhds hs₁_half
    filter_upwards [nhdsWithin_le_nhds hnhds] with s hs
    simp [Pi.sub_apply, heq s hs]
  have htop_s₁ : meromorphicOrderAt (F - G) s₁ = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr hev_s₁
  have htop_s₀ : meromorphicOrderAt (F - G) s₀ = ⊤ :=
    (hF.sub hG).meromorphicOrderAt_eq_top_of_isPreconnected hU hs₁_U hs₀ htop_s₁
  have hev_s₀ : (F - G) =ᶠ[nhdsWithin s₀ {s₀}ᶜ] (0 : ℂ → ℂ) :=
    meromorphicOrderAt_eq_top_iff.mp htop_s₀
  have hfg_s₀ : F =ᶠ[nhdsWithin s₀ {s₀}ᶜ] G := by
    filter_upwards [hev_s₀] with s hs
    exact sub_eq_zero.mp hs
  exact meromorphicOrderAt_congr hfg_s₀

/-! ### 2. Local Euler Factors and Virtual-List Conservation in `VList M` -/

theorem localEulerFactor_zero (q : ℕ) (s : ℂ) :
    localEulerFactor 0 q s = 1 := by
  simp [localEulerFactor]

theorem localEulerFactor_add (U V : Multiset ℂ) (q : ℕ) (s : ℂ) :
    localEulerFactor (U + V) q s = localEulerFactor U q s * localEulerFactor V q s := by
  simp [localEulerFactor, Multiset.map_add, Multiset.prod_add]

theorem localEulerFactor_sum {ι : Type*} (I : Finset ι) (U : ι → Multiset ℂ) (q : ℕ) (s : ℂ) :
    localEulerFactor (∑ i ∈ I, U i) q s = ∏ i ∈ I, localEulerFactor (U i) q s := by
  classical
  induction I using Finset.induction with
  | empty => simp [localEulerFactor_zero]
  | insert a I ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, localEulerFactor_add, ih]

theorem vl_coeff_eq_count {M : Type*} [CommGroup M] [DecidableEq M] (U : Multiset M) (x : M) :
    (vl U).coeff x = (U.count x : ℤ) := by
  induction U using Multiset.induction with
  | empty => simp [vl]
  | cons a s ih =>
    have hcons : vl (a ::ₘ s) = ch a + vl s := by simp [vl]
    rw [hcons, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih, Multiset.count_cons]
    have hch : (ch a).coeff x = if a = x then (1 : ℤ) else 0 := by
      simp [ch, MonoidAlgebra.of_apply, Finsupp.single_apply]
    rw [hch]
    by_cases h : a = x
    · subst h; simp [add_comm]
    · have h' : x ≠ a := Ne.symm h
      simp [h, h']

/-- Exact multiset recovery from an identity of positive sums of `vl` in `Rank6BigImage.VList M`. -/
theorem multiset_eq_of_vlist_sum_eq {M : Type*} [CommGroup M]
    {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (U : ι → Multiset M) (V : κ → Multiset M)
    (h : (∑ i ∈ I, vl (U i)) = ∑ j ∈ J, vl (V j)) :
    (∑ i ∈ I, U i) = ∑ j ∈ J, V j := by
  classical
  ext x
  have hx := congr_arg (fun f : VList M => f.coeff x) h
  have hsumI : (∑ i ∈ I, vl (U i)).coeff x = ((∑ i ∈ I, U i).count x : ℤ) := by
    clear h hx
    induction I using Finset.induction with
    | empty => simp
    | insert a A ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidAlgebra.coeff_add, Finsupp.add_apply,
        ih, vl_coeff_eq_count, Multiset.count_add, Nat.cast_add]
  have hsumJ : (∑ j ∈ J, vl (V j)).coeff x = ((∑ j ∈ J, V j).count x : ℤ) := by
    clear h hx hsumI
    induction J using Finset.induction with
    | empty => simp
    | insert a A ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidAlgebra.coeff_add, Finsupp.add_apply,
        ih, vl_coeff_eq_count, Multiset.count_add, Nat.cast_add]
  rw [hsumI, hsumJ] at hx
  exact_mod_cast hx

/-- Any identity of sums of `vl (U i)` in `Rank6BigImage.VList ℂˣ` produces an exact product
identity of `localEulerFactor` at every `q : ℕ` and `s : ℂ`. -/
theorem localEulerFactor_prod_eq_of_vlist_sum_eq
    {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (U : ι → Multiset ℂˣ) (V : κ → Multiset ℂˣ)
    (h : (∑ i ∈ I, vl (U i)) = ∑ j ∈ J, vl (V j))
    (q : ℕ) (s : ℂ) :
    (∏ i ∈ I, localEulerFactor ((U i).map Units.val) q s) =
      ∏ j ∈ J, localEulerFactor ((V j).map Units.val) q s := by
  classical
  have hm := multiset_eq_of_vlist_sum_eq I J U V h
  have hmapI : (∑ i ∈ I, (U i).map Units.val) = (∑ i ∈ I, U i).map Units.val := by
    clear h hm
    induction I using Finset.induction with
    | empty => simp
    | insert a A ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, ih]
  have hmapJ : (∑ j ∈ J, (V j).map Units.val) = (∑ j ∈ J, V j).map Units.val := by
    clear h hm hmapI
    induction J using Finset.induction with
    | empty => simp
    | insert a A ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, ih]
  rw [← localEulerFactor_sum I (fun i => (U i).map Units.val) q s,
      ← localEulerFactor_sum J (fun j => (V j).map Units.val) q s,
      hmapI, hmapJ, hm]

/-! ### 3. Conservation of Meromorphic Order Across Partial Euler Product Identities -/

theorem tprod_finset_prod {α ι : Type*} (I : Finset ι) (f : ι → α → ℂ)
    (hf : ∀ i ∈ I, Multipliable (f i)) :
    (∏ i ∈ I, ∏' a, f i a) = ∏' a, ∏ i ∈ I, f i a := by
  classical
  induction I using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, tprod_one]
  | insert i I hi ih =>
    have hfi : Multipliable (f i) := hf i (Finset.mem_insert_self i I)
    have hfI : ∀ j ∈ I, Multipliable (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hprodI : Multipliable (fun a => ∏ j ∈ I, f j a) := by
      clear hi ih hfi hf
      induction I using Finset.induction with
      | empty => exact multipliable_one
      | insert j J hj ihJ =>
        have hfj := hfI j (Finset.mem_insert_self j J)
        have hfJ := ihJ (fun k hk => hfI k (Finset.mem_insert_of_mem hk))
        simpa only [Finset.prod_insert hj] using hfj.mul hfJ
    rw [Finset.prod_insert hi, ih hfI, ← hfi.tprod_mul hprodI]
    congr 1
    ext a
    rw [Finset.prod_insert hi]

/-- Global Pole-Order Conservation Law (the paper §2.3):
Given finite families of partial `L`-functions `F i` (`i ∈ I`) and `G j` (`j ∈ J`) meromorphic on
a common preconnected open domain `U ⊆ ℂ` containing `s₀` and `{Re(s) > σ₀}`, each matching a
`Multipliable` Euler product outside `S` on `{Re(s) > σ₀}`: if the products of their local Euler
factors agree at every `v ∉ S` on `{Re(s) > σ₀}`, then the sums of their meromorphic orders at
`s₀` are equal! -/
theorem meromorphicOrderAt_sum_eq_of_local_prod_eq
    {F : Type*} [Field F] [NumberField F]
    {S : Finset (HeightOneSpectrum (𝓞 F))}
    {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (f : ι → {v : HeightOneSpectrum (𝓞 F) // v ∉ S} → ℂ → ℂ)
    (g : κ → {v : HeightOneSpectrum (𝓞 F) // v ∉ S} → ℂ → ℂ)
    (LF : ι → ℂ → ℂ) (LG : κ → ℂ → ℂ)
    {U : Set ℂ} {σ₀ : ℝ} {s₀ : ℂ}
    (hU : IsPreconnected U) (hs₀ : s₀ ∈ U) (hhalf : {s : ℂ | σ₀ < s.re} ⊆ U)
    (hLF_mero : ∀ i ∈ I, MeromorphicOn (LF i) U)
    (hLG_mero : ∀ j ∈ J, MeromorphicOn (LG j) U)
    (hLF_euler : ∀ i ∈ I, ∀ s : ℂ, σ₀ < s.re →
      Multipliable (fun v => f i v s) ∧ LF i s = ∏' v, f i v s)
    (hLG_euler : ∀ j ∈ J, ∀ s : ℂ, σ₀ < s.re →
      Multipliable (fun v => g j v s) ∧ LG j s = ∏' v, g j v s)
    (hloc : ∀ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}, ∀ s : ℂ, σ₀ < s.re →
      (∏ i ∈ I, f i v s) = ∏ j ∈ J, g j v s) :
    (∑ i ∈ I, meromorphicOrderAt (LF i) s₀) = ∑ j ∈ J, meromorphicOrderAt (LG j) s₀ := by
  have hprodF_mero : MeromorphicOn (fun s => ∏ i ∈ I, LF i s) U :=
    fun s hs => MeromorphicAt.fun_prod (fun i hi => hLF_mero i hi s hs)
  have hprodG_mero : MeromorphicOn (fun s => ∏ j ∈ J, LG j s) U :=
    fun s hs => MeromorphicAt.fun_prod (fun j hj => hLG_mero j hj s hs)
  have heq : ∀ s : ℂ, σ₀ < s.re → (∏ i ∈ I, LF i s) = ∏ j ∈ J, LG j s := by
    intro s hs
    have h1 : (∏ i ∈ I, LF i s) = ∏ i ∈ I, ∏' v, f i v s :=
      Finset.prod_congr rfl fun i hi => (hLF_euler i hi s hs).2
    have h2 : (∏ j ∈ J, LG j s) = ∏ j ∈ J, ∏' v, g j v s :=
      Finset.prod_congr rfl fun j hj => (hLG_euler j hj s hs).2
    rw [h1, h2,
      tprod_finset_prod I (fun i v => f i v s) (fun i hi => (hLF_euler i hi s hs).1),
      tprod_finset_prod J (fun j v => g j v s) (fun j hj => (hLG_euler j hj s hs).1)]
    congr 1
    ext v
    exact hloc v s hs
  have hord := meromorphicOrderAt_eq_of_eq_on_halfPlane hprodF_mero hprodG_mero hU hs₀ hhalf heq
  rw [meromorphicOrderAt_fun_prod (fun i hi => hLF_mero i hi s₀ hs₀),
      meromorphicOrderAt_fun_prod (fun j hj => hLG_mero j hj s₀ hs₀)] at hord
  exact hord

/-- Convenience corollary for two single `L`-functions (e.g. `Sym² · ∧² = R × R`):
if `f₁ * f₂ = g` locally outside `S`, then `ord(F₁) + ord(F₂) = ord(G)` at `s₀`. -/
theorem meromorphicOrderAt_add_eq_of_local_mul_eq
    {F : Type*} [Field F] [NumberField F]
    {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f₁ f₂ g : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} → ℂ → ℂ)
    (LF₁ LF₂ LG : ℂ → ℂ)
    {U : Set ℂ} {σ₀ : ℝ} {s₀ : ℂ}
    (hU : IsPreconnected U) (hs₀ : s₀ ∈ U) (hhalf : {s : ℂ | σ₀ < s.re} ⊆ U)
    (h1 : MeromorphicOn LF₁ U) (h2 : MeromorphicOn LF₂ U) (hg : MeromorphicOn LG U)
    (he1 : ∀ s : ℂ, σ₀ < s.re → Multipliable (fun v => f₁ v s) ∧ LF₁ s = ∏' v, f₁ v s)
    (he2 : ∀ s : ℂ, σ₀ < s.re → Multipliable (fun v => f₂ v s) ∧ LF₂ s = ∏' v, f₂ v s)
    (heg : ∀ s : ℂ, σ₀ < s.re → Multipliable (fun v => g v s) ∧ LG s = ∏' v, g v s)
    (hloc : ∀ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}, ∀ s : ℂ, σ₀ < s.re →
      f₁ v s * f₂ v s = g v s) :
    meromorphicOrderAt LF₁ s₀ + meromorphicOrderAt LF₂ s₀ = meromorphicOrderAt LG s₀ := by
  have hmul_mero : MeromorphicOn (fun s => LF₁ s * LF₂ s) U :=
    fun s hs => (h1 s hs).mul (h2 s hs)
  have heq : ∀ s : ℂ, σ₀ < s.re → LF₁ s * LF₂ s = LG s := by
    intro s hs
    rw [(he1 s hs).2, (he2 s hs).2, (heg s hs).2, ← (he1 s hs).1.tprod_mul (he2 s hs).1]
    congr 1; ext v; exact hloc v s hs
  have hord := meromorphicOrderAt_eq_of_eq_on_halfPlane hmul_mero hg hU hs₀ hhalf heq
  change meromorphicOrderAt (LF₁ * LF₂) s₀ = meromorphicOrderAt LG s₀ at hord
  rw [meromorphicOrderAt_mul (h1 s₀ hs₀) (h2 s₀ hs₀)] at hord
  exact hord

/-- The standard right half-plane `{s : ℂ | (1 / 2 : ℝ) < s.re}` is open and preconnected,
and contains every real `s ≥ 1`. -/
def rightHalfPlane : Set ℂ := {s : ℂ | (1 / 2 : ℝ) < s.re}

theorem isOpen_rightHalfPlane : IsOpen rightHalfPlane :=
  isOpen_lt continuous_const Complex.continuous_re

theorem isPreconnected_rightHalfPlane : IsPreconnected rightHalfPlane := by
  have hconv : Convex ℝ rightHalfPlane := by
    intro x hx y hy a b ha hb hab
    simp only [rightHalfPlane, Set.mem_ofPred_eq] at hx hy ⊢
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    by_cases ha0 : a = 0
    · nlinarith
    · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith
  exact hconv.isPreconnected

theorem mem_rightHalfPlane_of_one_le {r : ℝ} (hr : 1 ≤ r) : (r : ℂ) ∈ rightHalfPlane := by
  simp only [rightHalfPlane, Set.mem_ofPred_eq, Complex.ofReal_re]
  linarith

theorem halfPlane_subset_rightHalfPlane {σ₀ : ℝ} (hσ : (1 / 2 : ℝ) ≤ σ₀) :
    {s : ℂ | σ₀ < s.re} ⊆ rightHalfPlane := fun _ hs => lt_of_le_of_lt hσ hs

end P102_1D.VirtualL
