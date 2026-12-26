-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import P102_1D.AutomorphicGL
public import P102_1D.PartialLFunctions
public import Rank6BigImage.Proofs.Spectra
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

/-!
# Pure-Mathlib Contragredient, Exterior-Square, and Number-Field Helpers

Unconditional lemmas (completely proved, no custom axioms):
- `contragredientSubmodule_involutive` and `contragredientSubmodule_twist`;
- `ext2Spectrum_eq_wedge2_fin4`: exact identification of `ext2Spectrum (fun i => (α i : ℂ))` with
  `(wedge 2 (Multiset.ofList (List.ofFn α))).map Units.val` in rank 4;
- `exists_ideleNorm_gt_one`: existence of an idele `z` with `1 < ideleNorm F z`;
- `exists_place_not_mem`: every number field `F` has infinitely many finite places;
- `isGalois_of_finrank_two`: every quadratic extension of characteristic-zero fields is Galois.
-/

noncomputable section

open Finset Multiset IsDedekindDomain NumberField
open P102_1D.Automorphic P102_1D.LFunctions Rank6BigImage

namespace P102_1D.AutoHelpers

/-! ### 1. Contragredient Involution on Submodules -/

theorem invTransposeGL_involutive {R : Type*} [CommRing R] {n : ℕ} (g : GL (Fin n) R) :
    invTransposeGL (invTransposeGL g) = g := by
  apply Units.ext
  have h : ((g : Matrix (Fin n) (Fin n) R))⁻¹.transpose * (g : Matrix (Fin n) (Fin n) R).transpose = 1 :=
    (invTransposeGL g).val_inv
  simp only [invTransposeGL]
  rw [Matrix.inv_eq_right_inv h, Matrix.transpose_transpose]

theorem contragredientForm_involutive {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (φ : AdelicGL F n → ℂ) :
    contragredientForm (contragredientForm φ) = φ := by
  ext ⟨g₁, g₂⟩
  change φ (invTransposeGL (invTransposeGL g₁), invTransposeGL (invTransposeGL g₂)) = φ (g₁, g₂)
  rw [invTransposeGL_involutive, invTransposeGL_involutive]

theorem contragredientSubmodule_involutive {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (V : Submodule ℂ (AdelicGL F n → ℂ)) :
    contragredientSubmodule (contragredientSubmodule V) = V := by
  unfold contragredientSubmodule
  ext φ
  simp only [Submodule.mem_map, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · rintro ⟨ψ, ⟨χ, hχ, rfl⟩, rfl⟩
    rwa [contragredientForm_involutive]
  · intro hφ
    exact ⟨contragredientForm φ, ⟨φ, hφ, rfl⟩, contragredientForm_involutive φ⟩

theorem detAdelic_invTranspose {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (g : AdelicGL F n) :
    detAdelic F n (invTransposeGL g.1, invTransposeGL g.2) = (detAdelic F n g)⁻¹ := by
  apply Prod.ext <;> apply Units.ext <;> simp [detAdelic, invTransposeGL, Matrix.det_transpose]

theorem contragredientForm_twistForm {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (χ : HeckeChar F) (φ : AdelicGL F n → ℂ) :
    contragredientForm (twistForm χ φ) = twistForm χ.inv (contragredientForm φ) := by
  ext ⟨g₁, g₂⟩
  unfold contragredientForm twistForm
  have hdet := detAdelic_invTranspose (F := F) (n := n) (g₁, g₂)
  change (χ (detAdelic F n (invTransposeGL g₁, invTransposeGL g₂)) : ℂ) *
      φ (invTransposeGL g₁, invTransposeGL g₂) =
    (χ.inv (detAdelic F n (g₁, g₂)) : ℂ) * φ (invTransposeGL g₁, invTransposeGL g₂)
  rw [hdet, map_inv]
  rfl

theorem contragredientSubmodule_twist {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (χ : HeckeChar F) (V : Submodule ℂ (AdelicGL F n → ℂ)) :
    contragredientSubmodule (twistSubmodule χ V) = twistSubmodule χ.inv (contragredientSubmodule V) := by
  unfold contragredientSubmodule twistSubmodule
  ext φ
  simp only [Submodule.mem_map, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · rintro ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩
    exact ⟨contragredientForm ψ, ⟨ψ, hψ, rfl⟩, (contragredientForm_twistForm χ ψ).symm⟩
  · rintro ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩
    exact ⟨twistForm χ ψ, ⟨ψ, hψ, rfl⟩, contragredientForm_twistForm χ ψ⟩

/-! ### 2. Rank-4 `ext2Spectrum = wedge 2` on Units -/

theorem ext2Spectrum_eq_wedge2_fin4 (α : Fin 4 → ℂˣ) :
    ext2Spectrum (fun i => (α i : ℂ)) =
      (wedge 2 (Multiset.ofList (List.ofFn α))).map Units.val := by
  have hfin : ((Finset.univ.product Finset.univ).filter fun p : Fin 4 × Fin 4 => p.1 < p.2) =
      {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
  have hval : ({(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4)).val =
      (0, 1) ::ₘ (0, 2) ::ₘ (0, 3) ::ₘ (1, 2) ::ₘ (1, 3) ::ₘ (2, 3) ::ₘ 0 := by decide
  have hlist : Multiset.ofList (List.ofFn α) = α 0 ::ₘ α 1 ::ₘ α 2 ::ₘ α 3 ::ₘ 0 := by
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.reduceSucc]
    rfl
  have hw0 : ∀ s : Multiset ℂˣ, wedge 0 s = {1} := fun s => by simp [wedge]
  have hw1 : ∀ (a : ℂˣ) (s : Multiset ℂˣ), wedge 1 (a ::ₘ s) = a ::ₘ wedge 1 s := fun a s => by
    rw [Rank6BigImage.SpectraAux.wedge_succ_cons, hw0]
    simp only [Multiset.map_singleton, mul_one]
    rw [add_comm]
    exact Multiset.singleton_add a (wedge 1 s)
  have hw1_0 : wedge 1 (0 : Multiset ℂˣ) = 0 := by
    simp [wedge, Multiset.powersetCard_zero_right]
  have hw2_0 : wedge 2 (0 : Multiset ℂˣ) = 0 := by
    simp [wedge, Multiset.powersetCard_zero_right]
  unfold ext2Spectrum
  rw [hfin, hval, hlist,
    Rank6BigImage.SpectraAux.wedge_succ_cons, Rank6BigImage.SpectraAux.wedge_succ_cons,
    Rank6BigImage.SpectraAux.wedge_succ_cons, Rank6BigImage.SpectraAux.wedge_succ_cons,
    hw2_0, hw1, hw1, hw1, hw1, hw1, hw1, hw1_0]
  simp only [Multiset.map_add, Multiset.map_cons, Multiset.map_zero, Units.val_mul,
    zero_add, add_zero]
  simp only [← Multiset.singleton_add, add_zero]
  ac_rfl

/-! ### 3. Number-Field Idele Norm & Infinitude of Finite Places -/

/-- Every number field `F` has an idele `z` with `1 < ideleNorm F z` (take `2` at an infinite place). -/
theorem exists_ideleNorm_gt_one (F : Type*) [Field F] [NumberField F] :
    ∃ z : IdeleGroup F, 1 < ideleNorm F z := by
  classical
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hchar : CharZero v₀.Completion :=
    charZero_of_injective_algebraMap (algebraMap F v₀.Completion).injective
  have h2_ne : (2 : v₀.Completion) ≠ 0 := two_ne_zero
  let u2 : (v₀.Completion)ˣ := Units.mk0 (2 : v₀.Completion) h2_ne
  refine ⟨localInfIdele F v₀ u2, ?_⟩
  unfold ideleNorm localInfIdele
  have hfin1 : (∏' v : HeightOneSpectrum (𝓞 F), finPlaceAbs F v ((1 : (FinAdeles F)ˣ).val v)) = 1 := by
    have hall : ∀ v : HeightOneSpectrum (𝓞 F), finPlaceAbs F v ((1 : (FinAdeles F)ˣ).val v) = 1 := by
      intro v
      have hv1 : Valued.v (1 : v.adicCompletion F) = 1 := _root_.map_one _
      change finPlaceAbs F v (1 : v.adicCompletion F) = 1
      unfold finPlaceAbs
      have hne : Valued.v (1 : v.adicCompletion F) ≠ 0 := by rw [hv1]; exact one_ne_zero
      simp only [hne, ↓reduceDIte]
      have hunz : WithZero.unzero hne = (1 : Multiplicative ℤ) := by
        apply WithZero.coe_injective
        rw [WithZero.coe_unzero, hv1]; rfl
      rw [hunz, toAdd_one, zpow_zero]
    have hfun : (fun v : HeightOneSpectrum (𝓞 F) => finPlaceAbs F v ((1 : (FinAdeles F)ˣ).val v)) =
        fun _ => (1 : ℝ) := funext hall
    rw [hfun, tprod_one]
  rw [hfin1, mul_one]
  have hprod : (∏ w : InfinitePlace F, infPlaceAbs F w (if h : w = v₀ then h ▸ (u2 : v₀.Completion) else 1)) =
      infPlaceAbs F v₀ (u2 : v₀.Completion) := by
    rw [Finset.prod_eq_single v₀]
    · simp
    · intro w _ hw
      simp only [hw, ↓reduceDIte, infPlaceAbs, norm_one, one_pow, ite_self]
    · intro h; exact absurd (Finset.mem_univ v₀) h
  change 1 < ∏ w : InfinitePlace F, infPlaceAbs F w (if h : w = v₀ then h ▸ (u2 : v₀.Completion) else 1)
  rw [hprod]
  unfold infPlaceAbs u2
  have hnorm2 : ‖(2 : v₀.Completion)‖ = 2 := by
    have h2 : (2 : v₀.Completion) = (WithAbs.toAbs v₀.1 (2 : F) : v₀.Completion) := by
      have hm : (algebraMap F v₀.Completion) (2 : F) = (2 : v₀.Completion) := map_ofNat _ 2
      exact hm.symm
    rw [h2, InfinitePlace.Completion.norm_coe]
    change v₀ (2 : F) = 2
    rw [← InfinitePlace.norm_embedding_eq v₀ (2 : F), map_ofNat]
    norm_num
  by_cases hr : v₀.IsReal
  · simp [hr, hnorm2]
  · simp [hr, hnorm2]

/-- Every number field `F` has infinitely many finite places (`∀ S, ∃ v, v ∉ S`). -/
theorem exists_place_not_mem (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ v : HeightOneSpectrum (𝓞 F), v ∉ S := by
  classical
  let N : ℕ := S.sup (placeNorm F) + 2
  obtain ⟨p, hpN, hp_prime⟩ := Nat.exists_infinite_primes N
  have hp_ne : ((p : ℤ) : 𝓞 F) ≠ 0 := by
    intro h0
    have h1 : (p : ℕ) = 0 := by exact_mod_cast h0
    exact hp_prime.ne_zero h1
  have hproper : Ideal.span {((p : ℤ) : 𝓞 F)} ≠ ⊤ := by
    intro htop
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
    rcases htop with ⟨x, hx⟩
    have hx' : (1 : 𝓞 F) = algebraMap ℤ (𝓞 F) (p : ℤ) * x := by simpa using hx
    have hnorm := congr_arg (Algebra.norm ℤ) hx'
    rw [_root_.map_mul, _root_.map_one, Algebra.norm_algebraMap] at hnorm
    have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
    have hrank : Module.finrank ℤ (𝓞 F) = Module.finrank ℚ F :=
      NumberField.RingOfIntegers.rank F
    have hdvd : (p : ℤ) ∣ (1 : ℤ) := by
      refine ⟨(p : ℤ) ^ (Module.finrank ℤ (𝓞 F) - 1) * Algebra.norm ℤ x, ?_⟩
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
      exact hnorm
    exact hp_prime.not_dvd_one (Int.natCast_dvd_natCast.mp hdvd)
  obtain ⟨P, hPmax, hPsp⟩ := Ideal.exists_le_maximal (Ideal.span {((p : ℤ) : 𝓞 F)}) hproper
  have hPne0 : P ≠ ⊥ := by
    intro hbot
    rw [hbot] at hPsp
    have hmem : ((p : ℤ) : 𝓞 F) ∈ (⊥ : Ideal (𝓞 F)) := hPsp (Ideal.subset_span (Set.mem_singleton _))
    rw [Ideal.mem_bot] at hmem
    exact hp_ne hmem
  let v : HeightOneSpectrum (𝓞 F) := ⟨P, hPmax.isPrime, hPne0⟩
  refine ⟨v, fun hvS => ?_⟩
  have hp_mem : ((p : ℤ) : 𝓞 F) ∈ v.asIdeal := hPsp (Ideal.subset_span (Set.mem_singleton _))
  have hp_char : (p : 𝓞 F ⧸ v.asIdeal) = 0 := by
    have hmk : Ideal.Quotient.mk v.asIdeal ((p : ℤ) : 𝓞 F) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hp_mem
    simpa using hmk
  have hfin : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient hPne0
  have hnt : Nontrivial (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.nontrivial_iff.mpr hPmax.ne_top
  have hfp : Fact p.Prime := ⟨hp_prime⟩
  have hcharP : CharP (𝓞 F ⧸ v.asIdeal) p := by
    refine ⟨fun n => ⟨fun hn => ?_, fun ⟨k, hk⟩ => by rw [hk, Nat.cast_mul, hp_char, zero_mul]⟩⟩
    by_contra hndvd
    have hcop : Nat.Coprime p n := hp_prime.coprime_iff_not_dvd.mpr hndvd
    have hbez : ((Nat.gcd p n : ℕ) : 𝓞 F ⧸ v.asIdeal) = 0 := by
      have h1 := congr_arg (Int.cast (R := 𝓞 F ⧸ v.asIdeal)) (Nat.gcd_eq_gcd_ab p n)
      simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, hp_char, hn, zero_mul, add_zero] at h1
      exact h1
    rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    exact one_ne_zero hbez
  let _ : Algebra (ZMod p) (𝓞 F ⧸ v.asIdeal) := ZMod.algebra (𝓞 F ⧸ v.asIdeal) p
  have _ : Module.Finite (ZMod p) (𝓞 F ⧸ v.asIdeal) := Module.Finite.of_finite
  have hcard : Nat.card (𝓞 F ⧸ v.asIdeal) = p ^ Module.finrank (ZMod p) (𝓞 F ⧸ v.asIdeal) := by
    simpa [ZMod.card] using Module.natCard_eq_pow_finrank (K := ZMod p) (V := 𝓞 F ⧸ v.asIdeal)
  have hdim_pos : 0 < Module.finrank (ZMod p) (𝓞 F ⧸ v.asIdeal) :=
    Module.finrank_pos
  have hple : p ≤ placeNorm F v := by
    unfold placeNorm
    rw [hcard]
    exact Nat.le_self_pow (Nat.ne_of_gt hdim_pos) p
  have hle_sup : placeNorm F v ≤ S.sup (placeNorm F) := Finset.le_sup (f := placeNorm F) hvS
  omega

/-! ### 4. Every Quadratic Extension in Characteristic Zero is Galois -/

theorem isGalois_of_finrank_two (F L : Type*) [Field F] [CharZero F] [Field L] [Algebra F L]
    (h2 : Module.finrank F L = 2) : IsGalois F L := by
  have _ : FiniteDimensional F L := Module.finite_of_finrank_eq_succ h2
  have _ : Algebra.IsSeparable F L := inferInstance
  have hnorm : Normal F L := by
    refine ⟨fun x => ?_⟩
    have hdeg_le : (minpoly F x).natDegree ≤ 2 := by
      have h1 : (minpoly F x).natDegree = Module.finrank F (IntermediateField.adjoin F ({x} : Set L)) := by
        rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral x)]
      rw [h1, ← h2]
      exact Submodule.finrank_le (IntermediateField.adjoin F ({x} : Set L)).toSubmodule
    have hmonic : (minpoly F x).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
    have hdeg_pos : 0 < (minpoly F x).natDegree := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral x)
    -- Any monic polynomial of degree 1 or 2 with a root `x` in `L` splits over `L`!
    have hroot : Polynomial.aeval x (minpoly F x) = 0 := minpoly.aeval F x
    have hmap_root : ((minpoly F x).map (algebraMap F L)).IsRoot x := by
      rw [Polynomial.IsRoot, Polynomial.eval_map]
      exact hroot
    have hmap_deg : ((minpoly F x).map (algebraMap F L)).natDegree = (minpoly F x).natDegree :=
      Polynomial.natDegree_map_eq_of_injective (algebraMap F L).injective _
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hmap_root
    have hq_ne : q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hq
      exact (hmonic.map (algebraMap F L)).ne_zero hq
    have hq_deg : q.natDegree ≤ 1 := by
      have hmul := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero x) hq_ne
      rw [← hq, hmap_deg, Polynomial.natDegree_X_sub_C] at hmul
      omega
    have hq_monic : q.Monic := by
      have hm1 : ((minpoly F x).map (algebraMap F L)).Monic := hmonic.map (algebraMap F L)
      rw [hq] at hm1
      exact (Polynomial.monic_X_sub_C x).of_mul_monic_left hm1
    rw [hq]
    exact (Polynomial.Splits.of_natDegree_le_one_of_monic
        (by simp : (Polynomial.X - Polynomial.C x).natDegree ≤ 1) (Polynomial.monic_X_sub_C x)).mul
      (Polynomial.Splits.of_natDegree_le_one_of_monic hq_deg hq_monic)
  exact ⟨⟩

end P102_1D.AutoHelpers
