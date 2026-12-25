-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import P102_1D.Section3_Rank4
public import P102_1D.TheoremB_Helpers

@[expose] public section

/-!
# Rank-6 Exterior-Power Spectrum Identities & Proposition 3.2 in Rank 6

Unconditional proofs (completely proved, no custom axioms):
- `ext2Spectrum_eq_wedge2_fin6`, `sym2Spectrum_eq_sym2L_fin6`, `ext3Spectrum_eq_wedge3_fin6`:
  exact identifications of `ext2Spectrum`, `sym2Spectrum`, `ext3Spectrum` on `Fin 6 → ℂˣ` with
  `Rank6BigImage`'s `wedge 2`, `sym2L`, `wedge 3`;
- `prop3_2_rank6_ordinary_multiplier`: The paper, Proposition 3.2 in rank `n = 6`
  (needed in §8.2 to exclude `2 + 4` with self-dual 4-block and `2 + 2 + 2` with equal/related
  plane determinants).
-/

noncomputable section

open Finset IsDedekindDomain NumberField
open P102_1D.Automorphic P102_1D.LFunctions P102_1D.VirtualL P102_1D.External
  P102_1D.Helpers P102_1D.Transfer P102_1D.AutoHelpers P102_1D.Section3
  P102_1D.TheoremBHelpers Rank6BigImage

namespace P102_1D.Rank6Spectra

/-! ### 1. Exact Identification of `ext2`, `sym2`, `ext3` on `Fin 6 → ℂˣ` -/

theorem ext2Spectrum_eq_wedge2_fin6 (α : Fin 6 → ℂˣ) :
    ext2Spectrum (fun i => (α i : ℂ)) =
      (wedge 2 (Multiset.ofList (List.ofFn α))).map Units.val := by
  have hfin : ((Finset.univ.product Finset.univ).filter fun p : Fin 6 × Fin 6 => p.1 < p.2) =
      {(0, 1), (0, 2), (0, 3), (0, 4), (0, 5),
       (1, 2), (1, 3), (1, 4), (1, 5),
       (2, 3), (2, 4), (2, 5),
       (3, 4), (3, 5), (4, 5)} := by decide
  have hval : ({(0, 1), (0, 2), (0, 3), (0, 4), (0, 5),
       (1, 2), (1, 3), (1, 4), (1, 5),
       (2, 3), (2, 4), (2, 5),
       (3, 4), (3, 5), (4, 5)} : Finset (Fin 6 × Fin 6)).val =
      (0, 1) ::ₘ (0, 2) ::ₘ (0, 3) ::ₘ (0, 4) ::ₘ (0, 5) ::ₘ
      (1, 2) ::ₘ (1, 3) ::ₘ (1, 4) ::ₘ (1, 5) ::ₘ
      (2, 3) ::ₘ (2, 4) ::ₘ (2, 5) ::ₘ
      (3, 4) ::ₘ (3, 5) ::ₘ (4, 5) ::ₘ 0 := by decide
  have hlist : Multiset.ofList (List.ofFn α) =
      α 0 ::ₘ α 1 ::ₘ α 2 ::ₘ α 3 ::ₘ α 4 ::ₘ α 5 ::ₘ 0 := by
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.reduceSucc]
    rfl
  have hw0 : ∀ s : Multiset ℂˣ, wedge 0 s = {1} := fun s => by simp [wedge]
  have hw1 : ∀ (a : ℂˣ) (s : Multiset ℂˣ), wedge 1 (a ::ₘ s) = a ::ₘ wedge 1 s := fun a s => by
    rw [Rank6BigImage.SpectraAux.wedge_succ_cons, hw0]
    simp only [Multiset.map_singleton, mul_one]; rw [add_comm]; exact Multiset.singleton_add a _
  have hw1_0 : wedge 1 (0 : Multiset ℂˣ) = 0 := by simp [wedge, Multiset.powersetCard_zero_right]
  have hw2_0 : wedge 2 (0 : Multiset ℂˣ) = 0 := by simp [wedge, Multiset.powersetCard_zero_right]
  unfold ext2Spectrum
  rw [hfin, hval, hlist,
    Rank6BigImage.SpectraAux.wedge_succ_cons, Rank6BigImage.SpectraAux.wedge_succ_cons,
    Rank6BigImage.SpectraAux.wedge_succ_cons, Rank6BigImage.SpectraAux.wedge_succ_cons,
    Rank6BigImage.SpectraAux.wedge_succ_cons, Rank6BigImage.SpectraAux.wedge_succ_cons,
    hw2_0, hw1, hw1, hw1, hw1, hw1, hw1, hw1, hw1, hw1, hw1, hw1, hw1, hw1, hw1, hw1, hw1_0]
  simp only [Multiset.map_add, Multiset.map_cons, Multiset.map_zero, Units.val_mul,
    zero_add, add_zero]
  simp only [← Multiset.singleton_add, add_zero]
  abel

theorem sym2Spectrum_eq_sym2L_fin6 (α : Fin 6 → ℂˣ) :
    sym2Spectrum (fun i => (α i : ℂ)) =
      (sym2L (Multiset.ofList (List.ofFn α))).map Units.val := by
  have hfin : ((Finset.univ.product Finset.univ).filter fun p : Fin 6 × Fin 6 => p.1 ≤ p.2) =
      {(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5),
       (1, 1), (1, 2), (1, 3), (1, 4), (1, 5),
       (2, 2), (2, 3), (2, 4), (2, 5),
       (3, 3), (3, 4), (3, 5),
       (4, 4), (4, 5), (5, 5)} := by decide
  have hval : ({(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5),
       (1, 1), (1, 2), (1, 3), (1, 4), (1, 5),
       (2, 2), (2, 3), (2, 4), (2, 5),
       (3, 3), (3, 4), (3, 5),
       (4, 4), (4, 5), (5, 5)} : Finset (Fin 6 × Fin 6)).val =
      (0, 0) ::ₘ (0, 1) ::ₘ (0, 2) ::ₘ (0, 3) ::ₘ (0, 4) ::ₘ (0, 5) ::ₘ
      (1, 1) ::ₘ (1, 2) ::ₘ (1, 3) ::ₘ (1, 4) ::ₘ (1, 5) ::ₘ
      (2, 2) ::ₘ (2, 3) ::ₘ (2, 4) ::ₘ (2, 5) ::ₘ
      (3, 3) ::ₘ (3, 4) ::ₘ (3, 5) ::ₘ
      (4, 4) ::ₘ (4, 5) ::ₘ (5, 5) ::ₘ 0 := by decide
  unfold sym2L
  rw [Multiset.map_add, ← ext2Spectrum_eq_wedge2_fin6 α]
  have hext_fin : ((Finset.univ.product Finset.univ).filter fun p : Fin 6 × Fin 6 => p.1 < p.2) =
      {(0, 1), (0, 2), (0, 3), (0, 4), (0, 5),
       (1, 2), (1, 3), (1, 4), (1, 5),
       (2, 3), (2, 4), (2, 5),
       (3, 4), (3, 5), (4, 5)} := by decide
  have hext_val : ({(0, 1), (0, 2), (0, 3), (0, 4), (0, 5),
       (1, 2), (1, 3), (1, 4), (1, 5),
       (2, 3), (2, 4), (2, 5),
       (3, 4), (3, 5), (4, 5)} : Finset (Fin 6 × Fin 6)).val =
      (0, 1) ::ₘ (0, 2) ::ₘ (0, 3) ::ₘ (0, 4) ::ₘ (0, 5) ::ₘ
      (1, 2) ::ₘ (1, 3) ::ₘ (1, 4) ::ₘ (1, 5) ::ₘ
      (2, 3) ::ₘ (2, 4) ::ₘ (2, 5) ::ₘ
      (3, 4) ::ₘ (3, 5) ::ₘ (4, 5) ::ₘ 0 := by decide
  have hlist : Multiset.ofList (List.ofFn α) =
      α 0 ::ₘ α 1 ::ₘ α 2 ::ₘ α 3 ::ₘ α 4 ::ₘ α 5 ::ₘ 0 := by
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.reduceSucc]
    rfl
  unfold sym2Spectrum ext2Spectrum
  rw [hfin, hval, hext_fin, hext_val, hlist]
  simp only [Multiset.map_cons, Multiset.map_zero, sq, Units.val_mul,
    Multiset.cons_add, zero_add]
  simp only [← Multiset.singleton_add]
  abel

theorem ext3Spectrum_eq_wedge3_fin6 (α : Fin 6 → ℂˣ) :
    ext3Spectrum (fun i => (α i : ℂ)) =
      (wedge 3 (Multiset.ofList (List.ofFn α))).map Units.val := by
  have hfin : (((Finset.univ.product Finset.univ).product Finset.univ).filter
      fun t : (Fin 6 × Fin 6) × Fin 6 => t.1.1 < t.1.2 ∧ t.1.2 < t.2) =
      {((0, 1), 2), ((0, 1), 3), ((0, 1), 4), ((0, 1), 5), ((0, 2), 3),
       ((0, 2), 4), ((0, 2), 5), ((0, 3), 4), ((0, 3), 5), ((0, 4), 5),
       ((1, 2), 3), ((1, 2), 4), ((1, 2), 5), ((1, 3), 4), ((1, 3), 5),
       ((1, 4), 5), ((2, 3), 4), ((2, 3), 5), ((2, 4), 5), ((3, 4), 5)} := by decide
  have hval : ({((0, 1), 2), ((0, 1), 3), ((0, 1), 4), ((0, 1), 5), ((0, 2), 3),
       ((0, 2), 4), ((0, 2), 5), ((0, 3), 4), ((0, 3), 5), ((0, 4), 5),
       ((1, 2), 3), ((1, 2), 4), ((1, 2), 5), ((1, 3), 4), ((1, 3), 5),
       ((1, 4), 5), ((2, 3), 4), ((2, 3), 5), ((2, 4), 5), ((3, 4), 5)} :
      Finset ((Fin 6 × Fin 6) × Fin 6)).val =
      ((0, 1), 2) ::ₘ ((0, 1), 3) ::ₘ ((0, 1), 4) ::ₘ ((0, 1), 5) ::ₘ ((0, 2), 3) ::ₘ
      ((0, 2), 4) ::ₘ ((0, 2), 5) ::ₘ ((0, 3), 4) ::ₘ ((0, 3), 5) ::ₘ ((0, 4), 5) ::ₘ
      ((1, 2), 3) ::ₘ ((1, 2), 4) ::ₘ ((1, 2), 5) ::ₘ ((1, 3), 4) ::ₘ ((1, 3), 5) ::ₘ
      ((1, 4), 5) ::ₘ ((2, 3), 4) ::ₘ ((2, 3), 5) ::ₘ ((2, 4), 5) ::ₘ ((3, 4), 5) ::ₘ 0 := by decide
  have hstd : Multiset.ofList (List.ofFn α) = Multiset.ofList [α 0, α 1, α 2, α 3, α 4, α 5] := by
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.reduceSucc]
  unfold ext3Spectrum wedge
  rw [hfin, hval, hstd, Multiset.powersetCard_coe, Multiset.map_coe, Multiset.map_coe]
  simp only [List.sublistsLen, List.sublistsLenAux, List.map_cons, List.map_nil,
    Function.comp_apply, id_eq, Multiset.map_cons, Multiset.map_zero, Multiset.prod_coe,
    List.prod_cons, List.prod_nil, mul_one, Units.val_mul]
  change (α 0 : ℂ) * (α 1 : ℂ) * (α 2 : ℂ) ::ₘ (α 0 : ℂ) * (α 1 : ℂ) * (α 3 : ℂ) ::ₘ
      (α 0 : ℂ) * (α 1 : ℂ) * (α 4 : ℂ) ::ₘ (α 0 : ℂ) * (α 1 : ℂ) * (α 5 : ℂ) ::ₘ
      (α 0 : ℂ) * (α 2 : ℂ) * (α 3 : ℂ) ::ₘ (α 0 : ℂ) * (α 2 : ℂ) * (α 4 : ℂ) ::ₘ
      (α 0 : ℂ) * (α 2 : ℂ) * (α 5 : ℂ) ::ₘ (α 0 : ℂ) * (α 3 : ℂ) * (α 4 : ℂ) ::ₘ
      (α 0 : ℂ) * (α 3 : ℂ) * (α 5 : ℂ) ::ₘ (α 0 : ℂ) * (α 4 : ℂ) * (α 5 : ℂ) ::ₘ
      (α 1 : ℂ) * (α 2 : ℂ) * (α 3 : ℂ) ::ₘ (α 1 : ℂ) * (α 2 : ℂ) * (α 4 : ℂ) ::ₘ
      (α 1 : ℂ) * (α 2 : ℂ) * (α 5 : ℂ) ::ₘ (α 1 : ℂ) * (α 3 : ℂ) * (α 4 : ℂ) ::ₘ
      (α 1 : ℂ) * (α 3 : ℂ) * (α 5 : ℂ) ::ₘ (α 1 : ℂ) * (α 4 : ℂ) * (α 5 : ℂ) ::ₘ
      (α 2 : ℂ) * (α 3 : ℂ) * (α 4 : ℂ) ::ₘ (α 2 : ℂ) * (α 3 : ℂ) * (α 5 : ℂ) ::ₘ
      (α 2 : ℂ) * (α 4 : ℂ) * (α 5 : ℂ) ::ₘ (α 3 : ℂ) * (α 4 : ℂ) * (α 5 : ℂ) ::ₘ 0 =
    (α 3 : ℂ) * ((α 4 : ℂ) * (α 5 : ℂ)) ::ₘ (α 2 : ℂ) * ((α 4 : ℂ) * (α 5 : ℂ)) ::ₘ
      (α 2 : ℂ) * ((α 3 : ℂ) * (α 5 : ℂ)) ::ₘ (α 2 : ℂ) * ((α 3 : ℂ) * (α 4 : ℂ)) ::ₘ
      (α 1 : ℂ) * ((α 4 : ℂ) * (α 5 : ℂ)) ::ₘ (α 1 : ℂ) * ((α 3 : ℂ) * (α 5 : ℂ)) ::ₘ
      (α 1 : ℂ) * ((α 3 : ℂ) * (α 4 : ℂ)) ::ₘ (α 1 : ℂ) * ((α 2 : ℂ) * (α 5 : ℂ)) ::ₘ
      (α 1 : ℂ) * ((α 2 : ℂ) * (α 4 : ℂ)) ::ₘ (α 1 : ℂ) * ((α 2 : ℂ) * (α 3 : ℂ)) ::ₘ
      (α 0 : ℂ) * ((α 4 : ℂ) * (α 5 : ℂ)) ::ₘ (α 0 : ℂ) * ((α 3 : ℂ) * (α 5 : ℂ)) ::ₘ
      (α 0 : ℂ) * ((α 3 : ℂ) * (α 4 : ℂ)) ::ₘ (α 0 : ℂ) * ((α 2 : ℂ) * (α 5 : ℂ)) ::ₘ
      (α 0 : ℂ) * ((α 2 : ℂ) * (α 4 : ℂ)) ::ₘ (α 0 : ℂ) * ((α 2 : ℂ) * (α 3 : ℂ)) ::ₘ
      (α 0 : ℂ) * ((α 1 : ℂ) * (α 5 : ℂ)) ::ₘ (α 0 : ℂ) * ((α 1 : ℂ) * (α 4 : ℂ)) ::ₘ
      (α 0 : ℂ) * ((α 1 : ℂ) * (α 3 : ℂ)) ::ₘ (α 0 : ℂ) * ((α 1 : ℂ) * (α 2 : ℂ)) ::ₘ 0
  simp only [mul_assoc, ← Multiset.singleton_add, add_zero]
  abel

theorem units_multiset_spectra_fin6 {α : Fin 6 → ℂ} (h0 : ∀ i, α i ≠ 0)
    {U : Multiset ℂˣ} (hU : stdSpectrum α = U.map Units.val) :
    U = Multiset.ofList (List.ofFn fun i => Units.mk0 (α i) (h0 i)) := by
  apply Multiset.map_injective Units.val_injective
  rw [← hU]; unfold stdSpectrum; rw [Multiset.map_coe, List.map_ofFn]; rfl

/-! ### 2. Meromorphic Shift Helper (Public Re-Export for Sections 7 & 8) -/

theorem meromorphicAt_shift {L : ℂ → ℂ} {s₀ c : ℂ} (h : MeromorphicAt L (s₀ + c)) :
    MeromorphicAt (fun s => L (s + c)) s₀ := by
  rcases h with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have hadd : AnalyticAt ℂ (fun s : ℂ => s + c) s₀ := analyticAt_id.add analyticAt_const
  have hcomp : AnalyticAt ℂ ((fun z => (z - (s₀ + c)) ^ n • L z) ∘ (fun s => s + c)) s₀ :=
    hn.comp (f := fun s : ℂ => s + c) hadd
  convert hcomp using 1
  ext s; simp [add_sub_add_right_eq_sub]

theorem meromorphicOrderAt_shift {L : ℂ → ℂ} {s₀ c : ℂ} (h : MeromorphicAt L (s₀ + c)) :
    meromorphicOrderAt (fun s => L (s + c)) s₀ = meromorphicOrderAt L (s₀ + c) := by
  have h' : MeromorphicAt (fun s => L (s + c)) s₀ := meromorphicAt_shift h
  have htend : Filter.Tendsto (fun s : ℂ => s + c) (nhdsWithin s₀ {s₀}ᶜ)
      (nhdsWithin (s₀ + c) {s₀ + c}ᶜ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_id.add continuous_const).tendsto s₀).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hs ⊢
      exact fun heq => hs (add_right_cancel heq)
  have hadd : AnalyticAt ℂ (fun s : ℂ => s + c) s₀ := analyticAt_id.add analyticAt_const
  cases hm : meromorphicOrderAt L (s₀ + c) with
  | top =>
    have hev : L =ᶠ[nhdsWithin (s₀ + c) {s₀ + c}ᶜ] (0 : ℂ → ℂ) :=
      meromorphicOrderAt_eq_top_iff.mp hm
    exact meromorphicOrderAt_eq_top_iff.mpr (hev.comp_tendsto htend)
  | coe n =>
    rw [meromorphicOrderAt_eq_int_iff h] at hm
    rw [meromorphicOrderAt_eq_int_iff h']
    rcases hm with ⟨g, hg_an, hg_ne, hgev⟩
    refine ⟨fun s => g (s + c), hg_an.comp (f := fun s : ℂ => s + c) hadd, hg_ne, ?_⟩
    have hgev' : ∀ᶠ (s : ℂ) in nhdsWithin s₀ {s₀}ᶜ,
        L (s + c) = ((s + c) - (s₀ + c)) ^ n • g (s + c) := htend.eventually hgev
    filter_upwards [hgev'] with s hs
    simpa only [add_sub_add_right_eq_sub] using hs

end P102_1D.Rank6Spectra
