-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Rank6BigImage.Proofs.C4
public import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.Separable

/-! # From an irreducible quintic factor to a five-cycle -/

public section
namespace Rank6BigImage
open Polynomial

namespace Proofs

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

/-- Six distinct roots of a sextic exhaust the root set and force splitting
and separability, regardless of the characteristic. -/
theorem sextic_roots {p : Polynomial E} (hp : p.natDegree = 6)
    (r : Fin 6 → K) (hr : Function.Injective r) (hroot : ∀ i, aeval (r i) p = 0) :
    p.rootSet K = Set.range r ∧ (p.map (algebraMap E K)).Splits ∧ p.Separable := by
  classical
  have ne : p ≠ 0 := by intro h; simp [h] at hp
  have full : Set.range r = p.rootSet K := by
    apply Set.eq_of_subset_of_ncard_le _ _ (p.rootSet_finite K)
    · rintro _ ⟨i, rfl⟩
      exact (mem_rootSet_of_ne ne).mpr (hroot i)
    · rw [Set.ncard_range_of_injective hr, Nat.card_fin]
      exact (ncard_rootSet_le p K).trans_eq hp
  have size : (p.rootSet K).ncard = p.natDegree := by
    rw [← full, Set.ncard_range_of_injective hr, Nat.card_fin, hp]
  have split : (p.map (algebraMap E K)).Splits := by
    apply splits_iff_card_roots.mpr
    apply le_antisymm (card_roots' _)
    rw [natDegree_map, ← size, rootSet_def, Set.ncard_coe_finset, aroots_def]
    exact Multiset.toFinset_card_le _
  refine ⟨full.symm, split, (card_rootSet_eq_natDegree_iff_of_splits ne split).mp ?_⟩
  rwa [← Nat.card_eq_fintype_card]

/-- The finite permutation image is available even when the ambient
normal extension is infinite. -/
def rootImage (E : Type*) [Field E] [Algebra E K] (r : Fin 6 → K) :
    Subgroup (Equiv.Perm (Fin 6)) where
  carrier := {σ | ∃ g : K ≃ₐ[E] K, ∀ i, g (r i) = r (σ i)}
  one_mem' := ⟨AlgEquiv.refl, fun _ => rfl⟩
  mul_mem' := by
    rintro σ τ ⟨g, hg⟩ ⟨h, hh⟩
    exact ⟨h.trans g, fun i => by rw [AlgEquiv.trans_apply, hh, hg]; rfl⟩
  inv_mem' := by
    rintro σ ⟨g, hg⟩
    refine ⟨g.symm, fun i => ?_⟩
    apply g.injective
    rw [g.apply_symm_apply, hg]
    exact congrArg r (σ.apply_symm_apply i).symm

theorem acts_on_all_roots {p : Polynomial E} (r : Fin 6 → K) (hr : Function.Injective r)
    (full : p.rootSet K = Set.range r) (g : K ≃ₐ[E] K) :
    ∃ σ : Equiv.Perm (Fin 6), ∀ i, g (r i) = r (σ i) := by
  have moves (i : Fin 6) : ∃ j, r j = g (r i) := by
    change g (r i) ∈ Set.range r
    rw [← full]
    apply rootSet_mapsTo (p := p) g.toAlgHom
    rw [full]
    exact Set.mem_range_self i
  choose f hf using moves
  have inj : Function.Injective f := by
    intro a b eq
    exact hr (g.injective (by rw [← hf, ← hf, eq]))
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, rfl⟩),
    fun i => (hf i).symm⟩

end Proofs

open Proofs

/-- Theorem C(4), quintic factor criterion. In a normal extension containing
the six distinct roots of the sextic, an irreducible quintic factor over the
coefficient field supplies a five-cycle on the root positions. -/
theorem sec8_4_irreducible_quintic_proof {E K : Type*} [Field E] [Field K] [Algebra E K] [Normal E K]
    (p q : Polynomial E) (hp : p.natDegree = 6) (hq : q.natDegree = 5)
    (hirr : Irreducible q) (hdiv : q ∣ p)
    (r : Fin 6 → K) (hr : Function.Injective r) (hroot : ∀ i, Polynomial.aeval (r i) p = 0)
    (Γ : Subgroup (K ≃+* K)) (hΓ : ∀ g : K ≃ₐ[E] K, g.toRingEquiv ∈ Γ) :
    ∃ σ ∈ inducedPerms r Γ, σ.cycleType = {5} := by
  classical
  obtain ⟨full, split, sep⟩ := sextic_roots hp r hr hroot
  have qsplit := split.of_dvd (Polynomial.map_ne_zero sep.ne_zero)
    (Polynomial.map_dvd (algebraMap E K) hdiv)
  have count := (card_rootSet_eq_natDegree (sep.of_dvd hdiv) qsplit).trans hq
  let T := Finset.univ.filter (fun i => aeval (r i) q = 0)
  have mem (i : Fin 6) : i ∈ T ↔ aeval (r i) q = 0 := by simp [T]
  have size : T.card = 5 := by
    rw [← count, ← Finset.card_univ]
    apply Finset.card_bij (fun i hi =>
      (⟨r i, (mem_rootSet_of_ne hirr.ne_zero).mpr ((mem i).mp hi)⟩ : q.rootSet K))
    · exact fun _ _ => Finset.mem_univ _
    · exact fun _ _ _ _ eq => hr (congrArg Subtype.val eq)
    · intro b _
      have bp : b.val ∈ p.rootSet K := by
        apply (mem_rootSet_of_ne sep.ne_zero).mpr
        obtain ⟨s, hs⟩ := hdiv
        rw [hs, map_mul, aeval_eq_zero_of_mem_rootSet b.property, zero_mul]
      rw [full] at bp
      obtain ⟨i, hi⟩ := bp
      exact ⟨i, (mem i).mpr (hi.symm ▸ aeval_eq_zero_of_mem_rootSet b.property), Subtype.ext hi⟩
  have stable : ∀ σ ∈ rootImage E r, ∀ i ∈ T, σ i ∈ T := by
    rintro σ ⟨g, hg⟩ i hi
    exact (mem _).mpr (by rw [← hg, aeval_algHom_apply, (mem i).mp hi, map_zero])
  have trans : ∀ i ∈ T, ∀ j ∈ T, ∃ σ ∈ rootImage E r, σ i = j := by
    intro i hi j hj
    have eq := (minpoly.eq_of_irreducible hirr ((mem j).mp hj)).symm.trans
      (minpoly.eq_of_irreducible hirr ((mem i).mp hi))
    obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit K).mp eq
    obtain ⟨σ, hσ⟩ := acts_on_all_roots r hr full g
    exact ⟨σ, ⟨g, hσ⟩, hr ((hσ i).symm.trans hg)⟩
  obtain ⟨σ, ⟨g, hg⟩, cyc⟩ := sec8_4_quintic_five_cycle_proof (rootImage E r) T size stable trans
  exact ⟨σ, ⟨g.toRingEquiv, hΓ g, hg⟩, cyc⟩

end Rank6BigImage
