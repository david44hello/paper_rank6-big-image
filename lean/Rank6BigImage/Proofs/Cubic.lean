-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Rank6BigImage.Proofs.Trace
import Mathlib.Algebra.Polynomial.SpecificDegree

/-! # Choosing a tower of adjoint traces from successive cubic tests -/

public section
namespace Rank6BigImage
open Polynomial IntermediateField

namespace Proofs

/-- A cubic without a root in the ground field is irreducible. The
minimal polynomial of any of its roots thus has degree three, even if
the given cubic is not monic. -/
theorem degree_of_cubic_test {E L : Type*} [Field E] [Field L] [Algebra E L]
    {p : Polynomial E} {x : L} (deg : p.natDegree = 3)
    (noRoot : ∀ y : E, p.eval y ≠ 0) (root : aeval x p = 0) :
    (minpoly E x).natDegree = 3 := by
  have irr : Irreducible p := irreducible_of_degree_le_three_of_not_isRoot
    (by rw [deg]; decide) noRoot
  rw [← minpoly.eq_of_irreducible irr root, natDegree_mul_leadingCoeff_inv p irr.ne_zero, deg]

end Proofs

/-- Theorem D, cubic towers from the local test in Section 10.3.
If over every finite extension of the starting field a trace in S
annihilates a cubic with no root in that extension, then traces can
be chosen successively in S with degree three at each step. -/
theorem theoremD_from_cubic_tests_proof {F L : Type*} [Field F] [Field L] [Algebra F L] (S : Set L)
    (supply : ∀ E : IntermediateField F L, FiniteDimensional F E →
      ∃ x ∈ S, ∃ p : Polynomial E, p.natDegree = 3 ∧
        (∀ y : E, p.eval y ≠ 0) ∧ Polynomial.aeval x p = 0) :
    (∃ t : ℕ → L, (∀ n, t n ∈ S) ∧
      (∀ n, (minpoly (IntermediateField.adjoin F (t '' Set.Iio n)) (t n)).natDegree = 3) ∧
      (∀ n, Module.finrank F (IntermediateField.adjoin F (t '' Set.Iio n)) = 3 ^ n)) ∧
    ¬ FiniteDimensional F (IntermediateField.adjoin F S) := by
  classical
  -- The selector is used only on fields already known to have finite degree.
  have select (E : IntermediateField F L) :
      ∃ x : L, FiniteDimensional F E → x ∈ S ∧ (minpoly E x).natDegree = 3 := by
    by_cases fin : FiniteDimensional F E
    · obtain ⟨x, hx, p, deg, noRoot, root⟩ := supply E fin
      exact ⟨x, fun _ => ⟨hx, Proofs.degree_of_cubic_test deg noRoot root⟩⟩
    · exact ⟨0, fun h => (fin h).elim⟩
  choose pick spec using select
  let chosen : ℕ → Set L :=
    Nat.rec ∅ (fun _ T => insert (pick (IntermediateField.adjoin F T)) T)
  let t : ℕ → L := fun n => pick (IntermediateField.adjoin F (chosen n))
  have image (n : ℕ) : t '' Set.Iio n = chosen n := by
    induction n with
    | zero => simp [chosen]
    | succ n ih =>
      rw [show Set.Iio (n+1) = insert n (Set.Iio n) from by
        ext i; simp only [Set.mem_Iio, Set.mem_insert_iff]; omega, Set.image_insert_eq, ih]
  -- At step n only the first n degrees are needed to justify the next choice.
  have step (n : ℕ) : t n ∈ S ∧
      (minpoly (IntermediateField.adjoin F (t '' Set.Iio n)) (t n)).natDegree = 3 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have dim := theoremD_tower_degree_proof (F := F) t n (fun k hk => (ih k hk).2)
      rw [image] at dim ⊢
      exact spec _ (Module.finite_of_finrank_pos (by rw [dim]; exact pow_pos (by decide) _))
  have h3 := fun n => (step n).2
  refine ⟨⟨t, fun n => (step n).1, h3,
    fun n => theoremD_tower_degree_proof t n (fun k _ => h3 k)⟩, ?_⟩
  intro finite
  have le : IntermediateField.adjoin F (Set.range t) ≤ IntermediateField.adjoin F S :=
    adjoin.mono F _ _ (Set.range_subset_iff.mpr fun n => (step n).1)
  exact theoremD_infinite_degree_proof t h3
    (FiniteDimensional.of_injective (IntermediateField.inclusion le).toLinearMap
      (IntermediateField.inclusion_injective le))

end Rank6BigImage
