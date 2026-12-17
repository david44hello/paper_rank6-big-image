-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Rank6BigImage.Defs.Groups
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Matrix.StdBasis

/-! # Plane adjoint traces and successive cubic extensions -/

public section
namespace Rank6BigImage

open IntermediateField

/-- The coefficient of the matrix unit in its image under left and right
multiplication is the product of the corresponding diagonal entries. -/
theorem trace_left_right {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι K) :
    LinearMap.trace K (Matrix ι ι K) (LinearMap.mulLeft K A ∘ₗ LinearMap.mulRight K B) =
      A.trace * B.trace := by
  rw [LinearMap.trace_eq_matrix_trace K (Matrix.stdBasis K ι ι)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Fintype.sum_prod_type,
    Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.stdBasis_eq_single, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply]
  change (A * (Matrix.single i j (1 : K) * B)) i j = A i i * B j j
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [Matrix.single_mul_apply_same, one_mul]
  · intro k _ ne
    rw [Matrix.single_mul_apply_of_ne (1 : K) i j k j ne B, mul_zero]
  · exact fun h => (h (Finset.mem_univ i)).elim

theorem theoremD_adjoint_trace_proof {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K)
    (hA : A.det ≠ 0) : adTrace A = A.trace ^ 2 / A.det - 1 := by
  unfold adTrace conjEnd
  rw [trace_left_right, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.trace_smul,
    Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.trace_fin_two]
  change (A 0 0 + A 1 1) * (A.det⁻¹ * (A 1 1 + A 0 0)) - 1 =
    (A 0 0 + A 1 1) ^ 2 / A.det - 1
  rw [add_comm (A 1 1), ← mul_assoc, mul_right_comm, sq]
  exact congrArg (· - 1) ((eq_div_iff hA).mpr (by rw [mul_assoc _ A.det⁻¹, inv_mul_cancel₀ hA, mul_one]))

theorem theoremD_tower_degree_proof {F L : Type*} [Field F] [Field L] [Algebra F L] (t : ℕ → L)
    (r : ℕ)
    (h3 : ∀ k < r, (minpoly (IntermediateField.adjoin F (t '' Set.Iio k)) (t k)).natDegree = 3) :
    Module.finrank F (IntermediateField.adjoin F (t '' Set.Iio r)) = 3 ^ r := by
  induction r with
  | zero => simp
  | succ n ih =>
    have step := h3 n (Nat.lt_succ_self n)
    let E := IntermediateField.adjoin F (t '' Set.Iio n)
    have int : IsIntegral E (t n) := by
      apply minpoly.ne_zero_iff.mp
      intro h
      rw [h, Polynomial.natDegree_zero] at step
      contradiction
    have union : t '' Set.Iio (n+1) = (t '' Set.Iio n) ∪ {t n} := by
      rw [show Set.Iio (n+1) = insert n (Set.Iio n) from by
        ext i; simp only [Set.mem_Iio, Set.mem_insert_iff]; omega,
        Set.image_insert_eq, Set.union_comm, Set.singleton_union]
    rw [union, ← adjoin_adjoin_left]
    change Module.finrank F (IntermediateField.adjoin E {t n}) = _
    rw [← Module.finrank_mul_finrank F E, adjoin.finrank int, step, pow_succ]
    exact congrArg (· * 3) (ih fun k hk => h3 k (Nat.lt_succ_of_lt hk))

theorem theoremD_infinite_degree_proof {F L : Type*} [Field F] [Field L] [Algebra F L] (t : ℕ → L)
    (h3 : ∀ k, (minpoly (IntermediateField.adjoin F (t '' Set.Iio k)) (t k)).natDegree = 3) :
    ¬ FiniteDimensional F (IntermediateField.adjoin F (Set.range t)) := by
  intro fin
  let r := Module.finrank F (IntermediateField.adjoin F (Set.range t))
  have le : IntermediateField.adjoin F (t '' Set.Iio r) ≤
      IntermediateField.adjoin F (Set.range t) :=
    adjoin.mono F _ _ (Set.image_subset_range _ _)
  have bound := finrank_le_of_le_right le
  rw [theoremD_tower_degree_proof t r (fun k _ => h3 k)] at bound
  exact (Nat.lt_pow_self (by decide : 1 < 3) (n := r)).not_ge bound

end Rank6BigImage
