-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.Trace

/-!
# Permutations of six roots, and the adjoint trace of a plane

`inducedPerms r Γ` is the set of permutations of the six root positions that are realized by
elements of a group `Γ` of field automorphisms (paper, Sections 8.4 and 8.5).

`conjEnd A` is conjugation `X ↦ A X A⁻¹` on `2 × 2` matrices, the action of a plane on its
endomorphisms `End A = A ⊗ A^∨`. The paper (Section 2.3) sets `Ad U = End U - 1`; accordingly
`adTrace A` is the trace of `conjEnd A` minus one.
-/

@[expose] public section

namespace Rank6BigImage

/-- The permutations of the six root positions realized by elements of `Γ`. -/
def inducedPerms {K : Type*} [Field K] (r : Fin 6 → K) (Γ : Subgroup (K ≃+* K)) :
    Set (Equiv.Perm (Fin 6)) :=
  {σ | ∃ g ∈ Γ, ∀ i, g (r i) = r (σ i)}

variable {K : Type*} [Field K]

/-- Conjugation by `A` on `2 × 2` matrices, as a `K`-linear map. -/
noncomputable def conjEnd (A : Matrix (Fin 2) (Fin 2) K) :
    Module.End K (Matrix (Fin 2) (Fin 2) K) :=
  LinearMap.mulLeft K A ∘ₗ LinearMap.mulRight K A⁻¹

/-- The trace of the adjoint action, `tr Ad A = tr End A - 1` (paper, Section 2.3). -/
noncomputable def adTrace (A : Matrix (Fin 2) (Fin 2) K) : K :=
  LinearMap.trace K (Matrix (Fin 2) (Fin 2) K) (conjEnd A) - 1

end Rank6BigImage
