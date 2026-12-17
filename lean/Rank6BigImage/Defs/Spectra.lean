-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.MonoidAlgebra.Defs

/-!
# Lists of Satake parameters (paper, Section 2.3)

At a good place the paper adds lists by disjoint union, multiplies them by taking all pairwise
products, and uses `U^∨` for the reciprocal list; it works with virtual differences.
We model a list as a multiset in a commutative group `M` and a virtual list as an element of the
integral group ring `ℤ[M]` (`MonoidAlgebra ℤ M`): addition is disjoint union and multiplication
is the list of all pairwise products. A single character `z` is the one-element list `ch z`.
-/

@[expose] public section

namespace Rank6BigImage

variable {M : Type*} [CommGroup M]

/-- Virtual lists over `M`: the integral group ring `ℤ[M]`. -/
abbrev VList (M : Type*) [CommGroup M] := MonoidAlgebra ℤ M

/-- The one-element list of a character `z`. -/
noncomputable def ch (z : M) : VList M := MonoidAlgebra.of ℤ M z

/-- The virtual list of a multiset: the sum of its one-element lists. -/
noncomputable def vl (s : Multiset M) : VList M := (s.map ch).sum

/-- The reciprocal list `U^∨`. -/
def dualL (s : Multiset M) : Multiset M := s.map (·⁻¹)

/-- The `k`-th exterior power of a list: the products over all `k`-element sub-multisets. -/
def wedge (k : ℕ) (s : Multiset M) : Multiset M := (s.powersetCard k).map Multiset.prod

/-- The symmetric square of a list: the exterior square together with all squares. -/
def sym2L (s : Multiset M) : Multiset M := wedge 2 s + s.map (· ^ 2)

end Rank6BigImage
