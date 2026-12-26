-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import P102_1D.TheoremB_Statements
public import P102_1D.TheoremC_Statements
public import P102_1D.TheoremC_Inputs

/-!
# Comparator Challenge: Theorem B and Theorem C(1)

States the two compared headline theorems of *Exterior Cubes Break the Rank-Six Galois
Irreducibility Barrier* (**Theorem B** and **Theorem C(1)**) directly on the five foundational
automorphic and Galois objects (`AutomorphicGL`, `PartialLFunctions`, `GaloisReps`,
`MonodromyAndLie`, `GSpin6AndTransfers`) with proofs left open for verification against `Solution`
by `lake comparator`.

(Additional conditional Section 6–8 results — `prop6_1_full`, `theoremC2_full`, `theoremC3_full`,
`theoremC4_full`, and `theoremC_full`, which additionally depend on `TorusAndWeylInputs` — remain
proved in the library module `P102_1D.Section678_TheoremC234` and are excluded from this
comparator target.)
-/

public section

open NumberField IsDedekindDomain
open P102_1D.Automorphic P102_1D.LFunctions P102_1D.Galois P102_1D.GSpin6 P102_1D.External
open P102_1D.TheoremB P102_1D.TheoremC

namespace P102_1D.Section4

/-- Theorem C(1): no member has a line; if a member is reducible, it has no line on any
finite-index subgroup, and every prime-cyclic base-change tower stays cuspidal with no nontrivial
self-twist. -/
theorem theoremC1_full
    (hL : AutomorphicLInputs) (hBC : BaseChangeInputs)
    (hG : GaloisAttachmentInputs) (hB : TheoremBTransferInputs) (hC1 : TheoremC1Inputs) :
    TheoremC1_Statement := by
  sorry

end P102_1D.Section4

namespace P102_1D.Section5

/-- Theorem B: (Part 1) an orthogonal `Sym² ⊗ d⁻¹` pole at `s = 1` forces `d` to be an ordinary
multiplier with `δ² = 1` (`δ = ω_R / d³`) and forces irreducibility of every attached member at
every prime whenever `δ = 1` or the quadratic field of `δ` is totally real or CM; (Part 2) any
twisted exterior-square transfer from cuspidal `GL_4` forces irreducibility at every prime. -/
theorem theoremB_full
    (hL : AutomorphicLInputs) (hBC : BaseChangeInputs)
    (hG : GaloisAttachmentInputs) (hB : TheoremBTransferInputs) (hA : AlgebraicGroupInputs) :
    TheoremB_Statement := by
  sorry

end P102_1D.Section5
