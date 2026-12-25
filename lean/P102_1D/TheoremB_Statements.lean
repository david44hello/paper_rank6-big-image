-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import P102_1D.ExternalInputs

@[expose] public section

/-!
# Statement of Theorem B of the paper on the Five Real Objects

States Theorem B of *Exterior Cubes Break the Rank-Six Galois Irreducibility Barrier* (version 1,
Section 1.1 and Section 5) directly on the real automorphic, partial `L`-function, `p`-adic Galois,
monodromy, and `GSpin_6` objects of `P102_1D`, with every published external theorem explicitly
named in the five cited-input structures of `P102_1D.External`.

Conditions of Theorem B (all explicitly carried in the statement below):
- `F` is a totally real or CM number field (`IsTotallyRealOrCM F`).
- `π = R |det|^t` is a regular algebraic cuspidal automorphic representation of `GL_6(𝔸_F)` with
  unitary normalization `R` and central character `ω_R`.
- Part 1 (orthogonal `Sym²` pole): if `L^S(s, R, Sym² ⊗ d⁻¹)` has a genuine `Multipliable`
  Euler-product pole at `s = 1` for a unitary Hecke character `d` unramified outside `S`, then:
  (i) `d` is an ordinary multiplier (`R^∨ ⊗ d ≃ R`);
  (ii) `δ = ω_R / d^3` satisfies `δ^2 = 1`;
  (iii) if `δ = 1`, or if the quadratic field `L / F` cut out by `δ` is totally real or CM, then
        every attached Galois representation `r_{π, ι}` at every prime `p` is irreducible.
- Part 2 (twisted exterior-square transfer from `GL_4`): if `R` is a Hecke twist `η ⊗ ∧² P` of
  the exterior-square transfer of a cuspidal automorphic representation `P` of `GL_4(𝔸_F)`, then
  every attached Galois representation `r_{π, ι}` at every prime `p` is irreducible.
-/

noncomputable section

open NumberField IsDedekindDomain
open P102_1D.Automorphic P102_1D.LFunctions P102_1D.Galois P102_1D.GSpin6 P102_1D.External

namespace P102_1D.TheoremB

/-- Exact statement of The paper, Theorem B (version 1, §1.1 & §5) on the real objects. -/
def TheoremB_Statement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    IsTotallyRealOrCM F →
    ∀ (V_pi W_pi V_R W_R : Submodule ℂ (AdelicGL F 6 → ℂ)) (t : ℝ) (ω_R : HeckeChar F),
      IsCuspidalAutomorphicRep F 6 V_pi W_pi →
      IsRegularAlgebraic F 6 V_pi W_pi →
      IsUnitaryNormalization F 6 V_pi W_pi V_R W_R t →
      HasCentralCharacter F 6 V_R W_R ω_R →
      (∀ (d : HeckeChar F) (S : Finset (HeightOneSpectrum (𝓞 F))) (α : SatakeFamily F 6),
        IsUnitaryHeckeChar d →
        (∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → IsHeckeCharUnramifiedAt d v) →
        IsSatakeFamilyOf F 6 V_R W_R S α →
        HasEulerPoleAt S (sym2LocalFactors F S α d.inv) 1 →
        IsOrdinaryMultiplier F 6 V_R W_R d ∧
        (let δ := ω_R.mul (d.mul (d.mul d)).inv
         (∀ x, (δ.mul δ) x = 1) ∧
         (((∀ x, δ x = 1) ∨
           (∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L),
              IsTotallyRealOrCM L ∧ IsQuadraticFieldOfChar F L δ)) →
           ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (ρ : AlgClGaloisRep F p 6),
             IsAttachedMember F 6 V_R W_R t p ι ρ → IsIrreducible ρ))) ∧
      (∀ (η : HeckeChar F) (V_4 W_4 : Submodule ℂ (AdelicGL F 4 → ℂ)),
        IsCuspidalAutomorphicRep F 4 V_4 W_4 →
        IsTwistedExtSquareTransfer F V_R W_R η V_4 W_4 →
        ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure ℚ_[p] ≃+* ℂ) (ρ : AlgClGaloisRep F p 6),
          IsAttachedMember F 6 V_R W_R t p ι ρ → IsIrreducible ρ)

end P102_1D.TheoremB
