-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import P102_1D.GaloisReps
public import P102_1D.MonodromyAndLie

@[expose] public section

/-!
# Representation-Theoretic Linear Algebra Cores for the paper (§§3.1, 4.2, 5.3, 5.4)

Completely unconditional pure-Mathlib proofs (completely proved, no custom axioms) of the finite-dimensional
representation theory steps proved in the paper:
- §3.1: Schur's lemma for `Ad` of an irreducible 2D representation over an algebraically closed
  field of char ≠ 2 (`adGL2_no_fixed_nonzero_of_irreducible`): no nonzero traceless `2 × 2` matrix
  commutes with an irreducible `ρ : Γ →* GL_2(K)`.
- §5.3: Four-line exterior-square irreducibility (`wedge2_of_four_lines_irreducible`): if `H ◁ Γ`
  acts diagonally on four basis lines of `K^4` with six pairwise-distinct pair characters
  `χ_i · χ_j` (`i < j`) and `Γ` permutes the six unordered pairs transitively, then `∧² ρ` is
  irreducible on `Γ`.
- §5.3: Two-block exchange yields a quadratic self-twist (`two_blocks_exchange_self_twist`): if
  `V = W₁ ⊕ W₂` is preserved by an index-2 subgroup `H ◁ Γ` and exchanged by `Γ \ H`, then the
  involution `+1` on `W₁`, `-1` on `W₂` intertwines `ρ` with `η ⊗ ρ`.
- §§4.2 & 5.4: Transitive permutation of distinct character eigenspaces / pairwise non-isomorphic
  irreducible blocks yields irreducibility (`irreducible_of_transitive_distinct_irred_blocks`).
-/

noncomputable section

open Matrix Finset P102_1D.Galois P102_1D.Monodromy

namespace P102_1D.RepAlgebra

/-! ### 1. Section 3.1: Schur's Lemma for Traceless Endomorphisms of an Irreducible Plane -/

/-- The paper, Section 3.1: over an algebraically closed field `K` with `2 ≠ 0`, an
irreducible 2-dimensional representation `ρ : Γ →* GL_2(K)` admits no nonzero invariant traceless
endomorphism (`Ad(ρ)` has no trivial 1-dimensional subrepresentation). -/
theorem adGL2_no_fixed_nonzero_of_irreducible {Γ K : Type*} [Group Γ] [Field K]
    [IsAlgClosed K] (hchar2 : (2 : K) ≠ 0)
    (ρ : Γ →* GL (Fin 2) K) (hirr : IsIrreducibleOn ρ ⊤)
    (M : Matrix (Fin 2) (Fin 2) K) (htr : M.trace = 0)
    (hcomm : ∀ g : Γ, (ρ g).val * M = M * (ρ g).val) : M = 0 := by
  -- Every matrix over an algebraically closed field has an eigenvalue `lam : K`.
  have hdeg : M.charpoly.degree ≠ 0 := by
    rw [Matrix.charpoly_degree_eq_dim]
    simp
  obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_root M.charpoly hdeg
  have hdet : (Matrix.scalar (Fin 2) lam - M).det = 0 := by
    have hmap : (Matrix.charmatrix M).map (Polynomial.evalRingHom lam) =
        Matrix.scalar (Fin 2) lam - M := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.charmatrix, Matrix.scalar_apply, hij]
    have hev : (Matrix.charmatrix M).det.eval lam =
        ((Matrix.charmatrix M).map (Polynomial.evalRingHom lam)).det := by
      simpa using RingHom.map_det (Polynomial.evalRingHom lam) (Matrix.charmatrix M)
    rw [← hmap, ← hev]
    exact hlam
  -- `ker(lam • 1 - M)` is nonzero because `det(lam • 1 - M) = 0`.
  let L : (Fin 2 → K) →ₗ[K] (Fin 2 → K) := Matrix.mulVecLin (Matrix.scalar (Fin 2) lam - M)
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    obtain ⟨v, hv0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    intro hbot
    have hvmem : v ∈ LinearMap.ker L := hmul
    rw [hbot, Submodule.mem_bot] at hvmem
    exact hv0 hvmem
  -- `ker(lam • 1 - M)` is `Γ`-invariant since `M` commutes with `ρ g`.
  have hsub : IsSubrep ρ ⊤ (LinearMap.ker L) := by
    intro g _ v hv
    rw [LinearMap.mem_ker] at hv ⊢
    change Matrix.mulVec (Matrix.scalar (Fin 2) lam - M) (Matrix.mulVec (ρ g).val v) = 0
    rw [Matrix.mulVec_mulVec]
    have hcomm' : (Matrix.scalar (Fin 2) lam - M) * (ρ g).val =
        (ρ g).val * (Matrix.scalar (Fin 2) lam - M) := by
      rw [sub_mul, mul_sub, hcomm g]
      congr 1
      ext i j
      simp only [Matrix.mul_apply, Matrix.scalar_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [mul_comm]
    rw [hcomm', ← Matrix.mulVec_mulVec]
    change Matrix.mulVec (ρ g).val (L v) = 0
    rw [hv, Matrix.mulVec_zero]
  -- By irreducibility of `ρ`, `ker(lam • 1 - M) = ⊤`, so `M = lam • 1`.
  have htop : LinearMap.ker L = ⊤ :=
    (hirr.2 (LinearMap.ker L) hsub).resolve_left hker_ne
  have hM_eq : M = Matrix.scalar (Fin 2) lam := by
    have hdiff : Matrix.scalar (Fin 2) lam - M = 0 := by
      ext i j
      have hmem : Pi.single j (1 : K) ∈ LinearMap.ker L := htop ▸ trivial
      rw [LinearMap.mem_ker] at hmem
      have hcol : Matrix.mulVec (Matrix.scalar (Fin 2) lam - M) (Pi.single j 1) i = 0 :=
        congr_fun hmem i
      simpa [Matrix.mulVec_single] using hcol
    exact (sub_eq_zero.mp hdiff).symm
  -- Taking trace: `0 = tr(M) = 2 * lam`, hence `lam = 0` and `M = 0`.
  have htr' : (2 : K) * lam = 0 := by
    have := htr
    rw [hM_eq] at this
    simpa [Matrix.trace, Matrix.scalar_apply, Fin.sum_univ_two, two_mul] using this
  have hlam0 : lam = 0 := (mul_eq_zero.mp htr').resolve_left hchar2
  rw [hM_eq, hlam0, map_zero]

/-! ### 2. Distinct-Character Eigenspace Decomposition & Transitive Irreducibility (§§4.2, 5.3, 5.4) -/

/-- Standard Dedekind / Vandermonde lemma for invariant subspaces of a diagonal action with
pairwise distinct characters: if `H` acts on `K^m` diagonally by pairwise distinct characters
`χ : Fin m → H → K`, then EVERY `H`-invariant subspace `W ≤ (Fin m → K)` is spanned by the
standard basis vectors `e_i` that it contains (`v ∈ W → v i ≠ 0 → Pi.single i 1 ∈ W`). -/
theorem mem_basis_of_diag_distinct_chars {H K : Type*} [Field K] {m : ℕ}
    (χ : Fin m → H → K) (hdist : ∀ i j : Fin m, i ≠ j → ∃ h : H, χ i h ≠ χ j h)
    (W : Submodule K (Fin m → K))
    (hW : ∀ (h : H) (v : Fin m → K), v ∈ W → (fun i => χ i h * v i) ∈ W) :
    ∀ (v : Fin m → K), v ∈ W → ∀ i : Fin m, v i ≠ 0 → Pi.single i (1 : K) ∈ W := by
  classical
  -- Induction on the support size `s.card` of `v`.
  suffices hstrong : ∀ (k : ℕ) (v : Fin m → K), v ∈ W →
      (Finset.univ.filter fun j : Fin m => v j ≠ 0).card ≤ k →
      ∀ i : Fin m, v i ≠ 0 → Pi.single i (1 : K) ∈ W by
    intro v hv i hi
    exact hstrong m v hv ((Finset.card_le_univ _).trans (by simp)) i hi
  intro k
  induction k with
  | zero =>
    intro v _ hcard i hi
    have hmem : i ∈ Finset.univ.filter (fun j : Fin m => v j ≠ 0) := by simp [hi]
    have hpos : 0 < (Finset.univ.filter fun j : Fin m => v j ≠ 0).card :=
      Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  | succ k ih =>
    intro v hv hcard i hi
    let supp := Finset.univ.filter (fun j : Fin m => v j ≠ 0)
    by_cases h1 : ∀ j : Fin m, j ≠ i → v j = 0
    · -- `v` is a nonzero scalar multiple of `Pi.single i 1`!
      have hv_eq : (v i)⁻¹ • v = Pi.single i (1 : K) := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [inv_mul_cancel₀ hi]
        · simp [h1 j hji, Pi.single_eq_of_ne hji]
      rw [← hv_eq]
      exact W.smul_mem (v i)⁻¹ hv
    · push Not at h1
      obtain ⟨j, hji, hvj⟩ := h1
      obtain ⟨h, hχ⟩ := hdist i j hji.symm
      -- Form `w = (h · v) - χ j h • v ∈ W`: `w j = 0`, `w i = (χ i h - χ j h) * v i ≠ 0`,
      -- and `supp(w) ⊆ supp(v).erase j` has card `≤ k`!
      let w : Fin m → K := (fun t => χ t h * v t) - χ j h • v
      have hwW : w ∈ W := W.sub_mem (hW h v hv) (W.smul_mem (χ j h) hv)
      have hwi : w i ≠ 0 := by
        change χ i h * v i - χ j h * v i ≠ 0
        rw [← sub_mul]
        exact mul_ne_zero (sub_ne_zero.mpr hχ) hi
      have hw_supp : (Finset.univ.filter fun t : Fin m => w t ≠ 0) ⊆ supp.erase j := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        rw [Finset.mem_erase]
        refine ⟨?_, ?_⟩
        · intro htj
          subst htj
          apply ht
          change χ t h * v t - χ t h * v t = 0
          ring
        · simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
          intro hvt
          apply ht
          change χ t h * v t - χ j h * v t = 0
          rw [hvt, mul_zero, mul_zero, sub_self]
      have hj_mem : j ∈ supp := by simp [supp, hvj]
      have hsupp_card : supp.card ≤ k + 1 := hcard
      have hw_card : (Finset.univ.filter fun t : Fin m => w t ≠ 0).card ≤ k := by
        have hlt := Finset.card_le_card hw_supp
        rw [Finset.card_erase_of_mem hj_mem] at hlt
        omega
      exact ih w hwW hw_card i hwi

/-- The paper, Section 5.3 (four-line exterior-square irreducibility):
Suppose `ρ : Γ →* GL_4(K)` acts on an open/normal subgroup `H ≤ Γ` diagonally by four characters
`χ : Fin 4 → H → K` whose six pairwise products `χ_i · χ_j` (`i < j`) are pairwise distinct on `H`,
and suppose `Γ` permutes the four standard basis lines transitively on unordered pairs (i.e. for
every pair `r, c : Fin 6` there is `g ∈ Γ` mapping `e_{wedgePair r}` to a nonzero scalar multiple
of `e_{wedgePair c}` under `wedge2GL4 (ρ g)`). Then `wedge2GL4.comp ρ` is IRREDUCIBLE on `Γ`! -/
theorem wedge2_of_four_lines_irreducible {Γ K : Type*} [Group Γ] [Field K]
    (ρ : Γ →* GL (Fin 4) K) (H : Subgroup Γ)
    (χ : Fin 4 → H → K)
    (hdiag : ∀ (h : H) (i j : Fin 4),
      (ρ h.1).val i j = if i = j then χ i h else 0)
    (hdist : ∀ r c : Fin 6, r ≠ c →
      ∃ h : H, χ (wedgePair r).1 h * χ (wedgePair r).2 h ≠
               χ (wedgePair c).1 h * χ (wedgePair c).2 h)
    (htrans : ∀ r c : Fin 6, ∃ (g : Γ) (lam : K), lam ≠ 0 ∧
      Matrix.mulVec (wedge2GL4 (ρ g)).val (Pi.single r 1) = lam • Pi.single c 1) :
    IsIrreducibleOn (wedge2GL4.comp ρ) ⊤ := by
  refine ⟨by omega, fun W hW => ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    -- On `H`, `wedge2GL4 (ρ h)` acts diagonally with character `χ (wedgePair r).1 h * χ (wedgePair r).2 h`.
    let ψ : Fin 6 → H → K := fun r h => χ (wedgePair r).1 h * χ (wedgePair r).2 h
    have hH_act : ∀ (h : H) (v : Fin 6 → K), v ∈ W → (fun r => ψ r h * v r) ∈ W := by
      intro h v hv
      have hmul := hW h.1 trivial v hv
      have heq : Matrix.mulVec (wedge2GL4 (ρ h.1)).val v = fun r => ψ r h * v r := by
        ext r
        simp only [Matrix.mulVec, dotProduct, wedge2GL4, MonoidHom.coe_mk, OneHom.coe_mk,
          wedge2Mat, Matrix.of_apply, ψ]
        rw [Finset.sum_eq_single r]
        · have hne : (wedgePair r).1 ≠ (wedgePair r).2 := by fin_cases r <;> decide
          simp [hdiag h, hne]
        · intro c _ hcr
          have hzero : (ρ h.1).val (wedgePair r).1 (wedgePair c).1 *
                (ρ h.1).val (wedgePair r).2 (wedgePair c).2 -
              (ρ h.1).val (wedgePair r).1 (wedgePair c).2 *
                (ρ h.1).val (wedgePair r).2 (wedgePair c).1 = 0 := by
            have hne1 : ¬ ((wedgePair r).1 = (wedgePair c).1 ∧ (wedgePair r).2 = (wedgePair c).2) := by
              intro ⟨h1, h2⟩; apply hcr; revert r c h1 h2; decide
            have hne2 : ¬ ((wedgePair r).1 = (wedgePair c).2 ∧ (wedgePair r).2 = (wedgePair c).1) := by
              intro ⟨h1, h2⟩; revert r c h1 h2; decide
            simp only [hdiag h]
            by_cases a1 : (wedgePair r).1 = (wedgePair c).1 <;>
              by_cases a2 : (wedgePair r).2 = (wedgePair c).2 <;>
              by_cases b1 : (wedgePair r).1 = (wedgePair c).2 <;>
              by_cases b2 : (wedgePair r).2 = (wedgePair c).1 <;>
              simp_all
          rw [hzero, zero_mul]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      rwa [← heq]
    -- Since `W ≠ ⊥`, pick a nonzero `v ∈ W`, extract one basis vector `e_r ∈ W`, then transport to all `c`.
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hex : ∃ r : Fin 6, v r ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv0 (funext hall)
    obtain ⟨r₀, hr₀⟩ := hex
    have her₀ : Pi.single r₀ (1 : K) ∈ W :=
      mem_basis_of_diag_distinct_chars ψ hdist W hH_act v hvW r₀ hr₀
    have hall_basis : ∀ c : Fin 6, Pi.single c (1 : K) ∈ W := by
      intro c
      obtain ⟨g, lam, hlam, hgc⟩ := htrans r₀ c
      have hmem := hW g trivial (Pi.single r₀ 1) her₀
      change Matrix.mulVec (wedge2GL4 (ρ g)).val (Pi.single r₀ 1) ∈ W at hmem
      rw [hgc] at hmem
      have hscaled := W.smul_mem lam⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ hlam, one_smul] at hscaled
    rw [Submodule.eq_top_iff']
    intro x
    have hx : x = ∑ c : Fin 6, x c • Pi.single c (1 : K) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx]
    exact W.sum_mem fun c _ => W.smul_mem (x c) (hall_basis c)

/-! ### 3. Section 5.3: Two-Block Exchange Gives a Quadratic Self-Twist -/

/-- The paper, Section 5.3: if `ρ : Γ →* GL_n(K)` preserves a decomposition `V = W₁ ⊕ W₂`
on an index-2 subgroup `H ≤ Γ` and exchanges `W₁` and `W₂` on `Γ \ H` (with quadratic character
`η : Γ →* Kˣ` equal to `+1` on `H` and `-1` on `Γ \ H`), then `ρ` is isomorphic to its twist by
`η` via the linear involution equal to `+1` on `W₁` and `-1` on `W₂`. -/
theorem two_blocks_exchange_self_twist {Γ K : Type*} [Group Γ] [Field K] {n : ℕ}
    (ρ : Γ →* GL (Fin n) K) (η : Γ →* Kˣ)
    (W₁ W₂ : Submodule K (Fin n → K)) (hcompl : IsCompl W₁ W₂)
    (hplus : ∀ g : Γ, η g = 1 →
      (∀ v ∈ W₁, Matrix.mulVec (ρ g).val v ∈ W₁) ∧
      (∀ v ∈ W₂, Matrix.mulVec (ρ g).val v ∈ W₂))
    (hminus : ∀ g : Γ, η g = -1 →
      (∀ v ∈ W₁, Matrix.mulVec (ρ g).val v ∈ W₂) ∧
      (∀ v ∈ W₂, Matrix.mulVec (ρ g).val v ∈ W₁))
    (hquad : ∀ g : Γ, η g = 1 ∨ η g = -1) :
    ∃ P : GL (Fin n) K, ∀ g : Γ,
      P.val * (ρ g).val = ((η g : K) • (ρ g).val) * P.val := by
  -- Define `J : (Fin n → K) →ₗ[K] (Fin n → K)` equal to `+1` on `W₁` and `-1` on `W₂` via `IsCompl`.
  let e := Submodule.prodEquivOfIsCompl W₁ W₂ hcompl
  let p₁ : (Fin n → K) →ₗ[K] (Fin n → K) := W₁.subtype.comp ((LinearMap.fst K W₁ W₂).comp e.symm.toLinearMap)
  let p₂ : (Fin n → K) →ₗ[K] (Fin n → K) := W₂.subtype.comp ((LinearMap.snd K W₁ W₂).comp e.symm.toLinearMap)
  let J : (Fin n → K) →ₗ[K] (Fin n → K) := p₁ - p₂
  have hsum : ∀ v, p₁ v + p₂ v = v := fun v => e.apply_symm_apply v
  have hp1_mem : ∀ v, p₁ v ∈ W₁ := fun v => (e.symm v).1.2
  have hp2_mem : ∀ v, p₂ v ∈ W₂ := fun v => (e.symm v).2.2
  have hJ_W1 : ∀ v ∈ W₁, J v = v := by
    intro v hv
    have he : e.symm v = (⟨v, hv⟩, 0) := by
      apply e.injective
      rw [e.apply_symm_apply]
      change v = v + 0
      simp
    have h1 : p₁ v = v := by simp [p₁, he]
    have h2 : p₂ v = 0 := by simp [p₂, he]
    simp [J, h1, h2]
  have hJ_W2 : ∀ v ∈ W₂, J v = -v := by
    intro v hv
    have he : e.symm v = (0, ⟨v, hv⟩) := by
      apply e.injective
      rw [e.apply_symm_apply]
      change v = 0 + v
      simp
    have h1 : p₁ v = 0 := by simp [p₁, he]
    have h2 : p₂ v = v := by simp [p₂, he]
    simp [J, h1, h2]
  have hJ_sq : ∀ v, J (J v) = v := by
    intro v
    have hJv : J v = p₁ v - p₂ v := rfl
    rw [hJv, map_sub, hJ_W1 (p₁ v) (hp1_mem v), hJ_W2 (p₂ v) (hp2_mem v), sub_neg_eq_add, hsum v]
  let Pmat : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' J
  have hPsq : Pmat * Pmat = 1 := by
    rw [← LinearMap.toMatrix'_mul]
    have hJJ : J.comp J = LinearMap.id := LinearMap.ext fun v => hJ_sq v
    change LinearMap.toMatrix' (J.comp J) = 1
    rw [hJJ, LinearMap.toMatrix'_id]
  let P : GL (Fin n) K := ⟨Pmat, Pmat, hPsq, hPsq⟩
  refine ⟨P, fun g => ?_⟩
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  have hPmat_apply : ∀ u, Matrix.mulVec Pmat u = J u := fun u => by
    change Matrix.toLin' (LinearMap.toMatrix' J) u = J u
    rw [Matrix.toLin'_toMatrix']
  simp only [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_apply]
  change Matrix.mulVec Pmat (Matrix.mulVec (ρ g).val v) =
    Matrix.mulVec ((η g : K) • (ρ g).val) (Matrix.mulVec Pmat v)
  rw [hPmat_apply, hPmat_apply, Matrix.smul_mulVec]
  have hv1 : p₁ v ∈ W₁ := hp1_mem v
  have hv2 : p₂ v ∈ W₂ := hp2_mem v
  have hv_decomp : v = p₁ v + p₂ v := (hsum v).symm
  conv_lhs => rw [hv_decomp]
  conv_rhs => rw [hv_decomp]
  rcases hquad g with h1 | hm1
  · have hA := hplus g h1
    simp only [h1, Units.val_one, one_smul, Matrix.mulVec_add, map_add,
      hJ_W1 _ hv1, hJ_W2 _ hv2, hJ_W1 _ (hA.1 _ hv1), hJ_W2 _ (hA.2 _ hv2),
      Matrix.mulVec_neg]
  · have hA := hminus g hm1
    simp only [hm1, Units.val_neg, Units.val_one, neg_smul, one_smul, Matrix.mulVec_add,
      map_add, hJ_W1 _ hv1, hJ_W2 _ hv2, hJ_W2 _ (hA.1 _ hv1), hJ_W1 _ (hA.2 _ hv2),
      Matrix.mulVec_neg]
    abel

/-! ### 4. Section 3.1: Explicit Adjoint Representation `Ad : GL_2 → GL_3` on `sl_2` -/

/-- Explicit basis isomorphism `K^3 → sl_2(K)` sending `(a, b, c)` to `[[c, a], [b, -c]]`. -/
def toSL2 {K : Type*} [Ring K] (v : Fin 3 → K) : Matrix (Fin 2) (Fin 2) K :=
  !![v 2, v 0; v 1, -v 2]

/-- Inverse coordinate map `sl_2(K) → K^3` sending `M` to `(M 0 1, M 1 0, M 0 0)`. -/
def fromSL2 {K : Type*} [Ring K] (M : Matrix (Fin 2) (Fin 2) K) : Fin 3 → K :=
  ![M 0 1, M 1 0, M 0 0]

theorem toSL2_trace {K : Type*} [CommRing K] (v : Fin 3 → K) : (toSL2 v).trace = 0 := by
  simp [toSL2, Matrix.trace, Fin.sum_univ_two]

theorem fromSL2_toSL2 {K : Type*} [Ring K] (v : Fin 3 → K) : fromSL2 (toSL2 v) = v := by
  ext i; fin_cases i <;> simp [fromSL2, toSL2]

theorem toSL2_fromSL2 {K : Type*} [CommRing K] {M : Matrix (Fin 2) (Fin 2) K}
    (htr : M.trace = 0) : toSL2 (fromSL2 M) = M := by
  have h11 : M 1 1 = -M 0 0 := by
    have h0 : M 0 0 + M 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
    exact eq_neg_of_add_eq_zero_right h0
  ext i j; fin_cases i <;> fin_cases j <;> simp [toSL2, fromSL2, h11]

/-- Linear conjugation action `v ↦ fromSL2 (g * toSL2 v * g⁻¹)` on `K^3 ≃ sl_2(K)`. -/
def adjointGL2Lin {K : Type*} [CommRing K] (g : GL (Fin 2) K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) where
  toFun v := fromSL2 (g.val * toSL2 v * g⁻¹.val)
  map_add' u v := by
    have hadd : toSL2 (u + v) = toSL2 u + toSL2 v := by
      ext i j; fin_cases i <;> fin_cases j <;> (simp [toSL2]; try ring)
    rw [hadd, Matrix.mul_add, Matrix.add_mul]
    ext i; fin_cases i <;> simp [fromSL2]
  map_smul' c v := by
    have hsmul : toSL2 (c • v) = c • toSL2 v := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [toSL2]
    rw [hsmul, Matrix.mul_smul, Matrix.smul_mul]
    ext i; fin_cases i <;> simp [fromSL2]

theorem adjointGL2Lin_one {K : Type*} [CommRing K] :
    adjointGL2Lin (1 : GL (Fin 2) K) = LinearMap.id := by
  apply LinearMap.ext; intro v
  simp [adjointGL2Lin, fromSL2_toSL2]

theorem adjointGL2Lin_mul {K : Type*} [CommRing K] (g₁ g₂ : GL (Fin 2) K) :
    adjointGL2Lin (g₁ * g₂) = (adjointGL2Lin g₁).comp (adjointGL2Lin g₂) := by
  apply LinearMap.ext; intro v
  simp only [LinearMap.comp_apply, adjointGL2Lin, LinearMap.coe_mk, AddHom.coe_mk]
  have htr : (g₂.val * toSL2 v * g₂⁻¹.val).trace = 0 := by
    rw [Matrix.trace_mul_cycle, Units.inv_mul, Matrix.one_mul, toSL2_trace]
  rw [toSL2_fromSL2 htr]
  simp only [Units.val_mul, _root_.mul_inv_rev, Matrix.mul_assoc]

/-- Adjoint representation `Ad : GL_2(K) →* GL_3(K)` acting by conjugation on `sl_2(K)`. -/
def adjointGL2 {K : Type*} [Field K] : GL (Fin 2) K →* GL (Fin 3) K where
  toFun g :=
    ⟨LinearMap.toMatrix' (adjointGL2Lin g), LinearMap.toMatrix' (adjointGL2Lin g⁻¹),
      by rw [← LinearMap.toMatrix'_mul]
         change LinearMap.toMatrix' ((adjointGL2Lin g).comp (adjointGL2Lin g⁻¹)) = 1
         rw [← adjointGL2Lin_mul, mul_inv_cancel, adjointGL2Lin_one, LinearMap.toMatrix'_id],
      by rw [← LinearMap.toMatrix'_mul]
         change LinearMap.toMatrix' ((adjointGL2Lin g⁻¹).comp (adjointGL2Lin g)) = 1
         rw [← adjointGL2Lin_mul, inv_mul_cancel, adjointGL2Lin_one, LinearMap.toMatrix'_id]⟩
  map_one' := by
    apply Units.ext
    change LinearMap.toMatrix' (adjointGL2Lin (1 : GL (Fin 2) K)) = 1
    rw [adjointGL2Lin_one, LinearMap.toMatrix'_id]
  map_mul' g₁ g₂ := by
    apply Units.ext
    change LinearMap.toMatrix' (adjointGL2Lin (g₁ * g₂)) =
      LinearMap.toMatrix' (adjointGL2Lin g₁) * LinearMap.toMatrix' (adjointGL2Lin g₂)
    rw [← LinearMap.toMatrix'_mul]
    exact congrArg LinearMap.toMatrix' (adjointGL2Lin_mul g₁ g₂)

/-- A trivial (fixed) nonzero vector in a representation isomorphic to `Ad(ρ_f)` gives a nonzero
traceless `2 × 2` matrix commuting with `ρ_f`. -/
theorem exists_commuting_traceless_of_adjoint_trivial_line {Γ K : Type*} [Group Γ] [Field K]
    (ρ_P : Γ →* GL (Fin 3) K) (ρ_f : Γ →* GL (Fin 2) K)
    (P : GL (Fin 3) K) (hiso : ∀ g : Γ, P * ρ_P g * P⁻¹ = adjointGL2 (ρ_f g))
    (v : Fin 3 → K) (hv0 : v ≠ 0) (hfix : ∀ g : Γ, Matrix.mulVec (ρ_P g).val v = v) :
    ∃ M : Matrix (Fin 2) (Fin 2) K, M ≠ 0 ∧ M.trace = 0 ∧
      ∀ g : Γ, (ρ_f g).val * M = M * (ρ_f g).val := by
  let w : Fin 3 → K := Matrix.mulVec P.val v
  have hw0 : w ≠ 0 := by
    intro h0
    apply hv0
    have h1 := congrArg (Matrix.mulVec P⁻¹.val) h0
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  have hw_fix : ∀ g : Γ, adjointGL2Lin (ρ_f g) w = w := by
    intro g
    have hPg : (adjointGL2 (ρ_f g)).val * P.val = P.val * (ρ_P g).val := by
      have h1 : adjointGL2 (ρ_f g) * P = P * ρ_P g := by
        rw [← hiso g]; group
      exact congrArg Units.val h1
    rw [← Matrix.toLin'_toMatrix' (adjointGL2Lin (ρ_f g))]
    change Matrix.mulVec (adjointGL2 (ρ_f g)).val (Matrix.mulVec P.val v) = Matrix.mulVec P.val v
    rw [Matrix.mulVec_mulVec, hPg, ← Matrix.mulVec_mulVec, hfix g]
  refine ⟨toSL2 w, ?_, toSL2_trace w, ?_⟩
  · intro h0
    apply hw0
    have h1 := congrArg fromSL2 h0
    rw [fromSL2_toSL2] at h1
    ext i
    have hi := congr_fun h1 i
    fin_cases i <;> simpa [fromSL2] using hi
  · intro g
    have htr : ((ρ_f g).val * toSL2 w * (ρ_f g)⁻¹.val).trace = 0 := by
      rw [Matrix.trace_mul_cycle, Units.inv_mul, Matrix.one_mul, toSL2_trace]
    have hconj : (ρ_f g).val * toSL2 w * (ρ_f g)⁻¹.val = toSL2 w := by
      rw [← toSL2_fromSL2 htr]
      exact congrArg toSL2 (hw_fix g)
    calc (ρ_f g).val * toSL2 w
        = ((ρ_f g).val * toSL2 w * (ρ_f g)⁻¹.val) * (ρ_f g).val := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
      _ = toSL2 w * (ρ_f g).val := by rw [hconj]

/-! ### 5. Sections 4.2 & 5.4: Transitive Permutation of Pairwise Non-Isomorphic Irreducible Blocks -/

/-- Helper: every nonzero `H`-subrepresentation `W ≤ K^n` contains an irreducible `H`-subrep. -/
theorem exists_irred_subrep_on {Γ K : Type*} [Group Γ] [Field K] {n : ℕ}
    {ρ : Γ →* GL (Fin n) K} {H : Subgroup Γ}
    {W : Submodule K (Fin n → K)} (hW : IsSubrep ρ H W) (hWne : W ≠ ⊥) :
    ∃ A : Submodule K (Fin n → K), A ≤ W ∧ IsSubrep ρ H A ∧ A ≠ ⊥ ∧
      ∀ U : Submodule K (Fin n → K), U ≤ A → IsSubrep ρ H U → U = ⊥ ∨ U = A := by
  classical
  have hex : ∃ d : ℕ, 0 < d ∧ ∃ A : Submodule K (Fin n → K),
      A ≤ W ∧ IsSubrep ρ H A ∧ Module.finrank K A = d := by
    refine ⟨Module.finrank K W, ?_, W, le_rfl, hW, rfl⟩
    by_contra h0
    exact hWne (Submodule.finrank_eq_zero.mp (by omega))
  let d := Nat.find hex
  obtain ⟨hd_pos, A, hAW, hAsub, hAdim⟩ := Nat.find_spec hex
  refine ⟨A, hAW, hAsub, fun hbot => by rw [hbot, finrank_bot] at hAdim; omega, fun U hUA hUsub => ?_⟩
  by_cases hUbot : U = ⊥
  · exact Or.inl hUbot
  · right
    have hUpos : 0 < Module.finrank K U := by
      by_contra h0; exact hUbot (Submodule.finrank_eq_zero.mp (by omega))
    have hUle : Module.finrank K U ≤ d := (Submodule.finrank_mono hUA).trans_eq hAdim
    have hUge : d ≤ Module.finrank K U :=
      Nat.find_min' hex ⟨hUpos, U, hUA.trans hAW, hUsub, rfl⟩
    exact Submodule.eq_of_le_of_finrank_eq hUA (by omega)

/-- The paper, §§4.2 & 5.4: if `K^n = ⨁_{i : Fin ℓ} U i` is a direct sum of `ℓ` pairwise
non-isomorphic irreducible `H`-subrepresentations permuted transitively by `Γ`, then `ρ` is
irreducible on `Γ`! (Pure Schur's lemma, zero external inputs.) -/
theorem irreducible_of_transitive_distinct_irred_blocks
    {Γ K : Type*} [Group Γ] [Field K] {n ℓ : ℕ} (hn : 0 < n)
    (ρ : Γ →* GL (Fin n) K) (H : Subgroup Γ)
    (U : Fin ℓ → Submodule K (Fin n → K))
    (hindep : iSupIndep U) (hspan : iSup U = ⊤)
    (hirr : ∀ i : Fin ℓ, IsSubrep ρ H (U i) ∧ U i ≠ ⊥ ∧
      ∀ A : Submodule K (Fin n → K), A ≤ U i → IsSubrep ρ H A → A = ⊥ ∨ A = U i)
    (hnoniso : ∀ i j : Fin ℓ, i ≠ j →
      ¬ ∃ f : U i ≃ₗ[K] U j, ∀ (h : H) (x : U i),
        (f ⟨Matrix.mulVec (ρ h.1).val x.1, (hirr i).1 h.1 h.2 x.1 x.2⟩).1 =
          Matrix.mulVec (ρ h.1).val (f x).1)
    (htrans : ∀ i j : Fin ℓ, ∃ g : Γ,
      (U i).map (Matrix.mulVecLin (ρ g).val) = U j) :
    IsIrreducibleOn ρ ⊤ := by
  classical
  refine ⟨hn, fun W hW => ?_⟩
  by_cases hWbot : W = ⊥
  · exact Or.inl hWbot
  · right
    -- Direct-sum equivalence `e : (DirectSum (Fin ℓ) fun i => U i) ≃ₗ[K] (Fin n → K)` and projections `proj i`.
    have hint : DirectSum.IsInternal U :=
      (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top U).mpr ⟨hindep, hspan⟩
    let e : (DirectSum (Fin ℓ) fun i => U i) ≃ₗ[K] (Fin n → K) :=
      LinearEquiv.ofBijective (DirectSum.coeLinearMap U) hint
    let proj : ∀ i : Fin ℓ, (Fin n → K) →ₗ[K] U i := fun i =>
      (DirectSum.component K (Fin ℓ) (fun j => U j) i).comp e.symm.toLinearMap
    have hsum_ds : ∀ x : DirectSum (Fin ℓ) (fun j => U j),
        e x = ∑ i : Fin ℓ, ((x i : U i) : Fin n → K) := fun x => by
      change DirectSum.coeLinearMap U x = _
      rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum]
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
        have hx0 : x i = 0 := DFinsupp.notMem_support_iff.mp hi
        simp [hx0]
    have hsum_proj : ∀ v : Fin n → K, (∑ i : Fin ℓ, (proj i v : Fin n → K)) = v := fun v => by
      calc (∑ i : Fin ℓ, (proj i v : Fin n → K))
          = e (e.symm v) := (hsum_ds (e.symm v)).symm
        _ = v := e.apply_symm_apply v
    have hproj_equiv : ∀ (i : Fin ℓ) (h : H) (v : Fin n → K),
        (proj i (Matrix.mulVec (ρ h.1).val v) : Fin n → K) =
          Matrix.mulVec (ρ h.1).val (proj i v : Fin n → K) := by
      intro i h v
      -- Build the element `y ∈ DirectSum (Fin ℓ) fun j => U j` with `y j = ρ(h) (proj j v)`: its `e`-image is `ρ(h) v`!
      let y : DirectSum (Fin ℓ) (fun j => U j) := DirectSum.mk (fun j => U j) Finset.univ
        (fun j => ⟨Matrix.mulVec (ρ h.1).val (proj j v : Fin n → K),
          (hirr j).1 h.1 h.2 _ (proj j v).2⟩)
      have hey : e y = Matrix.mulVec (ρ h.1).val v := by
        rw [hsum_ds y]
        have hcomp : ∀ j : Fin ℓ, ((y j : U j) : Fin n → K) =
            Matrix.mulVec (ρ h.1).val (proj j v : Fin n → K) := fun j => by
          dsimp only [y]
          rw [DirectSum.mk_apply_of_mem (Finset.mem_univ j)]
        simp_rw [hcomp]
        rw [← Matrix.mulVec_sum, hsum_proj v]
      have hsy : e.symm (Matrix.mulVec (ρ h.1).val v) = y := by
        rw [← hey, e.symm_apply_apply]
      change ((e.symm (Matrix.mulVec (ρ h.1).val v) i : U i) : Fin n → K) = _
      rw [hsy]
      dsimp only [y]
      rw [DirectSum.mk_apply_of_mem (Finset.mem_univ i)]
    -- Pick an irreducible `H`-subrep `A ≤ W`.
    obtain ⟨A, hAW, hAsub, hAne, hAirr⟩ :=
      exists_irred_subrep_on (fun h _ v hv => hW h trivial v hv) hWbot
    -- Helper: for each `i`, either `proj i|_A = 0` or `proj i|_A : A ≃ₗ[K] U i` is an `H`-equiv iso!
    let pA : ∀ i : Fin ℓ, A →ₗ[K] U i := fun i => (proj i).comp A.subtype
    have hschur : ∀ i : Fin ℓ,
        (∀ x : A, pA i x = 0) ∨
        ∃ f : A ≃ₗ[K] U i, ∀ (h : H) (x : A),
          (f ⟨Matrix.mulVec (ρ h.1).val x.1, hAsub h.1 h.2 x.1 x.2⟩).1 =
            Matrix.mulVec (ρ h.1).val (f x).1 := by
      intro i
      by_cases hzero : ∀ x : A, pA i x = 0
      · exact Or.inl hzero
      · right
        -- `ker (pA i)` mapped into `Fin n → K` is an `H`-subrep of `A`, hence `⊥`!
        let K_sub : Submodule K (Fin n → K) := (LinearMap.ker (pA i)).map A.subtype
        have hK_le : K_sub ≤ A := Submodule.map_subtype_le A _
        have hK_sub : IsSubrep ρ H K_sub := by
          rintro h hh _ ⟨x, hx, rfl⟩
          refine ⟨⟨Matrix.mulVec (ρ h).val x.1, hAsub h hh x.1 x.2⟩, ?_, rfl⟩
          simp only [SetLike.mem_coe, LinearMap.mem_ker] at hx ⊢
          apply Subtype.ext
          change (proj i (Matrix.mulVec (ρ h).val x.1) : Fin n → K) = 0
          rw [hproj_equiv i ⟨h, hh⟩ x.1]
          have hx0 : (proj i x.1 : Fin n → K) = 0 := congrArg Subtype.val hx
          rw [hx0, Matrix.mulVec_zero]
        have hK_ne_A : K_sub ≠ A := by
          intro hEq
          apply hzero
          intro x
          have hxmem : x.1 ∈ K_sub := by rw [hEq]; exact x.2
          rcases hxmem with ⟨y, hy, hyx⟩
          have : y = x := Subtype.ext hyx
          subst this
          exact hy
        have hK_bot : K_sub = ⊥ := (hAirr K_sub hK_le hK_sub).resolve_right hK_ne_A
        have hinj : Function.Injective (pA i) := by
          rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
          intro x hx
          have hmem : x.1 ∈ K_sub := ⟨x, hx, rfl⟩
          rw [hK_bot, Submodule.mem_bot] at hmem
          exact Subtype.ext hmem
        -- `range (pA i)` mapped into `Fin n → K` is an `H`-subrep of `U i`, hence `U i`!
        let R_sub : Submodule K (Fin n → K) := (LinearMap.range (pA i)).map (U i).subtype
        have hR_le : R_sub ≤ U i := Submodule.map_subtype_le (U i) _
        have hR_sub : IsSubrep ρ H R_sub := by
          rintro h hh _ ⟨y, ⟨x, rfl⟩, rfl⟩
          refine ⟨pA i ⟨Matrix.mulVec (ρ h).val x.1, hAsub h hh x.1 x.2⟩, ⟨_, rfl⟩, ?_⟩
          exact hproj_equiv i ⟨h, hh⟩ x.1
        have hR_ne_bot : R_sub ≠ ⊥ := by
          intro hbot
          apply hzero
          intro x
          have hmem : (pA i x : Fin n → K) ∈ R_sub := ⟨pA i x, ⟨x, rfl⟩, rfl⟩
          rw [hbot, Submodule.mem_bot] at hmem
          exact Subtype.ext hmem
        have hR_eq : R_sub = U i := ((hirr i).2.2 R_sub hR_le hR_sub).resolve_left hR_ne_bot
        have hsurj : Function.Surjective (pA i) := by
          intro y
          have hmem : y.1 ∈ R_sub := by rw [hR_eq]; exact y.2
          rcases hmem with ⟨z, ⟨x, rfl⟩, hzy⟩
          exact ⟨x, Subtype.ext hzy⟩
        exact ⟨LinearEquiv.ofBijective (pA i) ⟨hinj, hsurj⟩, fun h x => hproj_equiv i h x.1⟩
    -- Pick `i₀` with `pA i₀ ≠ 0` (exists because `A ≠ ⊥` and `∑ proj i v = v`).
    have hex_i₀ : ∃ i₀ : Fin ℓ, ¬ ∀ x : A, pA i₀ x = 0 := by
      obtain ⟨v, hvA, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hAne
      by_contra hall
      push Not at hall
      apply hv0
      rw [← hsum_proj v]
      refine Finset.sum_eq_zero fun i _ => ?_
      exact congrArg Subtype.val (hall i ⟨v, hvA⟩)
    obtain ⟨i₀, hi₀⟩ := hex_i₀
    obtain ⟨f₀, hf₀⟩ := (hschur i₀).resolve_left hi₀
    -- For every `j ≠ i₀`, `pA j = 0` (else `f₀.symm.trans f_j` contradicts `hnoniso i₀ j`!).
    have hother_zero : ∀ j : Fin ℓ, j ≠ i₀ → ∀ x : A, pA j x = 0 := by
      intro j hji
      rcases hschur j with hz | ⟨fj, hfj⟩
      · exact hz
      · exfalso
        refine hnoniso i₀ j hji.symm ⟨f₀.symm.trans fj, fun h y => ?_⟩
        simp only [LinearEquiv.trans_apply]
        have hsymm : f₀.symm ⟨Matrix.mulVec (ρ h.1).val y.1, (hirr i₀).1 h.1 h.2 y.1 y.2⟩ =
            ⟨Matrix.mulVec (ρ h.1).val (f₀.symm y).1, hAsub h.1 h.2 _ (f₀.symm y).2⟩ := by
          apply f₀.injective
          rw [f₀.apply_symm_apply]
          apply Subtype.ext
          rw [hf₀ h (f₀.symm y), f₀.apply_symm_apply]
        rw [hsymm]
        exact hfj h (f₀.symm y)
    -- Therefore `A ≤ U i₀`, hence `A = U i₀ ≤ W`!
    have hA_le_Ui₀ : A ≤ U i₀ := by
      intro v hv
      have h1 : v = (proj i₀ v : Fin n → K) := by
        calc v = ∑ i : Fin ℓ, (proj i v : Fin n → K) := (hsum_proj v).symm
          _ = (proj i₀ v : Fin n → K) :=
              Finset.sum_eq_single i₀
                (fun j _ hji => congrArg Subtype.val (hother_zero j hji ⟨v, hv⟩))
                (fun h => absurd (Finset.mem_univ i₀) h)
      rw [h1]
      exact (proj i₀ v).2
    have hUi₀_le_W : U i₀ ≤ W := by
      have hEq : A = U i₀ := ((hirr i₀).2.2 A hA_le_Ui₀ hAsub).resolve_left hAne
      rwa [← hEq]
    -- By transitivity `htrans`, EVERY `U j ≤ W`, so `⊤ = iSup U ≤ W`!
    rw [eq_top_iff, ← hspan]
    refine iSup_le fun j => ?_
    obtain ⟨g, hg⟩ := htrans i₀ j
    rw [← hg]
    rintro _ ⟨v, hv, rfl⟩
    exact hW g trivial v (hUi₀_le_W hv)

/-! ### 6. Section 4.3: Prime-Order Self-Twist Eigenspace Splitting on an Irreducible Subrep -/

/-- The paper, Section 4.3: if an irreducible `Γ`-subrep `W ≤ K^n` (over an algebraically
closed field `K`) admits an invertible intertwiner `T : GL_n(K)` preserving `W` with
`T * (χ g • ρ g) = ρ g * T` for a nontrivial prime-order character `χ : Γ →* Kˣ` (`χ^ℓ = 1`,
`ℓ` prime), then `ℓ * dim E = dim W` for a nonzero `(ker χ)`-stable subspace `E ≤ W`! -/
theorem prime_selftwist_irred_subrep_eigenspace
    {Γ K : Type*} [Group Γ] [Field K] [IsAlgClosed K] {n ℓ : ℕ}
    (hℓ : ℓ.Prime) (ρ : Γ →* GL (Fin n) K)
    (W : Submodule K (Fin n → K))
    (hWsub : IsSubrep ρ ⊤ W) (hWne : W ≠ ⊥)
    (hWirr : ∀ U : Submodule K (Fin n → K), U ≤ W → IsSubrep ρ ⊤ U → U = ⊥ ∨ U = W)
    (χ : Γ →* Kˣ) (hχ_nt : ∃ g₀ : Γ, χ g₀ ≠ 1) (hχ_ord : ∀ g : Γ, χ g ^ ℓ = 1)
    (T : GL (Fin n) K) (hTW : ∀ v ∈ W, Matrix.mulVec T.val v ∈ W)
    (hTint : ∀ g : Γ, T.val * ((χ g : K) • (ρ g).val) = (ρ g).val * T.val) :
    ∃ E : Submodule K (Fin n → K), E ≤ W ∧ IsSubrep ρ χ.ker E ∧
      ℓ * Module.finrank K E = Module.finrank K W := by
  classical
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  obtain ⟨g₀, hg₀⟩ := hχ_nt
  let ζ : Kˣ := χ g₀
  -- Order of `ζ` is `ℓ` (since `ζ ≠ 1`, `ζ^ℓ = 1`, `ℓ` prime), so `k ↦ ζ^k` is injective on `Fin ℓ`.
  have hord_ζ : orderOf ζ = ℓ := by
    have hdvd : orderOf ζ ∣ ℓ := orderOf_dvd_of_pow_eq_one (hχ_ord g₀)
    rcases hℓ.eq_one_or_self_of_dvd _ hdvd with h1 | hself
    · exact absurd (orderOf_eq_one_iff.mp h1) hg₀
    · exact hself
  have hζ_inj : Function.Injective (fun k : Fin ℓ => (ζ ^ k.val : K)) := by
    intro a b hab
    have hu : ζ ^ a.val = ζ ^ b.val := Units.ext hab
    have hmod : a.val ≡ b.val [MOD orderOf ζ] := pow_eq_pow_iff_modEq.mp hu
    rw [hord_ζ] at hmod
    have ha : a.val % ℓ = a.val := Nat.mod_eq_of_lt a.isLt
    have hb : b.val % ℓ = b.val := Nat.mod_eq_of_lt b.isLt
    exact Fin.ext (ha ▸ hb ▸ hmod)
  -- Every `χ g` is a power `ζ^r` for some `r : Fin ℓ` (since `X^ℓ - 1` has at most `ℓ` roots in `K`!).
  have hχ_pow : ∀ g : Γ, ∃ r : Fin ℓ, χ g = ζ ^ r.val := by
    intro g
    let S : Finset K := Finset.univ.image (fun k : Fin ℓ => (ζ ^ k.val : K))
    have hScard : S.card = ℓ := by
      rw [Finset.card_image_of_injective _ hζ_inj]; simp
    let P : Polynomial K := Polynomial.X ^ ℓ - Polynomial.C 1
    have hPdeg : P.natDegree = ℓ := Polynomial.natDegree_X_pow_sub_C
    have hPne : P ≠ 0 := by
      intro h0
      have hdeg := congrArg Polynomial.natDegree h0
      rw [hPdeg, Polynomial.natDegree_zero] at hdeg
      exact hℓ.ne_zero hdeg
    have hSub_roots : S.val ⊆ P.roots := by
      intro x hx
      rw [Finset.mem_val, Finset.mem_image] at hx
      rcases hx with ⟨k, _, rfl⟩
      rw [Polynomial.mem_roots hPne, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      have h1 : (ζ ^ k.val : Kˣ) ^ ℓ = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hχ_ord g₀, one_pow]
      have h2 : ((ζ ^ k.val : Kˣ) : K) ^ ℓ = 1 := by
        rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
      simpa using sub_eq_zero.mpr h2
    have hnodup : S.val.Nodup := S.nodup
    have hle_roots : S.val ≤ P.roots := (Multiset.le_iff_subset hnodup).mpr hSub_roots
    have hcard_le : P.roots.card ≤ ℓ := by
      calc P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
        _ = ℓ := hPdeg
    have hroots_eq : S.val = P.roots :=
      Multiset.eq_of_le_of_card_le hle_roots (by rw [Finset.card_val, hScard]; exact hcard_le)
    have hmem : (χ g : K) ∈ P.roots := by
      rw [Polynomial.mem_roots hPne, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      have h2 : (χ g : K) ^ ℓ = 1 := by
        rw [← Units.val_pow_eq_pow_val, hχ_ord g, Units.val_one]
      exact sub_eq_zero.mpr h2
    rw [← hroots_eq, Finset.mem_val, Finset.mem_image] at hmem
    rcases hmem with ⟨r, _, hr⟩
    exact ⟨r, Units.ext hr.symm⟩
  -- Restrict `T` to an endomorphism `TW : W →ₗ[K] W` and pick an eigenvalue `lam ∈ Kˣ`.
  let TW : Module.End K W := LinearMap.restrict (Matrix.mulVecLin T.val) hTW
  have hW_nontriv : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hWne
  obtain ⟨lam, hlam_ev⟩ := Module.End.exists_eigenvalue TW
  have hlam0 : lam ≠ 0 := by
    intro h0
    subst h0
    obtain ⟨v, hvmem, hv0⟩ := hlam_ev.exists_hasEigenvector
    have hTv0 : Matrix.mulVec T.val v.1 = 0 := by
      have h1 : TW v = 0 := by simpa using Module.End.mem_eigenspace_iff.mp hvmem
      exact congrArg Subtype.val h1
    apply hv0
    apply Subtype.ext
    have h1 := congrArg (Matrix.mulVec T⁻¹.val) hTv0
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  -- Define the `ℓ` eigenspaces `E k` inside `W` for eigenvalues `(ζ^k) * lam` (`k : Fin ℓ`).
  let mu : Fin ℓ → K := fun k => (ζ ^ k.val : K) * lam
  have hmu_inj : Function.Injective mu := fun a b hab =>
    hζ_inj (mul_right_cancel₀ hlam0 hab)
  let E_W : Fin ℓ → Submodule K W := fun k => Module.End.eigenspace TW (mu k)
  let E : Fin ℓ → Submodule K (Fin n → K) := fun k => (E_W k).map W.subtype
  have hT_comm_g : ∀ (g : Γ) (v : Fin n → K),
      Matrix.mulVec T.val (Matrix.mulVec (ρ g).val v) =
        ((χ g)⁻¹ : K) • Matrix.mulVec (ρ g).val (Matrix.mulVec T.val v) := by
    intro g v
    have h1 : T.val * (ρ g).val = ((χ g)⁻¹ : K) • ((ρ g).val * T.val) := by
      have h0 := hTint g
      rw [Matrix.mul_smul] at h0
      have h2 := congrArg (fun M => ((χ g)⁻¹ : K) • M) h0
      simpa [smul_smul, Units.inv_mul] using h2
    rw [Matrix.mulVec_mulVec, h1, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  -- For any `g` with `χ g = ζ^r`, `ρ g` maps `E k` into `E ((k + (ℓ - r)) % ℓ)`!
  have hρ_shift : ∀ (g : Γ) (r : Fin ℓ), χ g = ζ ^ r.val →
      ∀ (k : Fin ℓ) (v : Fin n → K), v ∈ E k →
        Matrix.mulVec (ρ g).val v ∈ E ⟨(k.val + (ℓ - r.val)) % ℓ, Nat.mod_lt _ hℓ.pos⟩ := by
    intro g r hr k v hv
    rcases hv with ⟨x, hx, rfl⟩
    have hx_eq : Matrix.mulVec T.val x.1 = mu k • x.1 :=
      congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hx)
    let y : W := ⟨Matrix.mulVec (ρ g).val x.1, hWsub g trivial x.1 x.2⟩
    refine ⟨y, Module.End.mem_eigenspace_iff.mpr ?_, rfl⟩
    apply Subtype.ext
    change Matrix.mulVec T.val (Matrix.mulVec (ρ g).val x.1) =
      mu ⟨(k.val + (ℓ - r.val)) % ℓ, Nat.mod_lt _ hℓ.pos⟩ • Matrix.mulVec (ρ g).val x.1
    rw [hT_comm_g g x.1, hx_eq, Matrix.mulVec_smul, smul_smul]
    congr 1
    have hpow_u : (χ g)⁻¹ * ζ ^ k.val = ζ ^ ((k.val + (ℓ - r.val)) % ℓ) := by
      rw [hr]
      have hinv : (ζ ^ r.val)⁻¹ = ζ ^ (ℓ - r.val) := by
        apply inv_eq_of_mul_eq_one_right
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt r.isLt), hχ_ord g₀]
      rw [hinv, ← pow_add, ← pow_mod_orderOf, hord_ζ, add_comm]
    have hpow_eq : ((χ g)⁻¹ : K) * (ζ ^ k.val : K) = (ζ ^ ((k.val + (ℓ - r.val)) % ℓ) : K) := by
      simpa using congrArg Units.val hpow_u
    simp only [mu, ← mul_assoc, hpow_eq]
  -- `iSup E` is a nonzero `Γ`-subrep of `W`, hence `iSup E = W`!
  have hsup_le : iSup E ≤ W := iSup_le fun k => Submodule.map_subtype_le W (E_W k)
  have hsup_sub : IsSubrep ρ ⊤ (iSup E) := by
    intro g _ v hv
    have hle : (iSup E).map (Matrix.mulVecLin (ρ g).val) ≤ iSup E := by
      rw [Submodule.map_iSup]
      refine iSup_le fun k => ?_
      obtain ⟨r, hr⟩ := hχ_pow g
      rintro _ ⟨u, hu, rfl⟩
      exact Submodule.mem_iSup_of_mem _ (hρ_shift g r hr k u hu)
    exact hle ⟨v, hv, rfl⟩
  have hE0_ne : E 0 ≠ ⊥ := by
    obtain ⟨v, hvmem, hv0⟩ := hlam_ev.exists_hasEigenvector
    intro hbot
    have hmem : v.1 ∈ E 0 := ⟨v, by
      have hmu0 : mu 0 = lam := by simp [mu]
      change v ∈ Module.End.eigenspace TW (mu 0)
      rw [hmu0]; exact hvmem, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hv0 (Subtype.ext hmem)
  have hsup_ne : iSup E ≠ ⊥ := fun hbot =>
    hE0_ne (le_bot_iff.mp (hbot ▸ le_iSup E 0))
  have hsup_eq : iSup E = W := (hWirr (iSup E) hsup_le hsup_sub).resolve_left hsup_ne
  -- All `E k` have the same `finrank` as `E 0`!
  have hdim_eq : ∀ k : Fin ℓ, Module.finrank K (E k) = Module.finrank K (E 0) := by
    have hstep_le : ∀ k : Fin ℓ,
        Module.finrank K (E k) ≤
          Module.finrank K (E ⟨(k.val + (ℓ - 1)) % ℓ, Nat.mod_lt _ hℓ.pos⟩) := by
      intro k
      let f : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
        { toFun := Matrix.mulVec (ρ g₀).val
          invFun := Matrix.mulVec (ρ g₀)⁻¹.val
          map_add' := Matrix.mulVec_add _
          map_smul' := Matrix.mulVec_smul _
          left_inv := fun v => by rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
          right_inv := fun v => by rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] }
      have h1 : (E k).map f.toLinearMap ≤ E ⟨(k.val + (ℓ - 1)) % ℓ, Nat.mod_lt _ hℓ.pos⟩ := by
        rintro _ ⟨u, hu, rfl⟩
        exact hρ_shift g₀ ⟨1, hℓ.one_lt⟩ (by simp [ζ]) k u hu
      calc Module.finrank K (E k)
          = Module.finrank K ((E k).map f.toLinearMap) := (LinearEquiv.finrank_map_eq f (E k)).symm
        _ ≤ Module.finrank K (E ⟨(k.val + (ℓ - 1)) % ℓ, Nat.mod_lt _ hℓ.pos⟩) :=
            Submodule.finrank_mono h1
    have hstep_inv_le : ∀ k : Fin ℓ,
        Module.finrank K (E k) ≤
          Module.finrank K (E ⟨(k.val + 1) % ℓ, Nat.mod_lt _ hℓ.pos⟩) := by
      intro k
      let f : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
        { toFun := Matrix.mulVec (ρ g₀⁻¹).val
          invFun := Matrix.mulVec (ρ g₀⁻¹)⁻¹.val
          map_add' := Matrix.mulVec_add _
          map_smul' := Matrix.mulVec_smul _
          left_inv := fun v => by rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
          right_inv := fun v => by rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] }
      have hχinv : χ g₀⁻¹ = ζ ^ (ℓ - 1) := by
        rw [map_inv]
        apply inv_eq_of_mul_eq_one_right
        have h1 : 1 + (ℓ - 1) = ℓ := by have := hℓ.one_lt; omega
        calc ζ * ζ ^ (ℓ - 1) = ζ ^ 1 * ζ ^ (ℓ - 1) := by simp
          _ = ζ ^ (1 + (ℓ - 1)) := (pow_add _ _ _).symm
          _ = 1 := by rw [h1]; exact hχ_ord g₀
      have h1 : (E k).map f.toLinearMap ≤ E ⟨(k.val + 1) % ℓ, Nat.mod_lt _ hℓ.pos⟩ := by
        rintro _ ⟨u, hu, rfl⟩
        have h2 := hρ_shift g₀⁻¹ ⟨ℓ - 1, Nat.sub_lt hℓ.pos Nat.zero_lt_one⟩ hχinv k u hu
        have hsub : ℓ - (ℓ - 1) = 1 := by have := hℓ.one_lt; omega
        change Matrix.mulVec (ρ g₀⁻¹).val u ∈ _
        simpa [hsub] using h2
      calc Module.finrank K (E k)
          = Module.finrank K ((E k).map f.toLinearMap) := (LinearEquiv.finrank_map_eq f (E k)).symm
        _ ≤ Module.finrank K (E ⟨(k.val + 1) % ℓ, Nat.mod_lt _ hℓ.pos⟩) :=
            Submodule.finrank_mono h1
    have hstep_eq : ∀ k : Fin ℓ,
        Module.finrank K (E k) =
          Module.finrank K (E ⟨(k.val + 1) % ℓ, Nat.mod_lt _ hℓ.pos⟩) := by
      intro k
      apply le_antisymm (hstep_inv_le k)
      have hback := hstep_le ⟨(k.val + 1) % ℓ, Nat.mod_lt _ hℓ.pos⟩
      have hmod : ((k.val + 1) % ℓ + (ℓ - 1)) % ℓ = k.val := by
        rw [Nat.mod_add_mod, add_assoc]
        have h1 : 1 + (ℓ - 1) = ℓ := by have := hℓ.one_lt; omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
      have hfin : (⟨((k.val + 1) % ℓ + (ℓ - 1)) % ℓ, Nat.mod_lt _ hℓ.pos⟩ : Fin ℓ) = k :=
        Fin.ext hmod
      rwa [hfin] at hback
    have hnat : ∀ (m : ℕ) (hm : m < ℓ), Module.finrank K (E ⟨m, hm⟩) = Module.finrank K (E 0) := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ j ih =>
        intro hjl
        have hprev := ih (Nat.lt_of_succ_lt hjl)
        have h1 := hstep_eq ⟨j, Nat.lt_of_succ_lt hjl⟩
        have hfin : (⟨(j + 1) % ℓ, Nat.mod_lt _ hℓ.pos⟩ : Fin ℓ) = ⟨j + 1, hjl⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hjl)
        rw [hfin] at h1
        exact h1.symm.trans hprev
    intro k
    exact hnat k.val k.isLt
  -- Independence of `E_W` and `iSup E_W = ⊤` gives `finrank K W = ∑ k, finrank K (E k)`!
  have hindep_W : iSupIndep E_W :=
    (Module.End.eigenspaces_iSupIndep TW).comp hmu_inj
  have hsup_W : iSup E_W = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x.1 ∈ iSup E := hsup_eq.symm ▸ x.2
    rw [← Submodule.map_iSup] at hx
    rcases hx with ⟨y, hy, hyx⟩
    have hxy : x = y := Subtype.ext hyx.symm
    rwa [hxy]
  have hint_W : DirectSum.IsInternal E_W :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top E_W).mpr ⟨hindep_W, hsup_W⟩
  let eW : (DirectSum (Fin ℓ) fun k => E_W k) ≃ₗ[K] W :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap E_W) hint_W
  let ePi : (DirectSum (Fin ℓ) fun k => E_W k) ≃ₗ[K] (∀ k : Fin ℓ, E_W k) :=
    DirectSum.linearEquivFunOnFintype K (Fin ℓ) (fun k => E_W k)
  have hdim_sum : Module.finrank K W = ∑ k : Fin ℓ, Module.finrank K (E k) := by
    calc Module.finrank K W
        = Module.finrank K (DirectSum (Fin ℓ) fun k => E_W k) := (LinearEquiv.finrank_eq eW).symm
      _ = Module.finrank K (∀ k : Fin ℓ, E_W k) := LinearEquiv.finrank_eq ePi
      _ = ∑ k : Fin ℓ, Module.finrank K (E_W k) := Module.finrank_pi_fintype K
      _ = ∑ k : Fin ℓ, Module.finrank K (E k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            exact LinearEquiv.finrank_eq
              (Submodule.equivMapOfInjective W.subtype (Submodule.injective_subtype W) (E_W k))
  -- `E 0` is `(ker χ)`-stable!
  refine ⟨E 0, Submodule.map_subtype_le W (E_W 0), ?_, ?_⟩
  · intro g hg v hv
    have hχg : χ g = 1 := hg
    have h1 := hρ_shift g ⟨0, hℓ.pos⟩ (by simpa using hχg) 0 v hv
    have hfin : (⟨((0 : Fin ℓ).val + (ℓ - 0)) % ℓ, Nat.mod_lt _ hℓ.pos⟩ : Fin ℓ) = 0 := by
      apply Fin.ext; simp
    rwa [hfin] at h1
  · rw [hdim_sum]
    simp_rw [hdim_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-! ### 7. Section 5.3: Four-Line Monomial Action Helpers -/

private theorem wedgePair_eq_iff (k c : Fin 6) :
    (((wedgePair k).1 = (wedgePair c).1 ∧ (wedgePair k).2 = (wedgePair c).2) ∨
     ((wedgePair k).1 = (wedgePair c).2 ∧ (wedgePair k).2 = (wedgePair c).1)) ↔ k = c := by
  revert k c; decide

/-- If `U' : Γ →* GL_4(K)` acts monomially on the 4 standard basis lines via `φ : Γ →* S_4`,
then `wedge2GL4 (U' g)` maps `e_r` to a nonzero multiple of `e_c` whenever `φ g` sends the
unordered pair of `r` to that of `c`. -/
theorem wedge2_monomial_of_four_lines {Γ K : Type*} [Group Γ] [Field K]
    (U' : Γ →* GL (Fin 4) K) (G : Subgroup (Equiv.Perm (Fin 4)))
    (φ : Γ →* G)
    (hmono : ∀ (g : Γ) (i : Fin 4), ∃ lam : K, lam ≠ 0 ∧
      Matrix.mulVec (U' g).val (Pi.single i 1) = lam • Pi.single ((φ g).1 i) 1)
    (g : Γ) (r c : Fin 6)
    (hmap : ({(wedgePair r).1, (wedgePair r).2} : Finset (Fin 4)).map (φ g).1.toEmbedding =
      {(wedgePair c).1, (wedgePair c).2}) :
    ∃ lam : K, lam ≠ 0 ∧
      Matrix.mulVec (wedge2GL4 (U' g)).val (Pi.single r 1) = lam • Pi.single c 1 := by
  classical
  have hcol : ∀ (j : Fin 4), ∃ lam : K, lam ≠ 0 ∧
      ∀ i : Fin 4, (U' g).val i j = if i = (φ g).1 j then lam else 0 := by
    intro j
    obtain ⟨lam, hlam, hmul⟩ := hmono g j
    refine ⟨lam, hlam, fun i => ?_⟩
    have hi := congr_fun hmul i
    simp only [Matrix.mulVec_single, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hi
    by_cases hij : i = (φ g).1 j
    · subst hij; simpa using hi
    · simpa [hij] using hi
  obtain ⟨l1, hl1, hc1⟩ := hcol (wedgePair r).1
  obtain ⟨l2, hl2, hc2⟩ := hcol (wedgePair r).2
  have hpair_eq :
      ((φ g).1 (wedgePair r).1 = (wedgePair c).1 ∧ (φ g).1 (wedgePair r).2 = (wedgePair c).2) ∨
      ((φ g).1 (wedgePair r).1 = (wedgePair c).2 ∧ (φ g).1 (wedgePair r).2 = (wedgePair c).1) := by
    have hmem1 : (φ g).1 (wedgePair r).1 ∈ ({(wedgePair c).1, (wedgePair c).2} : Finset (Fin 4)) := by
      rw [← hmap, Finset.mem_map]
      exact ⟨(wedgePair r).1, by simp, rfl⟩
    have hmem2 : (φ g).1 (wedgePair r).2 ∈ ({(wedgePair c).1, (wedgePair c).2} : Finset (Fin 4)) := by
      rw [← hmap, Finset.mem_map]
      exact ⟨(wedgePair r).2, by simp, rfl⟩
    have hne : (φ g).1 (wedgePair r).1 ≠ (φ g).1 (wedgePair r).2 := by
      intro h; have h1 := (φ g).1.injective h
      have hne_r : (wedgePair r).1 ≠ (wedgePair r).2 := by fin_cases r <;> decide
      exact hne_r h1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) hne
  have hc_ne : (wedgePair c).1 ≠ (wedgePair c).2 := by fin_cases c <;> decide
  have hpair_uniq : ∀ k : Fin 6, k ≠ c →
      ¬ ((wedgePair k).1 = (wedgePair c).1 ∧ (wedgePair k).2 = (wedgePair c).2) ∧
      ¬ ((wedgePair k).1 = (wedgePair c).2 ∧ (wedgePair k).2 = (wedgePair c).1) := by
    intro k hk; constructor
    · intro h; exact hk ((wedgePair_eq_iff k c).mp (Or.inl h))
    · intro h; exact hk ((wedgePair_eq_iff k c).mp (Or.inr h))
  rcases hpair_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨l1 * l2, mul_ne_zero hl1 hl2, ?_⟩
    ext k
    simp only [Matrix.mulVec_single_one, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      wedge2GL4, MonoidHom.coe_mk, OneHom.coe_mk, wedge2Mat, Matrix.col_apply, Matrix.of_apply]
    rw [hc1, hc2, hc1, hc2, h1, h2]
    by_cases hkc : k = c
    · subst hkc; simp [hc_ne, Ne.symm hc_ne]
    · obtain ⟨hn1, hn2⟩ := hpair_uniq k hkc
      by_cases a1 : (wedgePair k).1 = (wedgePair c).1 <;>
        by_cases a2 : (wedgePair k).2 = (wedgePair c).2 <;>
        by_cases b1 : (wedgePair k).1 = (wedgePair c).2 <;>
        by_cases b2 : (wedgePair k).2 = (wedgePair c).1 <;>
        simp_all
  · refine ⟨-(l1 * l2), neg_ne_zero.mpr (mul_ne_zero hl1 hl2), ?_⟩
    ext k
    simp only [Matrix.mulVec_single_one, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      wedge2GL4, MonoidHom.coe_mk, OneHom.coe_mk, wedge2Mat, Matrix.col_apply, Matrix.of_apply]
    rw [hc1, hc2, hc1, hc2, h1, h2]
    by_cases hkc : k = c
    · subst hkc; simp [hc_ne, Ne.symm hc_ne, mul_comm]
    · obtain ⟨hn1, hn2⟩ := hpair_uniq k hkc
      by_cases a1 : (wedgePair k).1 = (wedgePair c).2 <;>
        by_cases a2 : (wedgePair k).2 = (wedgePair c).1 <;>
        by_cases b1 : (wedgePair k).1 = (wedgePair c).1 <;>
        by_cases b2 : (wedgePair k).2 = (wedgePair c).2 <;>
        simp_all

/-- The paper, Section 5.3 (Case 3 → Case 2 reduction in pure Lean):
If `U' : Γ →* GL_4(K)` acts monomially on the 4 standard basis lines via a surjective homomorphism
`φ : Γ →* G` (`G ≤ S_4` transitive) with finite-index kernel `H = ker φ`, and `G` stabilizes a
`2 + 2` pairing `(P₁, P₂)`, then `U'` admits a nontrivial quadratic self-twist `η : Γ →* Kˣ`
with `H ≤ ker η` (proved via `two_blocks_exchange_self_twist`!). -/
theorem quad_selftwist_of_four_lines_pairing {Γ K : Type*} [Group Γ] [Field K]
    (hchar2 : (2 : K) ≠ 0)
    (U' : Γ →* GL (Fin 4) K) (G : Subgroup (Equiv.Perm (Fin 4)))
    (φ : Γ →* G) (hφ_surj : Function.Surjective φ)
    (hG_trans : ∀ a b : Fin 4, ∃ σ ∈ G, σ a = b)
    (hmono : ∀ (g : Γ) (i : Fin 4), ∃ lam : K, lam ≠ 0 ∧
      Matrix.mulVec (U' g).val (Pi.single i 1) = lam • Pi.single ((φ g).1 i) 1)
    (P₁ P₂ : Finset (Fin 4)) (hP₁ : P₁.card = 2) (hP₂ : P₂.card = 2) (hdisj : Disjoint P₁ P₂)
    (hstab : ∀ σ ∈ G, (P₁.map σ.toEmbedding = P₁ ∧ P₂.map σ.toEmbedding = P₂) ∨
                      (P₁.map σ.toEmbedding = P₂ ∧ P₂.map σ.toEmbedding = P₁)) :
    ∃ (η : Γ →* Kˣ) (P : GL (Fin 4) K),
      (∀ g : Γ, η g = 1 ∨ η g = -1) ∧
      (∃ g : Γ, η g = -1) ∧
      φ.ker ≤ η.ker ∧
      ∀ g : Γ, P.val * (U' g).val = ((η g : K) • (U' g).val) * P.val := by
  classical
  have hP12_ne : P₁ ≠ P₂ := by
    intro hEq
    subst hEq
    have h0 : P₁ = ∅ := Disjoint.eq_bot_of_self hdisj
    rw [h0] at hP₁; simp at hP₁
  have hP12_univ : P₁ ∪ P₂ = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hdisj, hP₁, hP₂]; decide
  -- Define `η : Γ →* Kˣ`: `+1` if `φ g` fixes `P₁`, `-1` if `φ g` swaps `P₁` and `P₂`.
  have hmap_one : P₁.map (1 : Equiv.Perm (Fin 4)).toEmbedding = P₁ := by
    ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.coe_one, id_eq, exists_eq_right]
  let η : Γ →* Kˣ :=
    { toFun := fun g => if P₁.map (φ g).1.toEmbedding = P₁ then 1 else -1
      map_one' := by simp [hmap_one]
      map_mul' := fun g₁ g₂ => by
        have h1 := hstab (φ g₁).1 (φ g₁).2
        have h2 := hstab (φ g₂).1 (φ g₂).2
        have hcomp : P₁.map (φ (g₁ * g₂)).1.toEmbedding =
            (P₁.map (φ g₂).1.toEmbedding).map (φ g₁).1.toEmbedding := by
          ext x
          simp only [Finset.mem_map, Equiv.coe_toEmbedding, map_mul, Subgroup.coe_mul,
            Equiv.Perm.coe_mul, Function.comp_apply]
          constructor
          · rintro ⟨a, ha, rfl⟩; exact ⟨(φ g₂).1 a, ⟨a, ha, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
        rw [hcomp]
        rcases h1 with ⟨h11, h12⟩ | ⟨h11, h12⟩ <;> rcases h2 with ⟨h21, _⟩ | ⟨h21, _⟩ <;>
          simp [h11, h12, h21, hP12_ne.symm] }
  -- Construct complementary subspaces `W₁, W₂` supported on `P₁, P₂`.
  let W₁ : Submodule K (Fin 4 → K) :=
    { carrier := {v | ∀ i : Fin 4, i ∉ P₁ → v i = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {u v} hu hv i hi => by simp [hu i hi, hv i hi]
      smul_mem' := fun c {v} hv i hi => by simp [hv i hi] }
  let W₂ : Submodule K (Fin 4 → K) :=
    { carrier := {v | ∀ i : Fin 4, i ∉ P₂ → v i = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {u v} hu hv i hi => by simp [hu i hi, hv i hi]
      smul_mem' := fun c {v} hv i hi => by simp [hv i hi] }
  have hcompl : IsCompl W₁ W₂ := by
    rw [isCompl_iff]
    constructor
    · rw [Submodule.disjoint_def]
      intro v hv1 hv2
      ext i
      by_cases hi : i ∈ P₁
      · exact hv2 i (Finset.disjoint_left.mp hdisj hi)
      · exact hv1 i hi
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro v
      let v₁ : Fin 4 → K := fun i => if i ∈ P₁ then v i else 0
      let v₂ : Fin 4 → K := fun i => if i ∈ P₂ then v i else 0
      have hv1 : v₁ ∈ W₁ := fun i hi => ite_eq_right_iff.mpr fun h => absurd h hi
      have hv2 : v₂ ∈ W₂ := fun i hi => ite_eq_right_iff.mpr fun h => absurd h hi
      have hsum : v₁ + v₂ = v := by
        ext i
        have hmem : i ∈ P₁ ∪ P₂ := hP12_univ ▸ Finset.mem_univ i
        rw [Finset.mem_union] at hmem
        rcases hmem with h1 | h2
        · have hnot2 : i ∉ P₂ := Finset.disjoint_left.mp hdisj h1
          simp [v₁, v₂, h1, hnot2]
        · have hnot1 : i ∉ P₁ := Finset.disjoint_right.mp hdisj h2
          simp [v₁, v₂, hnot1, h2]
      rw [← hsum]
      exact Submodule.add_mem_sup hv1 hv2
  -- Helper: if `A.map (φ g) = B` then `U' g` maps `{supp ⊆ A}` into `{supp ⊆ B}`!
  have hmap_sub : ∀ (g : Γ) (A B : Finset (Fin 4)), A.map (φ g).1.toEmbedding = B →
      ∀ v : Fin 4 → K, (∀ i, i ∉ A → v i = 0) →
        ∀ i, i ∉ B → Matrix.mulVec (U' g).val v i = 0 := by
    intro g A B hAB v hv i hi
    have hv_decomp : v = ∑ j ∈ A, v j • Pi.single j (1 : K) := by
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hk : k ∈ A
      · rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [Ne.symm hjk]
        · intro h; exact absurd hk h
      · rw [hv k hk]
        refine (Finset.sum_eq_zero fun j hj => ?_).symm
        have hjk : k ≠ j := fun h => hk (h ▸ hj)
        simp [hjk]
    rw [hv_decomp, Matrix.mulVec_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j hj => ?_
    obtain ⟨lam, _, hlam⟩ := hmono g j
    rw [Matrix.mulVec_smul, hlam, smul_smul, Pi.smul_apply, Pi.single_apply]
    have hne : i ≠ (φ g).1 j := by
      intro hEq
      apply hi
      rw [← hAB, Finset.mem_map]
      exact ⟨j, hj, hEq.symm⟩
    simp [hne]
  have hneg_ne_one : (-1 : Kˣ) ≠ 1 := by
    intro h1
    have h2 : (-1 : K) = 1 := congrArg Units.val h1
    apply hchar2
    have h3 : (1 : K) + 1 = 0 := by
      calc (1 : K) + 1 = 1 + (-1) := by rw [h2]
        _ = 0 := add_neg_cancel 1
    have h2eq : (2 : K) = (1 : K) + 1 := one_add_one_eq_two.symm
    rw [h2eq]
    exact h3
  have hplus : ∀ g : Γ, η g = 1 →
      (∀ v ∈ W₁, Matrix.mulVec (U' g).val v ∈ W₁) ∧
      (∀ v ∈ W₂, Matrix.mulVec (U' g).val v ∈ W₂) := by
    intro g hg
    have hfix : P₁.map (φ g).1.toEmbedding = P₁ := by
      by_contra hne
      have : η g = -1 := ite_eq_right_iff.mpr fun h => absurd h hne
      exact hneg_ne_one (this.symm.trans hg)
    have hfix2 : P₂.map (φ g).1.toEmbedding = P₂ := by
      rcases hstab (φ g).1 (φ g).2 with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact absurd (hfix.symm.trans h1) hP12_ne
    exact ⟨hmap_sub g P₁ P₁ hfix, hmap_sub g P₂ P₂ hfix2⟩
  have hminus : ∀ g : Γ, η g = -1 →
      (∀ v ∈ W₁, Matrix.mulVec (U' g).val v ∈ W₂) ∧
      (∀ v ∈ W₂, Matrix.mulVec (U' g).val v ∈ W₁) := by
    intro g hg
    have hneq : P₁.map (φ g).1.toEmbedding ≠ P₁ := by
      intro heq
      have : η g = 1 := ite_eq_left_iff.mpr fun h => absurd heq h
      exact hneg_ne_one (hg.symm.trans this)
    rcases hstab (φ g).1 (φ g).2 with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact absurd h1 hneq
    · exact ⟨hmap_sub g P₁ P₂ h1, hmap_sub g P₂ P₁ h2⟩
  have hquad : ∀ g : Γ, η g = 1 ∨ η g = -1 := fun g => by
    by_cases h : P₁.map (φ g).1.toEmbedding = P₁
    · left; exact ite_eq_left_iff.mpr fun hn => absurd h hn
    · right; exact ite_eq_right_iff.mpr fun hp => absurd hp h
  obtain ⟨P, hP⟩ := two_blocks_exchange_self_twist U' η W₁ W₂ hcompl hplus hminus hquad
  refine ⟨η, P, hquad, ?_, ?_, hP⟩
  · -- `η` is nontrivial because `G` is transitive on `Fin 4` and `P₁, P₂` are nonempty disjoint!
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < P₁.card)
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < P₂.card)
    obtain ⟨σ, hσG, hσab⟩ := hG_trans a b
    obtain ⟨g, hg⟩ := hφ_surj ⟨σ, hσG⟩
    refine ⟨g, ?_⟩
    have hneq : P₁.map (φ g).1.toEmbedding ≠ P₁ := by
      intro hfix
      have hb_in : b ∈ P₁ := by
        rw [← hfix, Finset.mem_map]
        exact ⟨a, ha, by rw [hg]; exact hσab⟩
      exact Finset.disjoint_left.mp hdisj hb_in hb
    exact ite_eq_right_iff.mpr fun h => absurd h hneq
  · intro g hg
    change η g = 1
    have h1 : (φ g).1 = 1 := congrArg Subtype.val hg
    change (if P₁.map (φ g).1.toEmbedding = P₁ then (1 : Kˣ) else -1) = 1
    simp [h1, hmap_one]

end P102_1D.RepAlgebra
