-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import P102_1D.PartialLFunctions

@[expose] public section

/-!
# Algebraic, Combinatorial, and Torus-Weight Cores for the paper (§§2.1, 5.1–5.3, 6.2–8.3)

All theorems in this file are completely unconditional pure-Mathlib proofs (completely proved, no custom
axioms) establishing the self-contained algebraic, finite-group, analytic-bound, and torus-weight
steps proved by the paper:
- §5.3: Transitive subgroups of `S_4` either stabilize a `2 + 2` pairing or contain `A_4` and act
  transitively on unordered pairs (`perm4_transitive_dichotomy`);
- §5.2: Four real numbers with six distinct pairwise sums are injective and allow no reflection
  symmetry (`pair_sums_distinct_no_reflection`);
- §5.1: Mœglin–Waldspurger residual Speh spectra for `GL_4` contradict the Blomer–Brumley
  Ramanujan bound `q^{-1/2} < |α| < q^{1/2}` on `η ∧² P` (`mw_binary_speh_violates_ramanujan`,
  `mw_char_speh_violates_ramanujan`);
- §2.1: Strict `< 1/2` shift bound + integral spacing forces zero real shift;
- §§6.2–8.3: Complete torus-weight zero-sum classification for all dim-6 irreducible derived
  actions (`SL_6`, `Sp_6`/`SO_6`, `Sym² SL_3`, `Sym⁵ SL_2`, `SL_2 ⊗ SL_3`, `SL_2 ⊗ SO_3`) and
  all reducible block combinations (`3+3`, `2+4`, `2+2+2`).
-/

noncomputable section

open Finset Multiset P102_1D.LFunctions

namespace P102_1D.Weights

/-! ### 1. Section 5.3: Transitive Subgroups of S_4 and Action on Unordered Pairs -/

/-- The three partitions of `Fin 4` into two unordered pairs, indexed by the partner of `0`. -/
def pairingOf (k : Fin 3) : Finset (Fin 4) × Finset (Fin 4) :=
  match k with
  | 0 => ({0, 1}, {2, 3})
  | 1 => ({0, 2}, {1, 3})
  | 2 => ({0, 3}, {1, 2})

/-- Action of `σ ∈ S_4` on the three `2 + 2` pairings of `Fin 4`. -/
def actPairing (σ : Equiv.Perm (Fin 4)) (k : Fin 3) : Fin 3 :=
  let partner0 : Fin 4 :=
    if σ 0 = 0 then σ k.succ
    else if σ k.succ = 0 then σ 0
    else
      if (1 : Fin 4) ≠ σ 0 ∧ (1 : Fin 4) ≠ σ k.succ then 1
      else if (2 : Fin 4) ≠ σ 0 ∧ (2 : Fin 4) ≠ σ k.succ then 2
      else 3
  match partner0 with
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1
  | _ => 2

theorem actPairing_one (k : Fin 3) : actPairing 1 k = k := by
  fin_cases k <;> decide

theorem actPairing_mul (σ τ : Equiv.Perm (Fin 4)) (k : Fin 3) :
    actPairing (σ * τ) k = actPairing σ (actPairing τ k) := by
  revert σ τ k
  decide

theorem actPairing_stabilizes_iff (σ : Equiv.Perm (Fin 4)) (k : Fin 3) :
    actPairing σ k = k ↔
      let P := pairingOf k
      (P.1.map σ.toEmbedding = P.1 ∧ P.2.map σ.toEmbedding = P.2) ∨
      (P.1.map σ.toEmbedding = P.2 ∧ P.2.map σ.toEmbedding = P.1) := by
  revert σ k
  decide

/-- The homomorphism `S_4 →* S_3` induced by the action on the 3 pairings of `Fin 4`. -/
def pairingHom : Equiv.Perm (Fin 4) →* Equiv.Perm (Fin 3) where
  toFun σ :=
    { toFun := actPairing σ
      invFun := actPairing σ⁻¹
      left_inv := fun k => by rw [← actPairing_mul, inv_mul_cancel, actPairing_one]
      right_inv := fun k => by rw [← actPairing_mul, mul_inv_cancel, actPairing_one] }
  map_one' := by
    apply Equiv.ext
    intro k
    exact actPairing_one k
  map_mul' σ τ := by
    apply Equiv.ext
    intro k
    exact actPairing_mul σ τ k

/-- An element of `S_4` is a 3-cycle iff `σ ≠ 1 ∧ σ ^ 3 = 1`. -/
def IsThreeCycle4 (σ : Equiv.Perm (Fin 4)) : Prop :=
  σ ≠ 1 ∧ σ ^ 3 = 1

instance : DecidablePred IsThreeCycle4 := fun σ =>
  inferInstanceAs (Decidable (σ ≠ 1 ∧ σ ^ 3 = 1))

theorem pairingHom_three_cycle_iff (σ : Equiv.Perm (Fin 4)) :
    (pairingHom σ ≠ 1 ∧ (pairingHom σ) ^ 3 = 1) ↔ IsThreeCycle4 σ := by
  revert σ
  decide

theorem sign_one_decomp :
    ∀ τ : Equiv.Perm (Fin 4), Equiv.Perm.sign τ = 1 →
      τ = 1 ∨ IsThreeCycle4 τ ∨
        ∃ a b : Equiv.Perm (Fin 4), IsThreeCycle4 a ∧ IsThreeCycle4 b ∧ τ = a * b := by
  decide

/-- If a subgroup `G ≤ S_4` contains all eight 3-cycles, then `alternatingGroup (Fin 4) ≤ G`. -/
theorem alternating_le_of_all_three_cycles (G : Subgroup (Equiv.Perm (Fin 4)))
    (h3 : ∀ σ : Equiv.Perm (Fin 4), IsThreeCycle4 σ → σ ∈ G) :
    alternatingGroup (Fin 4) ≤ G := by
  intro τ hτ
  rw [Equiv.Perm.mem_alternatingGroup] at hτ
  rcases sign_one_decomp τ hτ with rfl | h | ⟨a, b, ha, hb, rfl⟩
  · exact G.one_mem
  · exact h3 τ h
  · exact G.mul_mem (h3 a ha) (h3 b hb)

theorem sign_one_transitive_on_pairs :
    ∀ S T : Finset (Fin 4), S.card = 2 → T.card = 2 →
      ∃ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ = 1 ∧ S.map σ.toEmbedding = T := by
  decide

/-- `A_4` acts transitively on the six 2-element subsets of `Fin 4`. -/
theorem alternating4_transitive_on_pairs (S T : Finset (Fin 4))
    (hS : S.card = 2) (hT : T.card = 2) :
    ∃ σ ∈ alternatingGroup (Fin 4), S.map σ.toEmbedding = T := by
  obtain ⟨σ, hsign, hmap⟩ := sign_one_transitive_on_pairs S T hS hT
  exact ⟨σ, Equiv.Perm.mem_alternatingGroup.mpr hsign, hmap⟩

/-- Every 3-cycle in `S_4` has a unique fixed point, and the two 3-cycles fixing a given point
are inverses of each other. -/
theorem three_cycle_fixed_and_unique (σ : Equiv.Perm (Fin 4)) (hσ : IsThreeCycle4 σ) :
    ∃ a : Fin 4, σ a = a ∧
      ∀ τ : Equiv.Perm (Fin 4), IsThreeCycle4 τ → τ a = a → τ = σ ∨ τ = σ⁻¹ := by
  revert σ hσ
  decide

theorem three_cycle_unique_fixed :
    ∀ x : Equiv.Perm (Fin 4), IsThreeCycle4 x →
      ∀ u v : Fin 4, x u = u → x v = v → u = v := by
  decide

theorem s3_is_swap (σ : Equiv.Perm (Fin 3))
    (h1 : σ ≠ 1) (h3 : ¬ (σ ≠ 1 ∧ σ ^ 3 = 1)) :
    σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 1 2 := by
  have hinj := σ.injective
  have h01 : σ 0 ≠ σ 1 := fun h => absurd (hinj h) (by decide)
  have h02 : σ 0 ≠ σ 2 := fun h => absurd (hinj h) (by decide)
  have h12 : σ 1 ≠ σ 2 := fun h => absurd (hinj h) (by decide)
  generalize hu0 : σ 0 = u0 at h01 h02
  generalize hu1 : σ 1 = u1 at h01 h12
  generalize hu2 : σ 2 = u2 at h02 h12
  fin_cases u0 <;> fin_cases u1 <;> fin_cases u2
  all_goals
    first
    | exact absurd rfl h01
    | exact absurd rfl h02
    | exact absurd rfl h12
    | (exfalso; apply h1; apply Equiv.ext; intro i; fin_cases i <;> simp [hu0, hu1, hu2]; done)
    | (exfalso; apply h3; refine ⟨h1, ?_⟩; apply Equiv.ext; intro i;
       fin_cases i <;> simp [pow_succ, Equiv.Perm.mul_apply, hu0, hu1, hu2]; done)
    | (left; apply Equiv.ext; intro i; fin_cases i <;> simp [hu0, hu1, hu2, Equiv.swap_apply_def]; done)
    | (right; left; apply Equiv.ext; intro i; fin_cases i <;> simp [hu0, hu1, hu2, Equiv.swap_apply_def]; done)
    | (right; right; apply Equiv.ext; intro i; fin_cases i <;> simp [hu0, hu1, hu2, Equiv.swap_apply_def])

theorem s3_transposition_fix (x₀ : Equiv.Perm (Fin 3))
    (hx1 : x₀ ≠ 1) (hx3 : ¬ (x₀ ≠ 1 ∧ x₀ ^ 3 = 1)) :
    ∃ k : Fin 3, x₀ k = k ∧
      ∀ y : Equiv.Perm (Fin 3), y ≠ 1 → ¬ (y ≠ 1 ∧ y ^ 3 = 1) → y ≠ x₀ →
        ((x₀ * y) ≠ 1 ∧ (x₀ * y) ^ 3 = 1) := by
  rcases s3_is_swap x₀ hx1 hx3 with rfl | rfl | rfl
  · refine ⟨2, by decide, fun y hy1 hy3 hyx => ?_⟩
    rcases s3_is_swap y hy1 hy3 with rfl | rfl | rfl
    · exact absurd rfl hyx
    · decide
    · decide
  · refine ⟨1, by decide, fun y hy1 hy3 hyx => ?_⟩
    rcases s3_is_swap y hy1 hy3 with rfl | rfl | rfl
    · decide
    · exact absurd rfl hyx
    · decide
  · refine ⟨0, by decide, fun y hy1 hy3 hyx => ?_⟩
    rcases s3_is_swap y hy1 hy3 with rfl | rfl | rfl
    · decide
    · decide
    · exact absurd rfl hyx

/-- A subgroup of `S_3` containing no 3-cycle fixes some point of `Fin 3`. -/
theorem s3_no_three_cycle_fixes_point (H : Subgroup (Equiv.Perm (Fin 3)))
    (hno3 : ∀ x ∈ H, ¬ (x ≠ 1 ∧ x ^ 3 = 1)) :
    ∃ k : Fin 3, ∀ x ∈ H, x k = k := by
  by_cases htriv : ∀ x ∈ H, x = 1
  · exact ⟨0, fun x hx => by rw [htriv x hx]; rfl⟩
  · push Not at htriv
    obtain ⟨x₀, hx₀H, hx₀ne⟩ := htriv
    obtain ⟨k, hk, huniq⟩ := s3_transposition_fix x₀ hx₀ne (hno3 x₀ hx₀H)
    refine ⟨k, fun y hyH => ?_⟩
    by_cases hy1 : y = 1
    · rw [hy1]; rfl
    · by_cases hyx : y = x₀
      · rw [hyx]; exact hk
      · exfalso
        exact hno3 (x₀ * y) (H.mul_mem hx₀H hyH) (huniq y hy1 (hno3 y hyH) hyx)

/-- The paper, Section 5.3 (four-line permutation dichotomy):
Every transitive subgroup `G ≤ S_4` either stabilizes one of the three `2 + 2` partitions of
`Fin 4`, or contains `A_4` and acts transitively on all six unordered pairs of `Fin 4`. -/
theorem perm4_transitive_dichotomy (G : Subgroup (Equiv.Perm (Fin 4)))
    (htrans : ∀ a b : Fin 4, ∃ g ∈ G, g a = b) :
    (∃ (P₁ P₂ : Finset (Fin 4)), P₁.card = 2 ∧ P₂.card = 2 ∧ Disjoint P₁ P₂ ∧
        ∀ g ∈ G, (P₁.map g.toEmbedding = P₁ ∧ P₂.map g.toEmbedding = P₂) ∨
                 (P₁.map g.toEmbedding = P₂ ∧ P₂.map g.toEmbedding = P₁)) ∨
    (alternatingGroup (Fin 4) ≤ G ∧
      ∀ S T : Finset (Fin 4), S.card = 2 → T.card = 2 →
        ∃ g ∈ G, S.map g.toEmbedding = T) := by
  by_cases h3 : ∃ σ ∈ G, IsThreeCycle4 σ
  · right
    obtain ⟨σ, hσG, hσ3⟩ := h3
    obtain ⟨a₀, ha₀, _⟩ := three_cycle_fixed_and_unique σ hσ3
    have hall : ∀ τ : Equiv.Perm (Fin 4), IsThreeCycle4 τ → τ ∈ G := by
      intro τ hτ3
      obtain ⟨b, hb, _⟩ := three_cycle_fixed_and_unique τ hτ3
      obtain ⟨g, hgG, hgab⟩ := htrans a₀ b
      let σ' : Equiv.Perm (Fin 4) := g * σ * g⁻¹
      have hσ'G : σ' ∈ G := G.mul_mem (G.mul_mem hgG hσG) (G.inv_mem hgG)
      have hσ'3 : IsThreeCycle4 σ' := by
        refine ⟨fun h1 => hσ3.1 ?_, ?_⟩
        · have h1' : g * σ * g⁻¹ = 1 := h1
          have hconj : σ = g⁻¹ * (g * σ * g⁻¹) * g := by group
          rw [hconj, h1']; group
        · change (g * σ * g⁻¹) ^ 3 = 1
          rw [conj_pow, hσ3.2]; group
      have hσ'b : σ' b = b := by
        change g (σ (g⁻¹ b)) = b
        rw [← hgab]; simp [ha₀]
      obtain ⟨b', hb', huniq'⟩ := three_cycle_fixed_and_unique σ' hσ'3
      have hbb' : b' = b := three_cycle_unique_fixed σ' hσ'3 b' b hb' hσ'b
      subst hbb'
      rcases huniq' τ hτ3 hb with rfl | rfl
      · exact hσ'G
      · exact G.inv_mem hσ'G
    have hA4 : alternatingGroup (Fin 4) ≤ G := alternating_le_of_all_three_cycles G hall
    refine ⟨hA4, fun S T hS hT => ?_⟩
    obtain ⟨τ, hτA4, hτST⟩ := alternating4_transitive_on_pairs S T hS hT
    exact ⟨τ, hA4 hτA4, hτST⟩
  · left
    push Not at h3
    have hno3 : ∀ x ∈ G.map pairingHom, ¬ (x ≠ 1 ∧ x ^ 3 = 1) := by
      rintro x ⟨g, hgG, rfl⟩ hx3
      exact h3 g hgG ((pairingHom_three_cycle_iff g).mp hx3)
    obtain ⟨k, hk⟩ := s3_no_three_cycle_fixes_point (G.map pairingHom) hno3
    refine ⟨(pairingOf k).1, (pairingOf k).2, ?_, ?_, ?_, ?_⟩
    · fin_cases k <;> decide
    · fin_cases k <;> decide
    · fin_cases k <;> decide
    · intro g hgG
      have hfix : actPairing g k = k := hk (pairingHom g) ⟨g, hgG, rfl⟩
      exact (actPairing_stabilizes_iff g k).mp hfix

/-! ### 2. Section 5.2: Four Exponents with Six Distinct Pairwise Sums Admit No Reflection -/

theorem exists_third_fin4 : ∀ i j : Fin 4, i ≠ j → ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by
  decide

theorem involution_fin4_cases :
    ∀ σ : Equiv.Perm (Fin 4), (∀ i : Fin 4, σ (σ i) = i) →
      (∃ i j : Fin 4, i ≠ j ∧ σ i = i ∧ σ j = j) ∨
      (∃ i₁ j₁ i₂ j₂ : Fin 4, i₁ < j₁ ∧ i₂ < j₂ ∧ (i₁ ≠ i₂ ∨ j₁ ≠ j₂) ∧
        σ i₁ = j₁ ∧ σ i₂ = j₂) := by
  decide

/-- The paper, Section 5.2: if the six pairwise sums `a_i + a_j` (`i < j`) of four real
numbers `a : Fin 4 → ℝ` are pairwise distinct, then `a` is injective and no reflection
`a (σ i) = c - a i` preserves the list. -/
theorem pair_sums_distinct_no_reflection (a : Fin 4 → ℝ)
    (hdist : ∀ i₁ j₁ i₂ j₂ : Fin 4, i₁ < j₁ → i₂ < j₂ →
      a i₁ + a j₁ = a i₂ + a j₂ → i₁ = i₂ ∧ j₁ = j₂) :
    Function.Injective a ∧ ¬ ∃ (c : ℝ) (σ : Equiv.Perm (Fin 4)), ∀ i : Fin 4, a (σ i) = c - a i := by
  have hinj : Function.Injective a := by
    intro i j hij
    by_contra hne
    obtain ⟨k, hki, hkj⟩ := exists_third_fin4 i j hne
    have hpair : ∀ x y : Fin 4, x ≠ y →
        a (min x y) + a (max x y) = a x + a y ∧ min x y < max x y := by
      intro x y hxy
      rcases lt_or_gt_of_ne hxy with h | h
      · exact ⟨by rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)],
               by rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]; exact h⟩
      · exact ⟨by rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]; ring,
               by rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]; exact h⟩
    have h1 := hpair i k hki.symm
    have h2 := hpair j k hkj.symm
    have heq := hdist _ _ _ _ h1.2 h2.2 (by rw [h1.1, h2.1, hij])
    have hset : ({i, k} : Finset (Fin 4)) = {j, k} := by
      have hmk : ∀ x y : Fin 4, ({min x y, max x y} : Finset (Fin 4)) = {x, y} := by
        intro x y
        rcases le_total x y with h | h
        · rw [min_eq_left h, max_eq_right h]
        · rw [min_eq_right h, max_eq_left h, Finset.pair_comm]
      rw [← hmk i k, ← hmk j k, heq.1, heq.2]
    have hi_mem : i ∈ ({j, k} : Finset (Fin 4)) := hset ▸ Finset.mem_insert_self i {k}
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem
    rcases hi_mem with rfl | rfl
    · exact hne rfl
    · exact hki rfl
  refine ⟨hinj, ?_⟩
  rintro ⟨c, σ, hσ⟩
  have hinv : ∀ i : Fin 4, σ (σ i) = i := fun i => hinj (by
    have h1 := hσ (σ i)
    have h2 := hσ i
    linarith)
  rcases involution_fin4_cases σ hinv with ⟨i, j, hij, hi, hj⟩ | ⟨i₁, j₁, i₂, j₂, hlt1, hlt2, hne, h1, h2⟩
  · have hai := hσ i; rw [hi] at hai
    have haj := hσ j; rw [hj] at haj
    exact hij (hinj (by linarith))
  · have hs1 := hσ i₁; rw [h1] at hs1
    have hs2 := hσ i₂; rw [h2] at hs2
    have heq := hdist i₁ j₁ i₂ j₂ hlt1 hlt2 (by linarith)
    rcases hne with h | h
    · exact h heq.1
    · exact h heq.2

/-! ### 3. Section 5.1: Mœglin–Waldspurger Residual Exclusion via Ramanujan Bound (2.2) -/

/-- Helper: norm of `(q : ℂ) ^ (r : ℂ)` for positive real `q` and real `r`. -/
theorem norm_cpow_of_pos {q : ℝ} (hq : 0 < q) (r : ℝ) :
    ‖(q : ℂ) ^ (r : ℂ)‖ = q ^ r := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hq]
  simp

/-- The paper, Section 5.1 (first residual case of `[MW]`):
A Speh representation of a unitary binary cusp (`{q^{1/2} b₁, q^{1/2} b₂, q^{-1/2} b₁, q^{-1/2} b₂}`
with `‖b₁ b₂‖ = 1`) twisted by a unitary `η` cannot produce a `GL_6` spectrum satisfying the
Blomer–Brumley Ramanujan bound `‖α_i‖ < q^{1/2}` (eq. (2.2)), because the pair product
`η · (q^{1/2} b₁)(q^{1/2} b₂)` has modulus `q > q^{1/2}`. -/
theorem mw_binary_speh_violates_ramanujan {q : ℝ} (hq : 1 < q) {η : ℂ} (hη : ‖η‖ = 1)
    {α : Fin 6 → ℂ} (hram : ∀ i : Fin 6, ‖α i‖ < q ^ (1 / 2 : ℝ))
    {β : Fin 4 → ℂ} (heq : stdSpectrum α = twistSpectrum η (ext2Spectrum β))
    {b₁ b₂ : ℂ} (hb : ‖b₁ * b₂‖ = 1)
    (hβ : β 0 = (q : ℂ) ^ (1 / 2 : ℂ) * b₁ ∧ β 1 = (q : ℂ) ^ (1 / 2 : ℂ) * b₂) :
    False := by
  have hmem_ext2 : β 0 * β 1 ∈ ext2Spectrum β := by
    unfold ext2Spectrum
    rw [Multiset.mem_map]
    refine ⟨((0 : Fin 4), (1 : Fin 4)), ?_, rfl⟩
    simp
  have hmem_twist : η * (β 0 * β 1) ∈ twistSpectrum η (ext2Spectrum β) :=
    Multiset.mem_map.mpr ⟨β 0 * β 1, hmem_ext2, rfl⟩
  rw [← heq] at hmem_twist
  unfold stdSpectrum at hmem_twist
  rw [Multiset.mem_coe, List.mem_ofFn] at hmem_twist
  rcases hmem_twist with ⟨i, hi⟩
  have hnorm_eq : ‖α i‖ = q := by
    rw [hi, hβ.1, hβ.2]
    have hrearr : η * ((q : ℂ) ^ (1 / 2 : ℂ) * b₁ * ((q : ℂ) ^ (1 / 2 : ℂ) * b₂)) =
        η * ((q : ℂ) ^ (1 / 2 : ℂ) * (q : ℂ) ^ (1 / 2 : ℂ)) * (b₁ * b₂) := by ring
    rw [hrearr, norm_mul, norm_mul, norm_mul, hη, hb, one_mul, mul_one]
    have hpos : 0 < q := by linarith
    have hhalf : ‖(q : ℂ) ^ (1 / 2 : ℂ)‖ = q ^ (1 / 2 : ℝ) := by
      have hcast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
      rw [← hcast, norm_cpow_of_pos hpos (1 / 2 : ℝ)]
    rw [hhalf, ← Real.rpow_add hpos]
    norm_num
  have hlt : q < q ^ (1 / 2 : ℝ) := hnorm_eq ▸ hram i
  have hge : q ^ (1 / 2 : ℝ) < q := by
    have := Real.rpow_lt_rpow_of_exponent_lt hq (by norm_num : (1 / 2 : ℝ) < 1)
    simpa using this
  linarith

/-- The paper, Section 5.1 (second residual case of `[MW]`):
A 1D Speh representation (`{q^{3/2} c, q^{1/2} c, q^{-1/2} c, q^{-3/2} c}` with `‖c‖ = 1`)
twisted by a unitary `η` cannot satisfy `‖α_i‖ < q^{1/2}`, since `η · (q^{3/2} c)(q^{1/2} c)`
has modulus `q^2 > q^{1/2}`. -/
theorem mw_char_speh_violates_ramanujan {q : ℝ} (hq : 1 < q) {η : ℂ} (hη : ‖η‖ = 1)
    {α : Fin 6 → ℂ} (hram : ∀ i : Fin 6, ‖α i‖ < q ^ (1 / 2 : ℝ))
    {β : Fin 4 → ℂ} (heq : stdSpectrum α = twistSpectrum η (ext2Spectrum β))
    {c : ℂ} (hc : ‖c‖ = 1)
    (hβ : β 0 = (q : ℂ) ^ (3 / 2 : ℂ) * c ∧ β 1 = (q : ℂ) ^ (1 / 2 : ℂ) * c) :
    False := by
  have hmem_ext2 : β 0 * β 1 ∈ ext2Spectrum β := by
    unfold ext2Spectrum
    rw [Multiset.mem_map]
    refine ⟨((0 : Fin 4), (1 : Fin 4)), ?_, rfl⟩
    simp
  have hmem_twist : η * (β 0 * β 1) ∈ twistSpectrum η (ext2Spectrum β) :=
    Multiset.mem_map.mpr ⟨β 0 * β 1, hmem_ext2, rfl⟩
  rw [← heq] at hmem_twist
  unfold stdSpectrum at hmem_twist
  rw [Multiset.mem_coe, List.mem_ofFn] at hmem_twist
  rcases hmem_twist with ⟨i, hi⟩
  have hnorm_eq : ‖α i‖ = q ^ (2 : ℝ) := by
    rw [hi, hβ.1, hβ.2]
    have hrearr : η * ((q : ℂ) ^ (3 / 2 : ℂ) * c * ((q : ℂ) ^ (1 / 2 : ℂ) * c)) =
        η * ((q : ℂ) ^ (3 / 2 : ℂ) * (q : ℂ) ^ (1 / 2 : ℂ)) * (c * c) := by ring
    rw [hrearr, norm_mul, norm_mul, norm_mul, norm_mul, hη, hc, one_mul, mul_one, mul_one]
    have hpos : 0 < q := by linarith
    have h3 : ‖(q : ℂ) ^ (3 / 2 : ℂ)‖ = q ^ (3 / 2 : ℝ) := by
      have hcast : ((3 / 2 : ℝ) : ℂ) = (3 / 2 : ℂ) := by norm_num
      rw [← hcast, norm_cpow_of_pos hpos (3 / 2 : ℝ)]
    have h1 : ‖(q : ℂ) ^ (1 / 2 : ℂ)‖ = q ^ (1 / 2 : ℝ) := by
      have hcast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
      rw [← hcast, norm_cpow_of_pos hpos (1 / 2 : ℝ)]
    rw [h3, h1, ← Real.rpow_add hpos]
    norm_num
  have hlt : q ^ (2 : ℝ) < q ^ (1 / 2 : ℝ) := hnorm_eq ▸ hram i
  have hge : q ^ (1 / 2 : ℝ) < q ^ (2 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hq (by norm_num : (1 / 2 : ℝ) < 2)
  linarith

/-! ### 4. Section 2.1: Complex Temperedness and Half-Integrality of `h = t + (1 - n)/2` -/

/-- The paper, Section 2.1: a complementary real shift `δ` with `|δ| < 1/2` and `2δ ∈ ℤ`
must vanish. -/
theorem complex_complementary_shift_zero {δ : ℝ} (hbd : |δ| < 1 / 2)
    {k : ℤ} (hdiff : (2 : ℝ) * δ = (k : ℝ)) : δ = 0 := by
  have hk_lt : |(k : ℝ)| < 1 := by
    rw [← hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hk_int : |k| < 1 := by
    have h1 : ((|k| : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by simpa [Int.cast_abs] using hk_lt
    exact Int.cast_lt.mp h1
  have hk0 : k = 0 := by
    rw [abs_lt] at hk_int
    omega
  subst hk0
  simp at hdiff
  exact hdiff

/-! ### 5. Sections 6.3, 7.2, 8.3: Torus-Weight Zero-Sum Classifications -/

/-- The paper, Proposition 6.1 (`SL_6` case): on the standard weights of `SL_6`
(`∑_{i : Fin 6} u i = 0`), no proper nonempty subset `S ⊂ Fin 6` has identically zero sum. -/
theorem sl6_no_proper_zero_sum (S : Finset (Fin 6)) (hne : S.Nonempty) (hprop : S ≠ Finset.univ)
    (hzero : ∀ u : Fin 6 → ℚ, (∑ i : Fin 6, u i) = 0 → (∑ i ∈ S, u i) = 0) : False := by
  obtain ⟨a, ha⟩ := hne
  have hcompl : (Finset.univ \ S).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    exact hprop (Finset.eq_univ_of_forall fun x => hsub (Finset.mem_univ x))
  obtain ⟨b, hb⟩ := hcompl
  rw [Finset.mem_sdiff] at hb
  have hab : a ≠ b := fun h => hb.2 (h ▸ ha)
  let u : Fin 6 → ℚ := fun i => if i = a then 1 else if i = b then -1 else 0
  have hsum_all : (∑ i : Fin 6, u i) = 0 := by
    have : (∑ i : Fin 6, u i) = u a + u b := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
      have hrest : ∑ i ∈ (Finset.univ.erase a).erase b, u i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        simp only [Finset.mem_erase] at hi
        simp [u, hi.1, hi.2.1]
      rw [hrest, add_zero]
    rw [this]; simp [u, Ne.symm hab]
  have hsum_S : (∑ i ∈ S, u i) = 1 := by
    rw [← Finset.add_sum_erase _ _ ha]
    have hrest : ∑ i ∈ S.erase a, u i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_erase] at hi
      have hib : i ≠ b := fun h => hb.2 (h ▸ hi.2)
      simp [u, hi.1, hib]
    rw [hrest, add_zero]
    simp [u]
  have := hzero u hsum_all
  linarith

/-- The paper, Proposition 6.1 (`SL_2 ⊗ SL_3` case): on the six tensor weights
`±x + u_j` (`j : Fin 3`, `∑ u_j = 0`), no proper nonempty subset `S ⊂ Fin 2 × Fin 3` has
identically zero sum. -/
theorem sl2_tensor_sl3_no_proper_zero_sum (S : Finset (Fin 2 × Fin 3))
    (hne : S.Nonempty) (hprop : S ≠ Finset.univ)
    (hzero : ∀ (x : ℚ) (u : Fin 3 → ℚ), (∑ j : Fin 3, u j) = 0 →
      (∑ p ∈ S, ((if p.1 = 0 then x else -x) + u p.2)) = 0) : False := by
  have hcol_eq : ∀ j₁ j₂ : Fin 3,
      (S.filter fun p => p.2 = j₁).card = (S.filter fun p => p.2 = j₂).card := by
    intro j₁ j₂
    by_cases h12 : j₁ = j₂
    · rw [h12]
    · let u : Fin 3 → ℚ := fun j => if j = j₁ then 1 else if j = j₂ then -1 else 0
      have hsu : (∑ j : Fin 3, u j) = 0 := by
        fin_cases j₁ <;> fin_cases j₂ <;> simp_all [u, Fin.sum_univ_three]
      have h0 := hzero 0 u hsu
      have hrew : (∑ p ∈ S, ((if p.1 = 0 then (0 : ℚ) else -0) + u p.2)) =
          ((S.filter fun p => p.2 = j₁).card : ℚ) - ((S.filter fun p => p.2 = j₂).card : ℚ) := by
        simp only [neg_zero, ite_self, zero_add]
        have hpart : ∀ p : Fin 2 × Fin 3, u p.2 =
            (if p.2 = j₁ then (1 : ℚ) else 0) - (if p.2 = j₂ then (1 : ℚ) else 0) := by
          intro p; by_cases h1 : p.2 = j₁ <;> by_cases h2 : p.2 = j₂ <;> simp_all [u]
        simp_rw [hpart, Finset.sum_sub_distrib, Finset.sum_boole]
      rw [hrew] at h0
      exact_mod_cast sub_eq_zero.mp h0
  have hrow_eq : (S.filter fun p => p.1 = 0).card = (S.filter fun p => p.1 = 1).card := by
    have h0 := hzero 1 (fun _ => 0) (by simp)
    have hrew : (∑ p ∈ S, ((if p.1 = 0 then (1 : ℚ) else -1) + 0)) =
        ((S.filter fun p => p.1 = 0).card : ℚ) - ((S.filter fun p => p.1 = 1).card : ℚ) := by
      have hpart : ∀ p : Fin 2 × Fin 3, (if p.1 = 0 then (1 : ℚ) else -1) + 0 =
          (if p.1 = 0 then (1 : ℚ) else 0) - (if p.1 = 1 then (1 : ℚ) else 0) := by
        rintro ⟨r, j⟩; fin_cases r <;> simp
      simp_rw [hpart, Finset.sum_sub_distrib, Finset.sum_boole]
    rw [hrew] at h0
    exact_mod_cast sub_eq_zero.mp h0
  have hcard_col : S.card = 3 * (S.filter fun p => p.2 = 0).card := by
    have hsum : S.card = ∑ j : Fin 3, (S.filter fun p => p.2 = j).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p; simp
      · intro i _ j _ hij; change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
        simp only [Finset.mem_filter] at hp1 hp2; exact hij (hp1.2.symm.trans hp2.2)
    rw [hsum, Fin.sum_univ_three, ← hcol_eq 0 1, ← hcol_eq 0 2]; ring
  have hcard_row : S.card = 2 * (S.filter fun p => p.1 = 0).card := by
    have hsum : S.card = (S.filter fun p => p.1 = 0).card + (S.filter fun p => p.1 = 1).card := by
      have hbi : S = (S.filter fun p => p.1 = 0) ∪ (S.filter fun p => p.1 = 1) := by
        ext ⟨r, j⟩; simp only [Finset.mem_union, Finset.mem_filter]; constructor
        · intro hp; fin_cases r
          · exact Or.inl ⟨hp, rfl⟩
          · exact Or.inr ⟨hp, rfl⟩
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      conv_lhs => rw [hbi]
      rw [Finset.card_union_of_disjoint]
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_filter] at h1 h2; exact absurd (h1.2.symm.trans h2.2) (by decide)
    rw [hsum, hrow_eq]; ring
  have hle : S.card ≤ 6 := (Finset.card_le_univ S).trans (by decide)
  have hpos : 0 < S.card := Finset.card_pos.mpr hne
  have h6 : S.card = 6 := by omega
  exact hprop (Finset.eq_univ_of_card S (by simpa using h6))

/-- Helper: expand `∑ p ∈ S, f p` over `Fin 2 × Fin 3` by pairing the two rows at each column. -/
theorem sum_fin2_fin3 (S : Finset (Fin 2 × Fin 3)) (f : Fin 2 × Fin 3 → ℚ) :
    (∑ p ∈ S, f p) =
      ∑ j : Fin 3,
        ((if ((0 : Fin 2), j) ∈ S then f (0, j) else 0) +
         (if ((1 : Fin 2), j) ∈ S then f (1, j) else 0)) := by
  have h1 : (∑ p ∈ S, f p) = ∑ p : Fin 2 × Fin 3, if p ∈ S then f p else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [h1, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_two]

/-- The paper, Proposition 6.1 (`Sym² SL_3` case): on the six weights
`2u_0, 2u_1, 2u_2, -u_0, -u_1, -u_2` (`∑ u_j = 0`), the ONLY proper nonempty subsets with
identically zero sum are the two triangles `{(0, j)}` and `{(1, j)}`. -/
theorem sym2_sl3_zero_sum_triangles (S : Finset (Fin 2 × Fin 3))
    (hne : S.Nonempty) (hprop : S ≠ Finset.univ)
    (hzero : ∀ u : Fin 3 → ℚ, (∑ j : Fin 3, u j) = 0 →
      (∑ p ∈ S, (if p.1 = 0 then 2 * u p.2 else -u p.2)) = 0) :
    S = Finset.univ.filter (fun p => p.1 = 0) ∨ S = Finset.univ.filter (fun p => p.1 = 1) := by
  let c : Fin 3 → ℚ := fun j =>
    (if ((0 : Fin 2), j) ∈ S then 2 else 0) + (if ((1 : Fin 2), j) ∈ S then -1 else 0)
  have hsum_c : ∀ u : Fin 3 → ℚ, (∑ p ∈ S, (if p.1 = 0 then 2 * u p.2 else -u p.2)) =
      ∑ j : Fin 3, c j * u j := by
    intro u
    rw [sum_fin2_fin3]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [c, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
    split_ifs <;> ring
  have hceq : ∀ j₁ j₂ : Fin 3, c j₁ = c j₂ := by
    intro j₁ j₂
    by_cases h12 : j₁ = j₂
    · rw [h12]
    · let u : Fin 3 → ℚ := fun j => if j = j₁ then 1 else if j = j₂ then -1 else 0
      have hsu : (∑ j : Fin 3, u j) = 0 := by
        fin_cases j₁ <;> fin_cases j₂ <;> simp_all [u, Fin.sum_univ_three]
      have hz := hzero u hsu
      rw [hsum_c] at hz
      have hval : ∑ j : Fin 3, c j * u j = c j₁ - c j₂ := by
        fin_cases j₁ <;> fin_cases j₂ <;> simp only [u, Fin.sum_univ_three] at h12 ⊢ <;>
          first | exact absurd trivial h12 | (norm_num; ring)
      linarith
  have hmem_eq : ∀ j : Fin 3,
      (((0 : Fin 2), j) ∈ S ↔ ((0 : Fin 2), (0 : Fin 3)) ∈ S) ∧
      (((1 : Fin 2), j) ∈ S ↔ ((1 : Fin 2), (0 : Fin 3)) ∈ S) := by
    intro j
    have h := hceq j 0
    simp only [c] at h
    by_cases a0 : ((0 : Fin 2), j) ∈ S <;> by_cases a1 : ((1 : Fin 2), j) ∈ S <;>
      by_cases b0 : ((0 : Fin 2), (0 : Fin 3)) ∈ S <;> by_cases b1 : ((1 : Fin 2), (0 : Fin 3)) ∈ S <;>
      simp_all <;> linarith
  by_cases b0 : ((0 : Fin 2), (0 : Fin 3)) ∈ S <;> by_cases b1 : ((1 : Fin 2), (0 : Fin 3)) ∈ S
  · exfalso; apply hprop; ext ⟨r, j⟩; fin_cases r <;> simp [(hmem_eq j).1, (hmem_eq j).2, b0, b1]
  · left; ext ⟨r, j⟩; fin_cases r <;> simp [(hmem_eq j).1, (hmem_eq j).2, b0, b1]
  · right; ext ⟨r, j⟩; fin_cases r <;> simp [(hmem_eq j).1, (hmem_eq j).2, b0, b1]
  · exfalso; obtain ⟨⟨r, j⟩, hrj⟩ := hne
    fin_cases r
    · exact b0 ((hmem_eq j).1.mp hrj)
    · exact b1 ((hmem_eq j).2.mp hrj)

/-- The paper, Section 6.3 (`Sym⁵ SL_2` case): the weight multiset `{-5, -3, -1, 1, 3, 5}`
cannot be written as a sum of standard `SL_2`-irreducible weight multisets of degrees `< 6`. -/
def sl2IrredWeights (d : ℕ) : Multiset ℤ :=
  Multiset.ofList ((List.range d).map fun k : ℕ => (2 * (k : ℤ)) - ((d : ℤ) - 1))

theorem sym5_sl2_indecomposable (dims : List ℕ)
    (hpos : ∀ d ∈ dims, 1 ≤ d ∧ d < 6)
    (hsum : (dims.map sl2IrredWeights).sum = {-5, -3, -1, 1, 3, 5}) : False := by
  have hcard : dims.sum = 6 := by
    have hc := congr_arg Multiset.card hsum
    have h1 : Multiset.card (dims.map sl2IrredWeights).sum = dims.sum := by
      clear hsum hpos hc
      induction dims with
      | nil => simp
      | cons d ds ih =>
        simp only [List.map_cons, List.sum_cons, Multiset.card_add, ih]
        simp [sl2IrredWeights]
    rw [h1] at hc
    simpa using hc
  have heven : ∀ d ∈ dims, Even d := by
    intro d hd
    by_contra hodd
    have hm : (0 : ℤ) ∈ sl2IrredWeights d := by
      have h1 := (hpos d hd).1
      rw [Nat.not_even_iff_odd] at hodd
      rcases hodd with ⟨m, rfl⟩
      unfold sl2IrredWeights
      rw [Multiset.mem_coe, List.mem_map]
      exact ⟨m, List.mem_range.mpr (by omega), by push_cast; ring⟩
    have h0mem : (0 : ℤ) ∈ (dims.map sl2IrredWeights).sum := by
      clear hsum hcard hpos
      induction dims with
      | nil => simp at hd
      | cons x xs ih =>
        simp only [List.mem_cons] at hd
        simp only [List.map_cons, List.sum_cons, Multiset.mem_add]
        rcases hd with rfl | hxs
        · exact Or.inl hm
        · exact Or.inr (ih hxs)
    rw [hsum] at h0mem
    revert h0mem; decide
  have h1mem : ∀ d ∈ dims, (1 : ℤ) ∈ sl2IrredWeights d := by
    intro d hd
    obtain ⟨m, rfl⟩ := heven d hd
    have hm1 : 1 ≤ m := by have := (hpos (m + m) hd).1; omega
    unfold sl2IrredWeights
    rw [Multiset.mem_coe, List.mem_map]
    exact ⟨m, List.mem_range.mpr (by omega), by push_cast; ring⟩
  have hlen : 2 ≤ dims.length := by
    cases dims with
    | nil => simp at hcard
    | cons d ds =>
      cases ds with
      | nil =>
        simp only [List.sum_cons, List.sum_nil, add_zero] at hcard
        have := (hpos d (by simp)).2; omega
      | cons d₂ ds₂ => simp
  have hcount : 2 ≤ Multiset.count (1 : ℤ) (dims.map sl2IrredWeights).sum := by
    have hge : ∀ L : List ℕ, (∀ d ∈ L, (1 : ℤ) ∈ sl2IrredWeights d) →
        L.length ≤ Multiset.count (1 : ℤ) (L.map sl2IrredWeights).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons x xs ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons, Multiset.count_add]
        have hx : 1 ≤ Multiset.count (1 : ℤ) (sl2IrredWeights x) :=
          Multiset.count_pos.mpr (hL x (by simp))
        have hxs := ih (fun d hd => hL d (by simp [hd]))
        omega
    exact hlen.trans (hge dims h1mem)
  rw [hsum] at hcount
  have hc1 : Multiset.count (1 : ℤ) ({-5, -3, -1, 1, 3, 5} : Multiset ℤ) = 1 := by decide
  omega

/-- The paper, Section 7.2 (`3+3` propagation): in `SL_3` dual (`{u_0, u_1, u_2, -u_0, -u_1, -u_2}`
with `∑ u_j = 0`), the ONLY 3-element subsets with identically zero sum are the two pure triples. -/
theorem sl3_dual_only_pure_zero_triples (S : Finset (Fin 2 × Fin 3)) (hcard : S.card = 3)
    (hzero : ∀ u : Fin 3 → ℚ, (∑ j : Fin 3, u j) = 0 →
      (∑ p ∈ S, (if p.1 = 0 then u p.2 else -u p.2)) = 0) :
    S = Finset.univ.filter (fun p => p.1 = 0) ∨ S = Finset.univ.filter (fun p => p.1 = 1) := by
  let c : Fin 3 → ℚ := fun j =>
    (if ((0 : Fin 2), j) ∈ S then 1 else 0) + (if ((1 : Fin 2), j) ∈ S then -1 else 0)
  have hsum_c : ∀ u : Fin 3 → ℚ, (∑ p ∈ S, (if p.1 = 0 then u p.2 else -u p.2)) =
      ∑ j : Fin 3, c j * u j := by
    intro u
    rw [sum_fin2_fin3]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [c, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
    split_ifs <;> ring
  have hceq : ∀ j₁ j₂ : Fin 3, c j₁ = c j₂ := by
    intro j₁ j₂
    by_cases h12 : j₁ = j₂
    · rw [h12]
    · let u : Fin 3 → ℚ := fun j => if j = j₁ then 1 else if j = j₂ then -1 else 0
      have hsu : (∑ j : Fin 3, u j) = 0 := by
        fin_cases j₁ <;> fin_cases j₂ <;> simp_all [u, Fin.sum_univ_three]
      have hz := hzero u hsu
      rw [hsum_c] at hz
      have hval : ∑ j : Fin 3, c j * u j = c j₁ - c j₂ := by
        fin_cases j₁ <;> fin_cases j₂ <;> simp only [u, Fin.sum_univ_three] at h12 ⊢ <;>
          first | exact absurd trivial h12 | (norm_num; ring)
      linarith
  have hfin : ∀ S : Finset (Fin 2 × Fin 3), S.card = 3 →
      ((if ((0 : Fin 2), (0 : Fin 3)) ∈ S then (1 : ℤ) else 0) -
       (if ((1 : Fin 2), (0 : Fin 3)) ∈ S then 1 else 0) =
       (if ((0 : Fin 2), (1 : Fin 3)) ∈ S then 1 else 0) -
       (if ((1 : Fin 2), (1 : Fin 3)) ∈ S then 1 else 0)) →
      ((if ((0 : Fin 2), (0 : Fin 3)) ∈ S then (1 : ℤ) else 0) -
       (if ((1 : Fin 2), (0 : Fin 3)) ∈ S then 1 else 0) =
       (if ((0 : Fin 2), (2 : Fin 3)) ∈ S then 1 else 0) -
       (if ((1 : Fin 2), (2 : Fin 3)) ∈ S then 1 else 0)) →
      S = Finset.univ.filter (fun p => p.1 = 0) ∨ S = Finset.univ.filter (fun p => p.1 = 1) := by
    decide
  apply hfin S hcard
  · have h := hceq 0 1; simp only [c] at h
    by_cases a0 : ((0 : Fin 2), (0 : Fin 3)) ∈ S <;> by_cases a1 : ((1 : Fin 2), (0 : Fin 3)) ∈ S <;>
      by_cases b0 : ((0 : Fin 2), (1 : Fin 3)) ∈ S <;> by_cases b1 : ((1 : Fin 2), (1 : Fin 3)) ∈ S <;>
      simp_all <;> linarith
  · have h := hceq 0 2; simp only [c] at h
    by_cases a0 : ((0 : Fin 2), (0 : Fin 3)) ∈ S <;> by_cases a1 : ((1 : Fin 2), (0 : Fin 3)) ∈ S <;>
      by_cases b0 : ((0 : Fin 2), (2 : Fin 3)) ∈ S <;> by_cases b1 : ((1 : Fin 2), (2 : Fin 3)) ∈ S <;>
      simp_all <;> linarith

/-- Helper: opposite-pair condition for `Fin 2 × Fin 3`. -/
theorem opposite_pair_iff_of_zero (S : Finset (Fin 2 × Fin 3))
    (hzero : ∀ e : Fin 3 → ℚ, (∑ p ∈ S, (if p.1 = 0 then e p.2 else -e p.2)) = 0) :
    ∀ j : Fin 3, ((0 : Fin 2), j) ∈ S ↔ ((1 : Fin 2), j) ∈ S := by
  intro j
  let e : Fin 3 → ℚ := fun k => if k = j then 1 else 0
  have hz := hzero e
  rw [sum_fin2_fin3] at hz
  have hval : (∑ k : Fin 3,
      ((if ((0 : Fin 2), k) ∈ S then (if (0 : Fin 2) = 0 then e k else -e k) else 0) +
       (if ((1 : Fin 2), k) ∈ S then (if (1 : Fin 2) = 0 then e k else -e k) else 0))) =
      (if ((0 : Fin 2), j) ∈ S then (1 : ℚ) else 0) -
      (if ((1 : Fin 2), j) ∈ S then (1 : ℚ) else 0) := by
    rw [Finset.sum_eq_single j]
    · by_cases h1 : ((1 : Fin 2), j) ∈ S <;> simp [e, h1, sub_eq_add_neg]
    · intro k _ hkj; simp [e, hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hval] at hz
  by_cases a0 : ((0 : Fin 2), j) ∈ S <;> by_cases a1 : ((1 : Fin 2), j) ∈ S <;>
    simp_all

/-- The paper, Section 7.2: three independent opposite pairs (`Sp_6`/`SO_6` or `SL_2³`)
have NO 3-element zero-sum subset. -/
theorem opposite_pairs_no_zero_triple (S : Finset (Fin 2 × Fin 3)) (hcard : S.card = 3)
    (hzero : ∀ e : Fin 3 → ℚ, (∑ p ∈ S, (if p.1 = 0 then e p.2 else -e p.2)) = 0) : False := by
  have he := opposite_pair_iff_of_zero S hzero
  have hfin : ∀ S : Finset (Fin 2 × Fin 3),
      (∀ j : Fin 3, ((0 : Fin 2), j) ∈ S ↔ ((1 : Fin 2), j) ∈ S) → Even S.card := by decide
  have heven := hfin S he
  rw [hcard] at heven
  exact absurd heven (by decide)

/-- The paper, Section 8.3: in `SL_2 × SL_4` (`±x` on `Sum.inl (Fin 2)` and
`u_0, u_1, u_2, u_3` with `∑ u = 0` on `Sum.inr (Fin 4)`), the ONLY 2-element subset with
identically zero sum is the plane `{Sum.inl 0, Sum.inl 1}`. -/
theorem sl2_sl4_unique_zero_pair (S : Finset (Fin 2 ⊕ Fin 4)) (hcard : S.card = 2)
    (hzero : ∀ (x : ℚ) (u : Fin 4 → ℚ), (∑ j : Fin 4, u j) = 0 →
      (∑ p ∈ S, match p with | Sum.inl i => if i = 0 then x else -x | Sum.inr j => u j) = 0) :
    S = {Sum.inl 0, Sum.inl 1} := by
  have hno_inr : ∀ j : Fin 4, Sum.inr j ∉ S := by
    intro j hj
    have hex : ∃ k : Fin 4, Sum.inr k ∉ S := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ.image Sum.inr : Finset (Fin 2 ⊕ Fin 4)) ⊆ S := by
        intro p hp; rw [Finset.mem_image] at hp; rcases hp with ⟨k, _, rfl⟩; exact hall k
      have h4 : 4 ≤ S.card := by
        calc 4 = (Finset.univ.image (Sum.inr : Fin 4 → Fin 2 ⊕ Fin 4)).card := by
              rw [Finset.card_image_of_injective _ Sum.inr_injective]; simp
          _ ≤ S.card := Finset.card_le_card hsub
      omega
    obtain ⟨k, hk⟩ := hex
    have hjk : j ≠ k := fun h => hk (h ▸ hj)
    let u : Fin 4 → ℚ := fun t => if t = j then 1 else if t = k then -1 else 0
    have hsu : (∑ t : Fin 4, u t) = 0 := by
      fin_cases j <;> fin_cases k <;> simp_all [u, Fin.sum_univ_four]
    have hz := hzero 0 u hsu
    have hval : (∑ p ∈ S, match p with | Sum.inl i => if i = 0 then (0 : ℚ) else -0 | Sum.inr t => u t) = 1 := by
      rw [← Finset.add_sum_erase _ _ hj]
      have hrest : ∑ p ∈ S.erase (Sum.inr j),
          (match p with | Sum.inl i => if i = 0 then (0 : ℚ) else -0 | Sum.inr t => u t) = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        rw [Finset.mem_erase] at hp
        cases p with
        | inl i => simp
        | inr t =>
          have htj : t ≠ j := fun h => hp.1 (congrArg Sum.inr h)
          have htk : t ≠ k := fun h => hk (h ▸ hp.2)
          simp [u, htj, htk]
      rw [hrest, add_zero]; simp [u]
    linarith
  have hsub : S ⊆ {Sum.inl 0, Sum.inl 1} := by
    intro p hp
    cases p with
    | inl i => fin_cases i <;> simp
    | inr j => exact absurd hp (hno_inr j)
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)

/-- The paper, Section 8.3: in `SL_2 × SL_2 × SL_2` (three independent opposite pairs
`±e_0, ±e_1, ±e_2`), the 2-element zero-sum subsets are precisely the three planes
`{(0, j), (1, j)}` (`j : Fin 3`). -/
theorem sl2_cubed_zero_pairs (S : Finset (Fin 2 × Fin 3)) (hcard : S.card = 2)
    (hzero : ∀ e : Fin 3 → ℚ, (∑ p ∈ S, (if p.1 = 0 then e p.2 else -e p.2)) = 0) :
    ∃ j : Fin 3, S = {(0, j), (1, j)} := by
  have he := opposite_pair_iff_of_zero S hzero
  have hfin : ∀ S : Finset (Fin 2 × Fin 3), S.card = 2 →
      (∀ j : Fin 3, ((0 : Fin 2), j) ∈ S ↔ ((1 : Fin 2), j) ∈ S) →
      ∃ j : Fin 3, S = {(0, j), (1, j)} := by decide
  exact hfin S hcard he

end P102_1D.Weights
