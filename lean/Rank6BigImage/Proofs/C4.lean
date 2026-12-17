-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.GroupTheory.GroupAction.Jordan
public import Rank6BigImage.Defs.Groups
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.PGroup
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! # Primitive actions on six letters

A point stabilizer has index six. If its order is prime to five, either
it contains a three-cycle or it is a two-group. Jordan's theorem excludes
the former and the fixed point count excludes the latter.
-/

public section
namespace Rank6BigImage.Proofs

open MulAction Equiv Equiv.Perm Subgroup

variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
  {G : Subgroup (Perm X)} [IsPreprimitive G X]

/-- A stabilizer fixing a second point is normal, hence trivial in a
faithful primitive action. The resulting regular action cannot have degree six. -/
theorem no_second_fixed (six : Nat.card X = 6) (x y : X)
    (fixed : y ∈ fixedPoints (stabilizer G x) X) : x = y := by
  by_contra ne
  let H := stabilizer G x
  have maximal := IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive G x
  have eq : stabilizer G y = H := by
    have le : H ≤ stabilizer G y := fun g hg => mem_stabilizer_iff.mpr (fixed ⟨g, hg⟩)
    exact (le.eq_or_lt.resolve_right fun lt =>
      (IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive G y).1 (maximal.2 _ lt)).symm
  obtain ⟨g, hg⟩ := exists_smul_eq G x y
  have gn : g ∈ normalizer (H : Set G) := by
    apply mem_normalizer_iff_map_conj_eq.mpr
    exact (stabilizer_smul_eq_stabilizer_map_conj g x).symm.trans (hg ▸ eq)
  have gH : g ∉ H := fun h => ne ((mem_stabilizer_iff.mp h).symm.trans hg)
  have norm : normalizer (H : Set G) = ⊤ :=
    maximal.2 _ (lt_of_le_not_ge le_normalizer (fun ge => gH (ge gn)))
  have triv : H = ⊥ := by
    apply H.eq_bot_iff_forall.mpr
    intro h hh
    apply Subtype.ext
    apply Perm.ext
    intro z
    obtain ⟨a, rfl⟩ := exists_smul_eq G x z
    have an : a ∈ normalizer (H : Set G) := by rw [norm]; exact mem_top _
    have hs : stabilizer G (a • x) = H :=
      (stabilizer_smul_eq_stabilizer_map_conj a x).trans (mem_normalizer_iff_map_conj_eq.mp an)
    exact mem_stabilizer_iff.mp (show h ∈ stabilizer G (a • x) from hs.symm ▸ hh)
  have card : Nat.card G = 6 := by
    rw [← H.index_mul_card]
    have idx : H.index = 6 := by rw [show H = stabilizer G x from rfl, index_stabilizer,
      orbit_eq_univ, Set.ncard_univ, six]
    rw [idx, triv, card_bot, mul_one]
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [card]; decide)
  have lt : H < zpowers a := by
    rw [triv]
    exact bot_lt_iff_ne_bot.mpr fun e => by
      have hc := Nat.card_zpowers a
      rw [e, card_bot, ha] at hc
      contradiction
  have hc := Nat.card_zpowers a
  rw [maximal.2 _ lt, card_top, card, ha] at hc
  contradiction

/-- A primitive permutation group on six letters has order divisible by five. -/
theorem five_dvd_card (six : Nat.card X = 6) : 5 ∣ Nat.card G := by
  classical
  let x : X := Classical.arbitrary X
  let H := stabilizer G x
  have idx : H.index = 6 := by
    rw [show H = stabilizer G x from rfl, index_stabilizer, orbit_eq_univ,
      Set.ncard_univ, six]
  by_cases five : 5 ∣ Nat.card H
  · exact five.trans H.card_subgroup_dvd_card
  by_cases three : 3 ∣ Nat.card H
  · have : Fact (Nat.Prime 3) := ⟨by decide⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 3 three
    let σ : Perm X := g.val.val
    have ord : orderOf σ = 3 := by
      obtain ⟨⟨a, ag⟩, ah⟩ := g
      simpa only [Subgroup.orderOf_mk] using hg
    have fx : σ x = x := mem_stabilizer_iff.mp g.property
    have small : σ.support.card < 2 * orderOf σ := by
      have sub : σ.support ⊆ Finset.univ.erase x := by
        intro i hi
        exact Finset.mem_erase.mpr ⟨fun h => (mem_support.mp hi) (h.symm ▸ fx), Finset.mem_univ _⟩
      have bound := Finset.card_le_card sub
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
        ← Nat.card_eq_fintype_card, six] at bound
      rw [ord]
      omega
    have cycle := isCycle_of_prime_order (σ := σ) (by rw [ord]; decide) small
    have triple : σ.IsThreeCycle :=
      card_support_eq_three_iff.mp (cycle.orderOf.symm.trans ord)
    apply dvd_trans _ (card_dvd_of_le (alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem
      (inferInstance : IsPreprimitive G X) triple g.val.property))
    rw [nat_card_alternatingGroup, six]
    decide
  have dvd : Nat.card H ∣ 120 := by
    have p := G.card_subgroup_dvd_card
    rw [Nat.card_perm, six, ← H.index_mul_card, idx] at p
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 6)
      (show 6 * Nat.card H ∣ 6 * 120 from p)
  have cop : (Nat.card H).Coprime (3 * 5) :=
    Nat.Coprime.mul_right (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3) |>.mpr three).symm
      (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5) |>.mpr five).symm
  have two : IsPGroup 2 H := IsPGroup.of_card_dvd_pow (n := 3)
    (cop.dvd_of_dvd_mul_left (show Nat.card H ∣ (3 * 5) * 2^3 from dvd))
  obtain ⟨y, hy, ne⟩ := two.exists_fixed_point_of_prime_dvd_card_of_fixed_point X
    (by rw [six]; decide) (a := x) (fun g => mem_stabilizer_iff.mp g.property)
  exact (ne (no_second_fixed six x y hy)).elim

/-- The primitive test in Theorem C(4) implies the five-cycle test. -/
theorem primitive_five_cycle (six : Nat.card X = 6) :
    ∃ σ ∈ G, σ.IsCycle ∧ orderOf σ = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨⟨σ, hσ⟩, ord⟩ := exists_prime_orderOf_dvd_card' 5 (five_dvd_card (G := G) six)
  rw [Subgroup.orderOf_mk] at ord
  exact ⟨σ, hσ, isCycle_of_prime_order' (by rw [ord]; decide)
    (by rw [ord, ← Nat.card_eq_fintype_card, six]; decide), ord⟩


/-- A primitive action on six letters is transitive even on
ordered pairs of distinct letters. Move both initial letters to the
fixed letter, rotate the second ones into agreement, then move back. -/
theorem pair_transitive (six : Nat.card X = 6) (a b c d : X)
    (ab : a ≠ b) (cd : c ≠ d) : ∃ g ∈ G, g a = c ∧ g b = d := by
  obtain ⟨σ, hσ, cyc, ord⟩ := primitive_five_cycle (G := G) six
  have sz : (σ.supportᶜ).card = 1 := by
    rw [Finset.card_compl, ← Nat.card_eq_fintype_card, six, ← cyc.orderOf, ord]
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp sz
  obtain ⟨u, hu⟩ := exists_smul_eq G a x
  obtain ⟨v, hv⟩ := exists_smul_eq G c x
  change u.val a = x at hu
  change v.val c = x at hv
  have moving : ∀ z, x ≠ z → σ z ≠ z := by
    intro z hz fz
    have hz' : z ∈ σ.supportᶜ := Finset.mem_compl.mpr (notMem_support.mpr fz)
    rw [hx, Finset.mem_singleton] at hz'
    exact hz hz'.symm
  have fx : σ x = x := notMem_support.mp (Finset.mem_compl.mp (by rw [hx]; simp))
  obtain ⟨n, hn⟩ := cyc.exists_pow_eq (moving (u.val b) (hu ▸ u.val.injective.ne ab))
    (moving (v.val d) (hv ▸ v.val.injective.ne cd))
  have fn : (σ ^ n) x = x := by rw [Perm.coe_pow]; exact Function.iterate_fixed fx _
  refine ⟨v.val⁻¹ * (σ ^ n * u.val), G.mul_mem (G.inv_mem v.property)
    (G.mul_mem (G.pow_mem hσ _) u.property), ?_, ?_⟩
  · rw [Perm.mul_apply, Perm.mul_apply, hu, fn, ← hv]
    exact v.val.symm_apply_apply _
  · rw [Perm.mul_apply, Perm.mul_apply, hn]
    exact v.val.symm_apply_apply _

omit [Nontrivial X] in
/-- An invariant transitive set of five positions forces a five-cycle. -/
theorem quintic_five_cycle (six : Nat.card X = 6) (H : Subgroup (Perm X))
    (T : Finset X) (hT : T.card = 5) (hstab : ∀ g ∈ H, ∀ a ∈ T, g a ∈ T)
    (htrans : ∀ a ∈ T, ∀ b ∈ T, ∃ g ∈ H, g a = b) :
    ∃ σ ∈ H, σ.cycleType = {5} := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < T.card by rw [hT]; decide)
  have orb : orbit H a = (T : Set X) := by
    ext b
    constructor
    · rintro ⟨g, rfl⟩
      exact hstab _ g.property a ha
    · intro hb
      obtain ⟨g, hg, e⟩ := htrans a ha b hb
      exact ⟨⟨g, hg⟩, e⟩
  have div : 5 ∣ Nat.card H := by
    refine ⟨Nat.card (stabilizer H a), ?_⟩
    rw [← (stabilizer H a).index_mul_card, index_stabilizer, orb, Set.ncard_coe_finset, hT]
  obtain ⟨⟨σ, hσ⟩, ord⟩ := exists_prime_orderOf_dvd_card' 5 div
  rw [Subgroup.orderOf_mk] at ord
  have cyc := isCycle_of_prime_order' (σ := σ) (by rw [ord]; decide)
    (by rw [ord, ← Nat.card_eq_fintype_card, six]; decide)
  exact ⟨σ, hσ, by rw [cyc.cycleType, ← cyc.orderOf, ord]⟩

end Rank6BigImage.Proofs

/-! # Five-cycles on a sextic spectrum

The constraints imposed by a five-cycle concern the *values* of products.
Different subsets of the roots need not have different products.
-/

namespace Rank6BigImage.Proofs

open Equiv Equiv.Perm Function Finset Polynomial

variable {X K : Type*} [Fintype X] [DecidableEq X] [Field K]
  {σ : Perm X} {roots : X → K} {F : Type*} [FunLike F K K] [MonoidHomClass F K K]
  {τ : F}

omit [Field K] in
theorem fixed_of_short_orbit {f : K → K} {x : K} (per : f^[5] x = x)
    (s : Finset K) (sm : s.card < 5) (mem : x ∈ s) (stable : Set.MapsTo f s s) :
    f x = x := by
  by_contra ne
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have p := minimalPeriod_eq_prime (f := f) (x := x) (p := 5) per ne
  have h := iterate_injOn_Iio_minimalPeriod (f := f) (x := x)
  rw [p] at h
  have b : (range 5).card ≤ s.card := by
    apply card_le_card_of_injOn (fun i => f^[i] x)
    · exact fun i _ => stable.iterate i mem
    · exact h.mono (fun i hi => mem_range.mp hi)
  rw [card_range] at b
  exact sm.not_ge b

/-- If a power with positive exponent below five is fixed, its
five-periodic base is fixed too, by the bound on polynomial roots. -/
theorem fixed_of_small_power {x : K} (per : τ^[5] x = x)
    {n : ℕ} (pos : 0 < n) (sm : n < 5) (eq : τ (x^n) = x^n) : τ x = x := by
  classical
  apply fixed_of_short_orbit per (nthRootsFinset n (x^n))
  · rw [nthRootsFinset_def]
    exact lt_of_le_of_lt ((Multiset.toFinset_card_le _).trans (card_nthRoots _ _)) sm
  · exact (mem_nthRootsFinset pos _).mpr rfl
  · intro z hz
    exact (mem_nthRootsFinset pos _).mpr (by
      rw [← map_pow, (mem_nthRootsFinset pos _).mp hz, eq])

omit [Fintype X] [DecidableEq X] [Field K] [MonoidHomClass F K K] in
theorem iterate_root (action : ∀ i, τ (roots i) = roots (σ i)) (n : ℕ) (i : X) :
    τ^[n] (roots i) = roots ((σ ^ n) i) := by
  rw [Perm.coe_pow]
  exact ((show Semiconj roots σ τ from fun j => (action j).symm).iterate_right n i).symm

theorem one_fixed_position (six : Nat.card X = 6) (cyc : σ.IsCycle) (ord : orderOf σ = 5)
    {i j : X} (hi : σ i = i) (hj : σ j = j) : i = j := by
  have sz : σ.supportᶜ.card = 1 := by
    rw [card_compl, ← Nat.card_eq_fintype_card, six, ← cyc.orderOf, ord]
  obtain ⟨a, ha⟩ := card_eq_one.mp sz
  have only : ∀ b : X, σ b = b → b = a := fun b h => mem_singleton.mp
    (ha ▸ (mem_compl.mpr (notMem_support.mpr h) : b ∈ σ.supportᶜ))
  exact (only i hi).trans (only j hj).symm

/-- No product of two distinct roots is fixed. -/
theorem pair_moved (six : Nat.card X = 6) (inj : Injective roots)
    (nz : ∀ i, roots i ≠ 0) (cyc : σ.IsCycle) (ord : orderOf σ = 5)
    (action : ∀ i, τ (roots i) = roots (σ i)) {i j : X} (ne : i ≠ j) :
    τ (roots i * roots j) ≠ roots i * roots j := by
  intro eq
  have eq₁ := eq
  rw [map_mul, action, action] at eq₁
  have hi : σ i ≠ i := by
    intro fi
    rw [fi] at eq₁
    exact ne (one_fixed_position six cyc ord fi (inj (mul_left_cancel₀ (nz i) eq₁)))
  have hj : σ j ≠ j := by
    intro fj
    rw [fj] at eq₁
    exact hi (inj (mul_right_cancel₀ (nz j) eq₁))
  obtain ⟨n, hn, hij⟩ := (cyc.sameCycle hi hj).exists_pow_eq'
  have step := iterate_fixed eq n
  rw [iterate_map_mul, iterate_root action, iterate_root action, hij, mul_comm (roots i)] at step
  have hji := inj (mul_left_cancel₀ (nz j) step)
  have twice : σ ^ (n+n) = 1 := cyc.pow_eq_one_iff.mpr ⟨i, hi, by
    rw [pow_add, Perm.mul_apply, hij, hji]⟩
  have div := orderOf_dvd_of_pow_eq_one twice
  rw [ord] at hn div
  have h0 : n = 0 := by omega
  rw [h0, pow_zero, Perm.one_apply] at hij
  exact ne hij

/-- No product of either two or three distinct positions is fixed. -/
theorem product_moved (six : Nat.card X = 6) (inj : Injective roots)
    (nz : ∀ i, roots i ≠ 0) (cyc : σ.IsCycle) (ord : orderOf σ = 5)
    (action : ∀ i, τ (roots i) = roots (σ i)) (s : Finset X)
    (size : s.card = 2 ∨ s.card = 3) : τ (∏ i ∈ s, roots i) ≠ ∏ i ∈ s, roots i := by
  have two : ∀ t : Finset X, t.card = 2 → τ (∏ i ∈ t, roots i) ≠ ∏ i ∈ t, roots i := by
    intro t ht
    obtain ⟨i, j, ne, rfl⟩ := card_eq_two.mp ht
    rw [prod_pair ne]
    exact pair_moved six inj nz cyc ord action ne
  rcases size with h|h
  · exact two s h
  intro fixed
  by_cases sub : s ⊆ σ.support
  · have stable : τ (∏ i ∈ σ.support, roots i) = ∏ i ∈ σ.support, roots i := by
      rw [map_prod]
      exact prod_equiv σ (fun _ => apply_mem_support.symm) (fun i _ => action i)
    have sz : (σ.support \ s).card = 2 := by
      rw [card_sdiff_of_subset sub, ← cyc.orderOf, ord, h]
    apply two _ sz
    apply mul_right_cancel₀ (show (∏ i ∈ s, roots i) ≠ 0 from prod_ne_zero_iff.mpr (fun i _ => nz i))
    conv_lhs => rhs; rw [← fixed]
    rw [← map_mul, prod_sdiff sub, stable]
  · obtain ⟨i, hi, hn⟩ := Finset.not_subset.mp sub
    apply two (s.erase i) (by rw [card_erase_of_mem hi, h])
    apply mul_right_cancel₀ (nz i)
    have fi : τ (roots i) = roots i := by rw [action, notMem_support.mp hn]
    conv_lhs => rhs; rw [← fi]
    rw [← map_mul, prod_erase_mul _ _ hi, fixed]


omit [Fintype X] in
theorem five_periodic (ord : orderOf σ = 5) (action : ∀ i, τ (roots i) = roots (σ i))
    (s : Finset X) : τ^[5] (∏ i ∈ s, roots i) = ∏ i ∈ s, roots i := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, iterate_map_one]
  | @insert a s ha ih =>
    rw [prod_insert ha, iterate_map_mul, ih, iterate_root action, ← ord,
      pow_orderOf_eq_one, Perm.one_apply]

theorem cycle_of_type {p : Perm X} (h : p.cycleType = {5}) : p.IsCycle ∧ orderOf p = 5 := by
  have cyc : p.IsCycle := card_cycleType_eq_one.mp (by rw [h]; rfl)
  exact ⟨cyc, by rw [cyc.orderOf, ← sum_cycleType, h, Multiset.sum_singleton]⟩

/-- Invariance of the value multiset suffices. A five-orbit cannot fit
in that multiset, so every value would have to be fixed. -/
theorem invariant_impossible (six : Nat.card X = 6) (inj : Injective roots)
    (nz : ∀ i, roots i ≠ 0) (shape : σ.cycleType = {5})
    (action : ∀ i, τ (roots i) = roots (σ i))
    (H : Multiset (Finset X)) (hne : H ≠ 0) (hcard : Multiset.card H ≤ 3)
    (hsize : ∀ S ∈ H, S.card = 2 ∨ S.card = 3)
    (hinv : H.map (fun S => τ (∏ i ∈ S, roots i)) = H.map (fun S => ∏ i ∈ S, roots i)) :
    False := by
  classical
  obtain ⟨cyc, ord⟩ := cycle_of_type shape
  obtain ⟨S, hS⟩ := Multiset.exists_mem_of_ne_zero hne
  let values := H.map (fun T => ∏ i ∈ T, roots i)
  apply product_moved six inj nz cyc ord action S (hsize S hS)
  apply fixed_of_short_orbit (five_periodic ord action S) values.toFinset
  · apply lt_of_le_of_lt values.toFinset_card_le
    simp only [values, Multiset.card_map]
    omega
  · exact Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨S, hS, rfl⟩)
  · intro z hz
    obtain ⟨T, ht, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hz)
    apply Multiset.mem_toFinset.mpr
    unfold values
    rw [← hinv]
    exact Multiset.mem_map.mpr ⟨T, ht, rfl⟩

/-- The determinant identity fixes the sixth power of the multiplier.
Taking the two steps of degrees two and three in turn fixes the value
itself, without any assumption about roots of unity in the field. -/
theorem multiplier_impossible (six : Nat.card X = 6) (inj : Injective roots)
    (nz : ∀ i, roots i ≠ 0) (shape : σ.cycleType = {5})
    (action : ∀ i, τ (roots i) = roots (σ i)) (d : K)
    (hd : (Finset.univ.val.map fun i => d / roots i) = Finset.univ.val.map roots) :
    False := by
  obtain ⟨cyc, ord⟩ := cycle_of_type shape
  have pairing (i : X) : ∃ j, d = roots j * roots i := by
    have mem : d / roots i ∈ Finset.univ.val.map roots := by
      rw [← hd]
      exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ_val _, rfl⟩
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp mem
    exact ⟨j, (div_eq_iff (nz i)).mp hj.symm⟩
  have power : d ^ 6 = (∏ i, roots i) ^ 2 := by
    have eq : (∏ i, d / roots i) = ∏ i, roots i := congrArg Multiset.prod hd
    calc
      d ^ 6 = ∏ _i : X, d := by rw [prod_const, card_univ, ← Nat.card_eq_fintype_card, six]
      _ = ∏ i, d / roots i * roots i := prod_congr rfl fun i _ => (div_mul_cancel₀ d (nz i)).symm
      _ = _ := by rw [prod_mul_distrib, eq, sq]
  have fix6 : τ (d ^ 6) = d ^ 6 := by
    rw [power, map_pow, map_prod, funext action, Equiv.prod_comp σ roots]
  have px (i : X) : τ^[5] (roots i) = roots i := by
    rw [iterate_root action, ← ord, pow_orderOf_eq_one, Perm.one_apply]
  obtain ⟨i, mi⟩ := card_pos.mp (show 0 < σ.support.card by rw [← cyc.orderOf, ord]; decide)
  obtain ⟨j, hj⟩ := pairing i
  have per : τ^[5] d = d := by rw [hj, iterate_map_mul, px, px]
  have per3 : τ^[5] (d ^ 3) = d ^ 3 := by rw [iterate_map_pow, per]
  have fix3 : τ (d ^ 3) = d ^ 3 := fixed_of_small_power per3 (n := 2) (by decide)
    (by decide) (by rw [← pow_mul]; exact fix6)
  have fix := fixed_of_small_power per (n := 3) (by decide) (by decide) fix3
  rw [hj] at fix
  by_cases eq : j = i
  · rw [eq, ← sq] at fix
    have ri := fixed_of_small_power (px i) (n := 2) (by decide) (by decide) fix
    rw [action] at ri
    exact mem_support.mp mi (inj ri)
  · exact pair_moved six inj nz cyc ord action eq fix

end Rank6BigImage.Proofs

namespace Rank6BigImage
open Proofs
open Multiset
/-! ## Section 8.4. A five-cycle -/

theorem sec8_4_no_fixed_small_product_proof {K : Type*} [Field K] (r : Fin 6 → K)
    (hr : Function.Injective r) (h0 : ∀ i, r i ≠ 0) (σ : Equiv.Perm (Fin 6))
    (hσ : σ.cycleType = {5}) (g : K ≃+* K) (hg : ∀ i, g (r i) = r (σ i))
    (S : Finset (Fin 6)) (hS : S.card = 2 ∨ S.card = 3) :
    g (∏ i ∈ S, r i) ≠ ∏ i ∈ S, r i := by
  obtain ⟨cyc, ord⟩ := cycle_of_type hσ
  exact product_moved (by simp) hr h0 cyc ord hg S hS

theorem sec8_4_no_multiplier_proof {K : Type*} [Field K] (r : Fin 6 → K)
    (hr : Function.Injective r) (h0 : ∀ i, r i ≠ 0) (σ : Equiv.Perm (Fin 6))
    (hσ : σ.cycleType = {5}) (g : K ≃+* K) (hg : ∀ i, g (r i) = r (σ i)) (d : K)
    (hd : (Finset.univ.val.map fun i => d / r i) = Finset.univ.val.map r) : False := by
  exact multiplier_impossible (by simp) hr h0 hσ hg d hd

theorem sec8_4_no_invariant_list_proof {K : Type*} [Field K] (r : Fin 6 → K)
    (hr : Function.Injective r) (h0 : ∀ i, r i ≠ 0) (σ : Equiv.Perm (Fin 6))
    (hσ : σ.cycleType = {5}) (g : K ≃+* K) (hg : ∀ i, g (r i) = r (σ i))
    (H : Multiset (Finset (Fin 6))) (hne : H ≠ 0) (hcard : card H ≤ 3)
    (hsize : ∀ S ∈ H, S.card = 2 ∨ S.card = 3)
    (hinv : H.map (fun S => g (∏ i ∈ S, r i)) = H.map (fun S => ∏ i ∈ S, r i)) : False := by
  exact invariant_impossible (by simp) hr h0 hσ hg H hne hcard hsize hinv

theorem sec8_4_quintic_five_cycle_proof (G : Subgroup (Equiv.Perm (Fin 6))) (T : Finset (Fin 6))
    (hT : T.card = 5) (hstab : ∀ g ∈ G, ∀ a ∈ T, g a ∈ T)
    (htrans : ∀ a ∈ T, ∀ b ∈ T, ∃ g ∈ G, g a = b) :
    ∃ σ ∈ G, σ.cycleType = {5} := by
  exact quintic_five_cycle (by simp) G T hT hstab htrans

/-! ## Section 8.5. A primitive group -/

theorem sec8_5_primitive_pair_transitive_proof (G : Subgroup (Equiv.Perm (Fin 6)))
    [MulAction.IsPreprimitive G (Fin 6)] (S T : Finset (Fin 6)) (hS : S.card = 2)
    (hT : T.card = 2) : ∃ g ∈ G, S.map (g : Equiv.Perm (Fin 6)).toEmbedding = T := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS
  obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp hT
  obtain ⟨g, hg, ga, gb⟩ := pair_transitive (G := G) (by simp) a b c d hab hcd
  exact ⟨g, hg, by simp [ga, gb]⟩

theorem sec8_5_primitive_five_cycle_proof (G : Subgroup (Equiv.Perm (Fin 6)))
    [MulAction.IsPreprimitive G (Fin 6)] : ∃ σ ∈ G, σ.cycleType = {5} := by
  obtain ⟨σ, hσ, cyc, ord⟩ := primitive_five_cycle (G := G) (by simp)
  exact ⟨σ, hσ, by rw [cyc.cycleType, ← cyc.orderOf, ord]⟩

/-! ## Theorem C(4) -/

theorem theoremC4_given_reduction_proof {K : Type*} [Field K] (r : Fin 6 → K) (hr : Function.Injective r)
    (h0 : ∀ i, r i ≠ 0) (Γ : Subgroup (K ≃+* K))
    (hgrp : (∃ σ ∈ inducedPerms r Γ, σ.cycleType = {5}) ∨
      ∃ G : Subgroup (Equiv.Perm (Fin 6)),
        (G : Set (Equiv.Perm (Fin 6))) ⊆ inducedPerms r Γ ∧ MulAction.IsPreprimitive G (Fin 6))
    (Reducible : Prop)
    (hpaper : Reducible →
      (∃ d : K, (Finset.univ.val.map fun i => d / r i) = Finset.univ.val.map r) ∨
      ∃ H : Multiset (Finset (Fin 6)), H ≠ 0 ∧ card H ≤ 3 ∧
        (∀ S ∈ H, S.card = 2 ∨ S.card = 3) ∧
        ∀ g ∈ Γ, H.map (fun S => g (∏ i ∈ S, r i)) = H.map (fun S => ∏ i ∈ S, r i)) :
    ¬ Reducible := by
  have hasCycle : ∃ σ ∈ inducedPerms r Γ, σ.cycleType = {5} := by
    rcases hgrp with h|⟨G, hG, prim⟩
    · exact h
    · obtain ⟨σ, hσ, shape⟩ := sec8_5_primitive_five_cycle_proof G
      exact ⟨σ, hG hσ, shape⟩
  obtain ⟨σ, ⟨g, gΓ, hg⟩, hσ⟩ := hasCycle
  intro red
  rcases hpaper red with ⟨d, hd⟩ | ⟨H, hne, hcard, hsize, hinv⟩
  · exact sec8_4_no_multiplier_proof r hr h0 σ hσ g hg d hd
  · exact sec8_4_no_invariant_list_proof r hr h0 σ hσ g hg H hne hcard hsize (hinv g gΓ)


end Rank6BigImage
