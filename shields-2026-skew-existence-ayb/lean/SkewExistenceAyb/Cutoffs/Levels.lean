/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# `app:cutoffs`: level arguments on the terminal lists

The closing steps of the high protected choice and the description of a nonzero charge in
`subsec:short-histories`, on abstract lists: shifts which preserve every level off a reference one,
the sum over one residue class which compares the two levels of the grid list, and the constant
increments with a single omitted class.
-/

namespace SkewExistenceAyb.Cutoffs

open Finset

/-- **A nonreference level cannot survive generating shifts.**  If every shift in a generating set
of a finite group preserves each level of `U` different from the level at `r`, then `U` is
constant.  This is the last step of the high protected choice in `prop:short-history`, with and
without the joint term. -/
theorem eq_level_of_generating_shifts {G V : Type*} [AddCommGroup G] [Finite G] (U : G → V)
    (r : G) (S : Set G) (gen : AddSubgroup.closure S = ⊤)
    (step : ∀ x, U x ≠ U r → ∀ s ∈ S, U (x + s) = U x) : ∀ x, U x = U r := by
  intro x
  by_contra hx
  have mem : ∀ t ∈ AddSubmonoid.closure S, ∀ y, U y = U x → U (y + t) = U x := by
    intro t ht
    induction ht using AddSubmonoid.closure_induction with
    | mem s hs =>
      intro y hy
      rw [step y (hy ▸ hx) s hs, hy]
    | zero => simp
    | add a b _ _ iha ihb =>
      intro y hy
      rw [← add_assoc]
      exact ihb _ (iha y hy)
  have top : r - x ∈ AddSubmonoid.closure S := by
    rw [← AddSubgroup.closure_toAddSubmonoid_of_finite, AddSubgroup.mem_toAddSubmonoid, gen]
    trivial
  have := mem _ top x rfl
  rw [add_sub_cancel] at this
  exact hx this.symm

/-- **The sum over one class of a joint window.**  Let `r` divide the shift `j` and the period `L`.
If `W (i + L) = W i` on the class `-1 mod r` in `(L, L + j]`, then on that class the sum of
`W y - W (y - j)` over `(L + j, 2 L + j]` vanishes. -/
theorem sum_window_sub_eq_zero {V : Type*} [AddCommGroup V] (W : ℕ → V) {r j L : ℕ} (rj : r ∣ j)
    (rL : r ∣ L) (per : ∀ i ∈ Ioc L (L + j), r ∣ i + 1 → W (i + L) = W i) :
    ∑ y ∈ Ioc (L + j) (2 * L + j), (if r ∣ y + 1 then W y - W (y - j) else 0) = 0 := by
  set g : ℕ → V := fun y => if r ∣ y + 1 then W y else 0 with hg
  have back : ∑ y ∈ Ioc (L + j) (2 * L + j), (if r ∣ y + 1 then W (y - j) else 0)
      = ∑ y ∈ Ioc L (2 * L), g y := by
    rw [← map_add_right_Ioc L (2 * L) j, sum_map]
    refine sum_congr rfl fun y _ => ?_
    simp only [addRightEmbedding_apply, hg, Nat.add_sub_cancel]
    exact if_congr (by rw [show y + j + 1 = y + 1 + j by ring, Nat.dvd_add_left rj]) rfl rfl
  have far : ∑ y ∈ Ioc (2 * L) (2 * L + j), g y = ∑ y ∈ Ioc L (L + j), g y := by
    rw [show 2 * L = L + L by ring, show L + L + j = L + j + L by ring,
      ← map_add_right_Ioc L (L + j) L, sum_map]
    refine sum_congr rfl fun i hi => ?_
    have c : r ∣ i + L + 1 ↔ r ∣ i + 1 := by
      rw [show i + L + 1 = i + 1 + L by ring, Nat.dvd_add_left rL]
    simp only [addRightEmbedding_apply, hg]
    by_cases d : r ∣ i + 1
    · rw [ite_eq_left (c.2 d), ite_eq_left d, per i hi d]
    · rw [ite_eq_right (mt c.1 d), ite_eq_right d]
  have split : ∑ y ∈ Ioc L (L + j), g y + ∑ y ∈ Ioc (L + j) (2 * L + j), g y
      = ∑ y ∈ Ioc L (2 * L), g y + ∑ y ∈ Ioc (2 * L) (2 * L + j), g y := by
    rw [sum_Ioc_consecutive g (by omega) (by omega), sum_Ioc_consecutive g (by omega) (by omega)]
  have eq : ∑ y ∈ Ioc (L + j) (2 * L + j), g y = ∑ y ∈ Ioc L (2 * L), g y := by
    rw [far, add_comm (∑ y ∈ Ioc L (2 * L), g y)] at split
    exact add_left_cancel split
  have : ∀ y, (if r ∣ y + 1 then W y - W (y - j) else 0)
      = g y - (if r ∣ y + 1 then W (y - j) else 0) := fun y => by
    simp only [hg]
    split_ifs <;> simp
  simp only [this]
  rw [sum_sub_distrib, back, eq, sub_self]

/-- **The two levels of the grid list agree on the joint sites.**  If
`a Δ + b (W y - W (y - j)) = 0` at every `y ≡ -1 mod r` in `(L + j, 2 L + j]`, with `a ≠ 0` and `W`
repeating after `L` as above, then `Δ = 0`.  In `prop:short-history`, `Δ = U_{R-j} - U_R`,
`a = a_1` and `b = b_j`. -/
theorem level_eq_zero_of_window {K : Type*} [Field K] [CharZero K] (W : ℕ → K) {a b Δ : K}
    (a0 : a ≠ 0) {r j L : ℕ} (r0 : 0 < r) (L0 : 0 < L) (rj : r ∣ j) (rL : r ∣ L)
    (per : ∀ i ∈ Ioc L (L + j), r ∣ i + 1 → W (i + L) = W i)
    (eq : ∀ y ∈ Ioc (L + j) (2 * L + j), r ∣ y + 1 → a * Δ + b * (W y - W (y - j)) = 0) :
    Δ = 0 := by
  set s := (Ioc (L + j) (2 * L + j)).filter fun y => r ∣ y + 1 with hs
  have ne : s.Nonempty := by
    rcases eq_or_ne r 1 with h | h
    · refine ⟨2 * L + j, ?_⟩
      rw [hs, mem_filter, mem_Ioc]
      exact ⟨⟨by omega, le_rfl⟩, by rw [h]; exact one_dvd _⟩
    · have rle := Nat.le_of_dvd L0 rL
      refine ⟨2 * L + j - 1, ?_⟩
      rw [hs, mem_filter, mem_Ioc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [show 2 * L + j - 1 + 1 = 2 * L + j by omega]
      exact Nat.dvd_add (dvd_mul_of_dvd_right rL 2) rj
  have total : ∑ y ∈ s, (a * Δ + b * (W y - W (y - j))) = 0 :=
    sum_eq_zero fun y hy => by
      rw [hs, mem_filter] at hy
      exact eq y hy.1 hy.2
  have w : ∑ y ∈ s, (W y - W (y - j)) = 0 := by
    rw [hs, sum_filter]
    exact sum_window_sub_eq_zero W rj rL per
  rw [sum_add_distrib, sum_const, ← mul_sum, w, mul_zero, add_zero, nsmul_eq_mul] at total
  have c : (s.card : K) ≠ 0 := Nat.cast_ne_zero.2 (card_pos.2 ne).ne'
  exact (mul_eq_zero.1 ((mul_eq_zero.1 total).resolve_left c)).resolve_left a0

/-- **Constant increments with one omitted class.**  On `ℤ / L` let `R` be a generator and let
`P i - P (i - R) = c ≠ 0` for every `i ≠ R`.  Then the levels of `P` are distinct, and the omitted
increment is `-(L - 1) c`.  These are the `L` distinct levels of the second remaining case of
`subsec:short-histories` in `prop:short-history`. -/
theorem injective_of_increments {K : Type*} [Field K] [CharZero K] {L : ℕ} [NeZero L]
    (R : ZMod L) (unit : IsUnit R) (P : ZMod L → K) (c : K) (c0 : c ≠ 0)
    (inc : ∀ i, i ≠ R → P i - P (i - R) = c) :
    Function.Injective P ∧ P R - P 0 = -(((L : K) - 1) * c) := by
  have L0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have nz : ∀ k : ℕ, 0 < k → k < L → (k : ZMod L) * R ≠ 0 := fun k k0 kL h => by
    rw [unit.mul_left_eq_zero, ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd k0 h) (by omega)
  have walk : ∀ k : ℕ, k < L → P (((k + 1 : ℕ) : ZMod L) * R) = P R + k * c := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro kL
      have step : ((k + 1 + 1 : ℕ) : ZMod L) * R - R = ((k + 1 : ℕ) : ZMod L) * R := by
        push_cast
        ring
      have ne : ((k + 1 + 1 : ℕ) : ZMod L) * R ≠ R := fun h => by
        rw [h, sub_self] at step
        exact nz (k + 1) (by omega) kL step.symm
      have := inc _ ne
      rw [step, ih (by omega)] at this
      push_cast at this ⊢
      linear_combination this
  have rep : ∀ x : ZMod L, ∃ k, k < L ∧ ((k + 1 : ℕ) : ZMod L) * R = x := by
    intro x
    obtain ⟨v, rfl⟩ := unit
    refine ⟨(x * ↑v⁻¹ - 1).val, ZMod.val_lt _, ?_⟩
    push_cast
    rw [ZMod.natCast_zmod_val, sub_add_cancel, mul_assoc, Units.inv_mul, mul_one]
  constructor
  · intro x y h
    obtain ⟨k, kL, rfl⟩ := rep x
    obtain ⟨k', kL', rfl⟩ := rep y
    rw [walk k kL, walk k' kL', add_right_inj] at h
    rw [Nat.cast_injective (mul_right_cancel₀ c0 h)]
  · have h := walk (L - 1) (by omega)
    rw [show L - 1 + 1 = L by omega, ZMod.natCast_self, zero_mul, Nat.cast_sub (by omega),
      Nat.cast_one] at h
    linear_combination -h

/-- **The orbit through the omitted vertex.**  An odd list which the step `h` preserves on every
edge avoiding zero is preserved by `h` everywhere.  This is the joint degree at an occupied lag
site in `prop:short-history`. -/
theorem periodic_of_punctured {G K : Type*} [AddCommGroup G] [Finite G] [Field K] [CharZero K]
    (F : G → K) (odd : ∀ x, F (-x) = -F x) (h : G)
    (step : ∀ x, x ≠ 0 → x + h ≠ 0 → F (x + h) = F x) : Function.Periodic F h := by
  have F0 : F 0 = 0 := by
    have e := odd 0
    rw [neg_zero] at e
    exact CharZero.eq_neg_self_iff.1 e
  rcases eq_or_ne h 0 with rfl | h0
  · intro x
    rw [add_zero]
  set n := addOrderOf h with hn
  have n0 : 0 < n := addOrderOf_pos h
  have n1 : n ≠ 1 := fun c => h0 (AddMonoid.addOrderOf_eq_one_iff.1 c)
  have nz : ∀ k, 0 < k → k < n → k • h ≠ 0 := fun k k0 kn =>
    nsmul_ne_zero_of_lt_addOrderOf k0.ne' kn
  have walk : ∀ k, k + 1 < n → F ((k + 1) • h) = F h := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro kn
      rw [succ_nsmul, step _ (nz _ (by omega) (by omega))
        (by rw [← succ_nsmul]; exact nz _ (by omega) kn), ih (by omega)]
  have last : (n - 1) • h = -h := by
    refine eq_neg_of_add_eq_zero_left ?_
    rw [← succ_nsmul, show n - 1 + 1 = n by omega, hn, addOrderOf_nsmul_eq_zero]
  have Fh : F h = 0 := by
    have e := walk (n - 2) (by omega)
    rw [show n - 2 + 1 = n - 1 by omega, last, odd] at e
    exact CharZero.eq_neg_self_iff.1 e.symm
  intro x
  rcases eq_or_ne x 0 with rfl | x0
  · rw [zero_add, Fh, F0]
  rcases eq_or_ne (x + h) 0 with e | e
  · rw [e, eq_neg_of_add_eq_zero_left e, odd, Fh, neg_zero, F0]
  · exact step x x0 e

end SkewExistenceAyb.Cutoffs
