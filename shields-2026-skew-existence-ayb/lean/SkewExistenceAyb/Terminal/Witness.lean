/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Terminal.Start
import SkewExistenceAyb.Terminal.Cycle
import SkewExistenceAyb.Terminal.Sizes

/-!
# Witnesses for the statements below the projected end

A pair of tables on the single total `40`, satisfying every hypothesis of
`projected_start_equal` with a nonzero cycle and a nonzero active coefficient, and instances of the
other bundles of hypotheses.  The tables satisfy the polarized identity on the box; they are not
taken from words.
-/

namespace SkewExistenceAyb.Terminal.Witness

open Finset

/-- The odd list of period `5`, with levels at `2` and `3`. -/
def f : ZMod 5 → ℚ := fun x => if x = 2 then 1 else if x = 3 then -1 else 0

theorem f_odd (x : ZMod 5) : f (-x) = -f x := by revert x; decide

/-- The column of `X'`. -/
def x (s : ℕ) : ℚ := if 0 < s ∧ s < 40 then f s else 0

/-- The column of `Y'`, on multiples of `5`. -/
def y (s : ℕ) : ℚ := if s = 15 then 1 else if s = 25 then -1 else 0

/-- The table on the total `40` with column `c`. -/
def tab (c : ℕ → ℚ) (u v : ℕ) : ℚ := if u + v = 40 then c v else 0

theorem f_five (s : ℕ) (h : 5 ∣ s) : f s = 0 := by
  rw [(ZMod.natCast_eq_zero_iff s 5).2 h]; decide

theorem x_odd (s : ℕ) : x (40 - s) = -x s := by
  unfold x
  by_cases h : 0 < s ∧ s < 40
  · rw [ite_eq_left h, ite_eq_left (by omega), Nat.cast_sub h.2.le,
      show ((40 : ℕ) : ZMod 5) = 0 by decide, zero_sub, f_odd]
  · rw [ite_eq_right h, ite_eq_right (by omega), neg_zero]

theorem y_odd (s : ℕ) : y (40 - s) = -y s := by
  unfold y
  rcases eq_or_ne s 15 with h | h
  · subst h; norm_num
  rcases eq_or_ne s 25 with h' | h'
  · subst h'; norm_num
  rw [ite_eq_right h, ite_eq_right h', ite_eq_right (by omega : ¬40 - s = 15),
    ite_eq_right (by omega : ¬40 - s = 25), neg_zero]

theorem tab_skew (c : ℕ → ℚ) (odd : ∀ s, c (40 - s) = -c s) (u v : ℕ) :
    tab c u v = -tab c v u := by
  unfold tab
  by_cases h : u + v = 40
  · rw [ite_eq_left h, ite_eq_left (by omega), show u = 40 - v by omega, odd, neg_neg]
  · rw [ite_eq_right h, ite_eq_right (by omega), neg_zero]

/-- Each product of the identity vanishes by itself. -/
theorem key (a b c : ℕ) (ha : a ≤ 41) (hb : b ≤ 41) (hc : c ≤ 41) (s : a + b + c = 80) :
    y c * (x a + x b) = 0 := by
  by_cases h : c = 15 ∨ c = 25
  swap
  · rw [not_or] at h
    simp [y, h.1, h.2]
  have sum : x a + x b = 0 := by
    have big : ∀ a b : ℕ, a = 41 → a + b + c = 80 → x a + x b = 0 := by
      intro a b ha s
      have : x a = 0 := ite_eq_right (by omega)
      rw [this, zero_add]
      unfold x
      split_ifs
      · rcases h with rfl | rfl
        · rw [show b = 24 by omega]; decide
        · rw [show b = 14 by omega]; decide
      · rfl
    rcases eq_or_lt_of_le ha with ha' | ha'
    · exact big a b ha' s
    rcases eq_or_lt_of_le hb with hb' | hb'
    · rw [add_comm]; exact big b a hb' (by omega)
    have mid : ∀ a b : ℕ, a = 40 → a + b + c = 80 → x a + x b = 0 := by
      intro a b ha s
      have : x a = 0 := ite_eq_right (by omega)
      rw [this, zero_add]
      unfold x
      split_ifs
      · exact f_five b (by omega)
      · rfl
    rcases eq_or_lt_of_le (show a ≤ 40 by omega) with ha'' | ha''
    · exact mid a b ha'' s
    rcases eq_or_lt_of_le (show b ≤ 40 by omega) with hb'' | hb''
    · rw [add_comm]; exact mid b a hb'' (by omega)
    have : (a : ZMod 5) = -(b : ZMod 5) := by
      refine eq_neg_of_add_eq_zero_left ?_
      rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
      omega
    unfold x
    rw [ite_eq_left (by omega), ite_eq_left (by omega), this, f_odd, neg_add_cancel]
  rw [sum, mul_zero]

/-- A product of two entries vanishes off the total degree `80`. -/
theorem prod_zero {u v w z : ℕ} (h : u + v + w + z ≠ 80) : tab x u v * tab y w z = 0 := by
  unfold tab
  split_ifs <;> first | omega | simp

theorem first (a b c : ℕ) (s : a + b + c = 80) :
    ∑ p ∈ range (b + 1), tab x a p * tab y (b - p) c = x (40 - a) * y c := by
  rw [sum_eq_single (40 - a)]
  · unfold tab
    by_cases h : a ≤ 40
    · rw [ite_eq_left (by omega)]
      by_cases hc : c ≤ 40
      · by_cases hp : 40 - a ≤ b
        · rw [ite_eq_left (by omega)]
        · have : y c = 0 := by unfold y; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          simp [this]
      · have : y c = 0 := by unfold y; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        simp [this]
    · rw [ite_eq_right (by omega), show 40 - a = 0 by omega]
      simp [x]
  · intro p _ hp
    unfold tab
    by_cases h : a + p = 40
    · omega
    · rw [ite_eq_right h, zero_mul]
  · intro h
    rw [mem_range] at h
    have : y c = 0 := by unfold y; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    unfold tab
    split_ifs <;> simp [this]

theorem second (a b c : ℕ) (s : a + b + c = 80) :
    ∑ p ∈ range (a + 1), tab x p b * tab y c (a - p) = x b * y (40 - c) := by
  have y0 : 40 < c → y (40 - c) = 0 := fun h => by
    rw [show 40 - c = 0 by omega]; rfl
  have x0 : 40 < b → x b = 0 := fun h => ite_eq_right (by omega)
  rw [sum_eq_single (40 - b)]
  · unfold tab
    by_cases hb : b ≤ 40
    · rw [ite_eq_left (by omega)]
      by_cases hc : c ≤ 40
      · by_cases hp : 40 - b ≤ a
        · rw [ite_eq_left (by omega), show a - (40 - b) = 40 - c by omega]
        · omega
      · rw [y0 (by omega), ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega), x0 (by omega), zero_mul, zero_mul]
  · intro p _ hp
    unfold tab
    by_cases h : p + b = 40
    · omega
    · rw [ite_eq_right h, zero_mul]
  · intro h
    rw [mem_range] at h
    rw [show tab y c (a - (40 - b)) = 0 from ite_eq_right (by omega), mul_zero]

/-- One cyclic term of the identity on the total degree `80`. -/
theorem term (a b c : ℕ) (ha : a ≤ 41) (hb : b ≤ 41) (hc : c ≤ 41) (s : a + b + c = 80) :
    ∑ p ∈ range (b + 1), tab x a p * tab y (b - p) c
      + ∑ p ∈ range (a + 1), tab x p b * tab y c (a - p) = 0 := by
  rw [first a b c s, second a b c s, x_odd, y_odd]
  linear_combination -key a b c ha hb hc s

theorem pol : ∀ α ≤ 40 + 1, ∀ β ≤ 40 + 1, ∀ γ ≤ 40 + 1,
    (∑ p ∈ range (β + 1), tab x α p * tab y (β - p) γ
        + ∑ p ∈ range (α + 1), tab x p β * tab y γ (α - p))
      + (∑ p ∈ range (γ + 1), tab x β p * tab y (γ - p) α
        + ∑ p ∈ range (β + 1), tab x p γ * tab y α (β - p))
      + (∑ p ∈ range (α + 1), tab x γ p * tab y (α - p) β
        + ∑ p ∈ range (γ + 1), tab x p α * tab y β (γ - p)) = 0 := by
  intro α hα β hβ γ hγ
  by_cases s : α + β + γ = 80
  · rw [term α β γ hα hβ hγ s, term β γ α hβ hγ hα (by omega), term γ α β hγ hα hβ (by omega),
      add_zero, add_zero]
  · have z : ∀ (u m w : ℕ), u + m + w ≠ 80 →
        ∑ p ∈ range (m + 1), tab x u p * tab y (m - p) w = 0 := fun u m w h =>
      sum_eq_zero fun p hp => prod_zero (by have := mem_range.1 hp; omega)
    have z' : ∀ (u m w : ℕ), u + m + w ≠ 80 →
        ∑ p ∈ range (m + 1), tab x p u * tab y w (m - p) = 0 := fun u m w h =>
      sum_eq_zero fun p hp => prod_zero (by have := mem_range.1 hp; omega)
    rw [z α β γ s, z' β α γ (by omega), z β γ α (by omega), z' γ β α (by omega),
      z γ α β (by omega), z' α γ β (by omega)]
    simp

/-- All the hypotheses of `projected_start_equal` hold, with `n = 40`, `e = 1`, `H = 0`, `q = 5`,
`L = 10`, `t = 5`, and the cycle is not zero. -/
theorem start_witness : (∀ z : ℤ, -(1 : ℤ) ≤ z → z ≤ 1 → f z = 0) ∧ f 2 ≠ 0 := by
  refine ⟨projected_start_equal (X := tab x) (Y := tab y) (n := 40) (e := 1) (H := 0) (q := 5)
    (L := 10) (t := 5) (f := f) (tab_skew x x_odd) (tab_skew y y_odd)
    (fun i j h => ite_eq_right (by omega)) (fun i j h => ite_eq_right (by omega)) pol
    (fun u v c h => absurd (ite_eq_right (by omega) : tab x u v = 0) c) ?_ f_odd ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_, by decide⟩
  · intro u v c h
    unfold tab y at c
    split_ifs at c <;> first | exact absurd rfl c | omega
  · intro s s0 s1 _
    unfold tab x
    rw [ite_eq_left (by omega), ite_eq_left ⟨s0, s1⟩]
  · have : tabC (tab y) 40 0 ((5 + 10 : ℕ) : ℤ) = 1 := by
      norm_num [tabC, zent, tab, y]
    rw [this]
    exact one_ne_zero

/-- The hypotheses of `exists_loss` hold on `ℤ/5`, with `δ = 0` and `i = 1`. -/
theorem loss_witness : ∃ x : ZMod 5, f x ≠ 0 ∧ f x ≠ f (x - 1) ∧ x ≠ 1 + 0 :=
  exists_loss (fun x => by rw [zero_sub, f_odd]) ⟨2, by decide⟩

/-- The sizes of `subsec:no-negative-drop` are consistent: `d = 10`, `δ = 0`, `e = 2`, `K = 2`,
`p = 20`, `H = 10`, `m = 60`. -/
theorem drop_witness : (0 : ℤ) < 70 - (-0 + 1 + 3) - 1 - 1 ∧ (70 : ℤ) - (-0 + 1 + 3) - 1 - 1 < 70 :=
  drop_last_site (m := 60) (H := 10) (n := 70) (p := 20) (δ := 0) (e := 2) (K := 2) (d := 10)
    (s := 1) (j := 3) (i₁ := 1) (i₂ := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end SkewExistenceAyb.Terminal.Witness
