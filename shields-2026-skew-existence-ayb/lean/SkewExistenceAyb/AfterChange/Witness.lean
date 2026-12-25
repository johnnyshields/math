/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.AfterChange.ReverseData

/-!
# An instance of the lists of `subsec:reverse-clock`

The hypotheses of `ReverseData` hold on lists with nonzero leading list, nonzero profile and a
nonzero layer at the grade `d`: `d = 3`, `δ = 0`, `P = 12`, `H = 3`, `N = 60`, `R = 3`.
-/

namespace SkewExistenceAyb.AfterChange

open Finset

namespace Witness

/-- The profile, of least period three. -/
def f (a : ℤ) : ℚ := if a % 3 = 1 then 1 else if a % 3 = 2 then -1 else 0

/-- The leading list and the layer at grade three. -/
def W (s : ℕ) (i : ℤ) : ℚ :=
  if s = 0 then (if i = 12 then 1 else if i = 48 then -1 else 0)
  else if s = 3 ∧ 0 ≤ i ∧ i ≤ 57 then
    (if i % 12 = 3 then 1 else if i % 12 = 6 then -1 else 0)
  else 0

/-- The list of the reading with the pulse: the profile at grade zero. -/
def Z (u : ℕ) (a : ℤ) : ℚ := if u = 0 then f a else 0

theorem f_pair {j k : ℤ} (h : (3 : ℤ) ∣ j + k) : f j + f k = 0 := by
  unfold f
  split_ifs <;> first | (exfalso; omega) | norm_num

theorem W_grid {s : ℕ} {i : ℤ} (h : W s i ≠ 0) : (3 : ℤ) ∣ i := by
  unfold W at h
  split_ifs at h <;> first | exact absurd rfl h | omega

/-- The identity at one placement: a layer of positive grade meets the profile. -/
theorem term_zero (r s : ℕ) (hr0 : 0 < r) (hr : r ≤ 3) (hs : s ≤ r) (i j k : ℤ)
    (h : i + j + k = 60 + 0 - r) : W s i * (Z (r - s) j + Z (r - s) k) = 0 := by
  by_cases hW : W s i = 0
  · rw [hW, zero_mul]
  refine mul_eq_zero_of_right _ ?_
  unfold Z
  split_ifs with h0
  swap
  · rw [add_zero]
  have hs3 : s = 3 := by
    unfold W at hW
    split_ifs at hW <;> first | exact absurd rfl hW | omega
  have := W_grid hW
  exact f_pair (by omega)

theorem data : ReverseData 60 0 3 12 3 3 W Z f where
  d_pos := by norm_num
  P_pos := by norm_num
  d_dvd_P := by norm_num
  d_dvd_N := by norm_num
  d_dvd_H := by norm_num
  δ_nonneg := le_rfl
  δ_lt := by norm_num
  supp s i h := by
    unfold W at h
    split_ifs at h <;> first | exact absurd rfl h | omega
  skewW s i := by
    unfold W
    split_ifs <;> first | (exfalso; omega) | norm_num
  skewZ u a := by
    unfold Z
    split_ifs
    · exact f_pair (by omega)
    · rw [add_zero]
  grid0 i h := W_grid h
  f_periodic a b h := by
    unfold f
    rw [Int.ModEq.eq (show a ≡ b [ZMOD 3] from (Int.modEq_iff_dvd.2 h).symm)]
  f_odd a := by
    have h := f_pair (j := 0 - a) (k := a) (by omega)
    linear_combination h
  f_blank a h0 h1 := by
    obtain rfl : a = 0 := le_antisymm h1 h0
    rfl
  f_least s h := by
    have h0 := h 0
    rw [zero_add] at h0
    unfold f at h0
    split_ifs at h0 <;> first | omega | norm_num at h0
  z0 a _ := rfl
  identity r hr0 hr i j k h _ _ _ _ _ _ _ _ _ := by
    refine sum_eq_zero fun s hs => ?_
    have hs' : s ≤ r := by have := mem_range.1 hs; omega
    have h1 := term_zero r s hr0 hr hs' i j k h
    have h2 := term_zero r s hr0 hr hs' j i k (by omega)
    have h3 := term_zero r s hr0 hr hs' k i j (by omega)
    rw [h1, h2, h3, add_zero, add_zero]
  early r _ _ i hi _ _ := by
    unfold W
    split_ifs <;> first | rfl | omega
  lag0 r hr0 _ := by
    unfold W
    split_ifs <;> first | rfl | omega
  period r hr0 hr a h0 h1 _ := by
    unfold W
    split_ifs <;> first | rfl | omega
  test := ⟨0, le_rfl, by norm_num, by norm_num, by norm_num, by norm_num [W],
    Or.inr ⟨rfl, by norm_num [W]⟩⟩

/-- The layer at grade three is nonzero. -/
example : W 3 15 ≠ 0 := by norm_num [W]

end Witness

end SkewExistenceAyb.AfterChange
