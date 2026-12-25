/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FullDiagonal.FullPeriod
import SkewExistenceAyb.Top.Instance

/-!
# A witness for the first site at the divisor

Lists satisfying the hypotheses of `full_period_anchor`
(`shields-2026-skew-existence-ayb.tex`, `subsec:all-earlier`): `TopLists` with `q = p` and a nonzero
principal carrier pair of cost `3 < p = 6`.  Only the grade-0 opposite list is nonzero.
-/

namespace SkewExistenceAyb.FullDiagonal

open Function Finset SkewExistenceAyb.Top

private def G0 (i : ℤ) : ℚ := if i % 3 = 1 then 1 else if i % 3 = 2 then -1 else 0

private theorem G0_per (i m : ℤ) (h : (3 : ℤ) ∣ m) : G0 (i + m) = G0 i := by
  unfold G0
  rw [Int.add_emod, Int.emod_eq_zero_of_dvd h, add_zero, Int.emod_emod]

private theorem G0_neg (i : ℤ) : G0 (-i) = -G0 i := by
  have h1 : (-i) % 3 = (3 - i % 3) % 3 := by omega
  have h2 : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  unfold G0
  rw [h1]
  rcases h2 with h | h | h <;> rw [h] <;> norm_num

private def x2 (u : ℕ) (i : ℤ) : ℚ :=
  if u = 0 then (if i = 6 ∨ i = 12 then 1 else if i = 30 ∨ i = 36 then -1 else 0)
  else if u = 3 then (if i = 9 then 1 else if i = 30 then -1 else 0) else 0

private def y2 (v : ℕ) (i : ℤ) : ℚ := if v = 0 ∧ 0 ≤ i ∧ i ≤ 42 then -G0 i else 0

private theorem x2_odd (u : ℕ) (i : ℤ) : x2 u (42 - u - i) = -x2 u i := by
  unfold x2
  split_ifs <;> first | omega | norm_num

private theorem y2_odd (v : ℕ) (i : ℤ) : y2 v (42 + 0 - v - i) = -y2 v i := by
  by_cases hv : v = 0
  swap
  · simp [y2, hv]
  subst hv
  have e : 42 + 0 - ((0 : ℕ) : ℤ) - i = -i + 42 := by push_cast; ring
  rw [e]
  unfold y2
  by_cases h : 0 ≤ i ∧ i ≤ 42
  · rw [ite_eq_left (show (0 : ℕ) = 0 ∧ 0 ≤ -i + 42 ∧ -i + 42 ≤ 42 by omega),
      ite_eq_left (show (0 : ℕ) = 0 ∧ 0 ≤ i ∧ i ≤ 42 by omega), G0_per _ _ (by norm_num), G0_neg]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), neg_zero]

/-- Two lists with the first site at the divisor, a profile of period below it and a nonzero
principal carrier pair below `p`. -/
theorem topLists_instance_principal : TopLists 42 6 3 0 6 G0 x2 y2 where
  d_pos := by norm_num
  d_dvd := by norm_num
  p_pos := by norm_num
  p_dvd_N := by norm_num
  p_dvd_q := dvd_rfl
  p_le_q := le_rfl
  room := by norm_num
  H_nonneg := le_rfl
  H_lt := by norm_num
  G_periodic i := G0_per i 3 dvd_rfl
  G_least s hs := by
    have h := hs 0
    rw [zero_add] at h
    by_contra c
    have h' : s % 3 = 1 ∨ s % 3 = 2 := by omega
    rcases h' with h' | h' <;> simp [G0, h'] at h
  G_odd i := by rw [zero_sub, G0_neg]
  G_blank i h0 h1 := by
    obtain rfl : i = 0 := by omega
    rfl
  x_odd := x2_odd
  y_odd := y2_odd
  x_supp u i h := by
    unfold x2 at h
    split_ifs at h <;> first | exact absurd rfl h | omega
  y_supp v i h := by
    unfold y2 at h
    split_ifs at h with h1
    · obtain ⟨rfl, h2, h3⟩ := h1
      have : i ≠ 0 := fun e => h (by rw [e]; rfl)
      have : i ≠ 42 := fun e => h (by rw [e]; rfl)
      omega
    · exact absurd rfl h
  x_zero i h := by
    unfold x2 at h
    split_ifs at h <;> first | exact absurd rfl h | omega
  x_zero_lag := by norm_num [x2]
  x_zero_gen := by
    refine le_antisymm ((AddSubgroup.closure_le _).2 fun i hi => ?_) ?_
    · rw [mem_support] at hi
      refine Int.mem_zmultiples_iff.2 ?_
      unfold x2 at hi
      split_ifs at hi <;> first | exact absurd rfl hi | omega
    · rw [AddSubgroup.zmultiples_le]
      have h12 : (12 : ℤ) ∈ AddSubgroup.closure (support (x2 0)) :=
        AddSubgroup.subset_closure (by norm_num [x2])
      have h6 : (6 : ℤ) ∈ AddSubgroup.closure (support (x2 0)) :=
        AddSubgroup.subset_closure (by norm_num [x2])
      exact sub_mem h12 h6
  interior := ⟨12, by norm_num, by norm_num, by norm_num [x2]⟩
  x_norm u hu _ := by
    unfold x2
    split_ifs <;> first | rfl | omega
  y_zero i h0 h1 _ := by
    unfold y2
    rw [ite_eq_left (show (0 : ℕ) = 0 ∧ 0 ≤ i ∧ i ≤ 42 by omega)]
  full_sum r _ a j k ha _ hj _ hk _ hs := by
    refine Finset.sum_eq_zero fun u hu => ?_
    have hur : u ≤ r := by
      have := Finset.mem_range.1 hu
      omega
    have key : ∀ c t s : ℤ, 0 ≤ t → 0 ≤ s → c + t + s = 42 + 0 - r →
        x2 u c * (y2 (r - u) t - y2 (r - u) (t + c + u)) = 0 := by
      intro c t s ht hs0 e
      by_cases hr : r = u
      swap
      · have : r - u ≠ 0 := by omega
        simp [y2, this]
      by_cases hc : x2 u c = 0
      · rw [hc, zero_mul]
      have h3 : (3 : ℤ) ∣ c + u ∧ 0 ≤ c ∧ 0 ≤ c + u := by
        unfold x2 at hc
        split_ifs at hc <;> first | exact absurd rfl hc | omega
      refine mul_eq_zero_of_right _ ?_
      unfold y2
      rw [ite_eq_left (show r - u = 0 ∧ 0 ≤ t ∧ t ≤ 42 by omega),
        ite_eq_left (show r - u = 0 ∧ 0 ≤ t + c + (u : ℤ) ∧ t + c + (u : ℤ) ≤ 42 by omega),
        add_assoc, G0_per _ _ h3.1, sub_self]
    rw [key a j k hj hk hs, key j k a hk ha (by omega), key k a j ha hj (by omega), add_zero,
      add_zero]
  prefix_rows _ c hc h u l hl hlc := by
    by_cases h3 : 3 ≤ c
    · exact absurd (h 3 9 (by norm_num) h3 (by norm_num) (by norm_num)) (by norm_num [x2])
    unfold x2
    split_ifs <;> first | rfl | omega

/-- The hypotheses of `full_period_anchor` are consistent. -/
example : ∃ E : ℤ, 0 < E ∧ E ∣ (6 : ℤ) := by
  obtain ⟨E, h0, -, -, h1, -⟩ := full_period_anchor topLists_instance_principal rfl
    (fun h => absurd (h.2 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [x2]))
  exact ⟨E, h0, h1⟩

end SkewExistenceAyb.FullDiagonal
