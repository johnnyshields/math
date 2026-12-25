/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Top.LaterInduction

/-!
# Instances of the two lists

The hypotheses of `TopLists` are satisfiable with a nonzero profile: with `q ≠ p`
(`N = 21`, `p = d = 3`, `q = 6`, `H = 0`) and with `q = p`, `d < p`
(`N = 42`, `p = q = 6`, `d = 3`, `H = 0`).
-/

namespace SkewExistenceAyb.Top

open Function

private def G0 (i : ℤ) : ℚ := if i % 3 = 1 then 1 else if i % 3 = 2 then -1 else 0

private def x0 (u : ℕ) (i : ℤ) : ℚ :=
  if u = 0 then (if i = 6 ∨ i = 9 then 1 else if i = 12 ∨ i = 15 then -1 else 0) else 0

private def y0 (v : ℕ) (i : ℤ) : ℚ := if v = 0 ∧ 0 ≤ i ∧ i ≤ 21 then -G0 i else 0

private theorem G0_per (i m : ℤ) (h : (3 : ℤ) ∣ m) : G0 (i + m) = G0 i := by
  unfold G0
  rw [Int.add_emod, Int.emod_eq_zero_of_dvd h, add_zero, Int.emod_emod]

private theorem G0_neg (i : ℤ) : G0 (-i) = -G0 i := by
  have h1 : (-i) % 3 = (3 - i % 3) % 3 := by omega
  have h2 : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  unfold G0
  rw [h1]
  rcases h2 with h | h | h <;> rw [h] <;> norm_num

private theorem x0_odd (u : ℕ) (i : ℤ) : x0 u (21 - u - i) = -x0 u i := by
  unfold x0
  split_ifs <;> first | omega | norm_num

private theorem y0_odd (v : ℕ) (i : ℤ) : y0 v (21 + 0 - v - i) = -y0 v i := by
  by_cases hv : v = 0
  swap
  · simp [y0, hv]
  subst hv
  have e : 21 + 0 - ((0 : ℕ) : ℤ) - i = -i + 21 := by push_cast; ring
  rw [e]
  unfold y0
  by_cases h : 0 ≤ i ∧ i ≤ 21
  · rw [ite_eq_left (show (0 : ℕ) = 0 ∧ 0 ≤ -i + 21 ∧ -i + 21 ≤ 21 by omega),
      ite_eq_left (show (0 : ℕ) = 0 ∧ 0 ≤ i ∧ i ≤ 21 by omega), G0_per _ _ (by norm_num), G0_neg]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), neg_zero]

/-- The two lists with a profile of least period `3` and a later first site. -/
theorem topLists_instance : TopLists 21 3 3 0 6 G0 x0 y0 where
  d_pos := by norm_num
  d_dvd := dvd_rfl
  p_pos := by norm_num
  p_dvd_N := by norm_num
  p_dvd_q := by norm_num
  p_le_q := by norm_num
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
  x_odd := x0_odd
  y_odd := y0_odd
  x_supp u i h := by
    unfold x0 at h
    split_ifs at h with h1 h2 h3 <;> first | exact absurd rfl h | omega
  y_supp v i h := by
    unfold y0 at h
    split_ifs at h with h1
    · obtain ⟨rfl, h2, h3⟩ := h1
      have : i ≠ 0 := fun e => h (by rw [e]; rfl)
      have : i ≠ 21 := fun e => h (by rw [e]; rfl)
      omega
    · exact absurd rfl h
  x_zero i h := by
    unfold x0 at h
    split_ifs at h with h1 h2 h3 <;> first | exact absurd rfl h | omega
  x_zero_lag := by norm_num [x0]
  x_zero_gen := by
    refine le_antisymm ((AddSubgroup.closure_le _).2 fun i hi => ?_) ?_
    · rw [mem_support] at hi
      refine Int.mem_zmultiples_iff.2 ?_
      unfold x0 at hi
      split_ifs at hi with h1 h2 h3 <;> first | exact absurd rfl hi | omega
    · rw [AddSubgroup.zmultiples_le]
      have h9 : (9 : ℤ) ∈ AddSubgroup.closure (support (x0 0)) :=
        AddSubgroup.subset_closure (by norm_num [x0])
      have h6 : (6 : ℤ) ∈ AddSubgroup.closure (support (x0 0)) :=
        AddSubgroup.subset_closure (by norm_num [x0])
      exact sub_mem h9 h6
  interior := ⟨9, by norm_num, by norm_num, by norm_num [x0]⟩
  x_norm u hu _ := by
    unfold x0
    rw [ite_eq_right hu.ne']
  y_zero i h0 h1 _ := by
    unfold y0
    rw [ite_eq_left (show (0 : ℕ) = 0 ∧ 0 ≤ i ∧ i ≤ 21 by omega)]
  full_sum r _ a j k ha _ hj _ hk _ hs := by
    refine Finset.sum_eq_zero fun u hu => ?_
    have hur : u ≤ r := by
      have := Finset.mem_range.1 hu
      omega
    have key : ∀ c t s : ℤ, 0 ≤ t → 0 ≤ s → c + t + s = 21 + 0 - r →
        x0 u c * (y0 (r - u) t - y0 (r - u) (t + c + u)) = 0 := by
      intro c t s ht hs0 e
      by_cases hu0 : u = 0
      swap
      · simp [x0, hu0]
      subst hu0
      by_cases hr : r = 0
      swap
      · simp [y0, hr]
      subst hr
      by_cases hc : x0 0 c = 0
      · rw [hc, zero_mul]
      have h3 : (3 : ℤ) ∣ c ∧ 6 ≤ c := by
        unfold x0 at hc
        split_ifs at hc with h1 h2 h3 <;> first | exact absurd rfl hc | omega
      refine mul_eq_zero_of_right _ ?_
      unfold y0
      rw [ite_eq_left (show (0 - 0 : ℕ) = 0 ∧ 0 ≤ t ∧ t ≤ 21 by omega),
        ite_eq_left (show (0 - 0 : ℕ) = 0 ∧ 0 ≤ t + c + ((0 : ℕ) : ℤ) ∧
          t + c + ((0 : ℕ) : ℤ) ≤ 21 by omega),
        Nat.cast_zero, add_zero, G0_per _ _ h3.1, sub_self]
    rw [key a j k hj hk hs, key j k a hk ha (by omega), key k a j ha hj (by omega), add_zero,
      add_zero]
  prefix_rows h := absurd h (by norm_num)

private def x1 (u : ℕ) (i : ℤ) : ℚ :=
  if u = 0 then (if i = 6 ∨ i = 12 then 1 else if i = 30 ∨ i = 36 then -1 else 0) else 0

private def y1 (v : ℕ) (i : ℤ) : ℚ := if v = 0 ∧ 0 ≤ i ∧ i ≤ 42 then -G0 i else 0

private theorem x1_odd (u : ℕ) (i : ℤ) : x1 u (42 - u - i) = -x1 u i := by
  unfold x1
  split_ifs <;> first | omega | norm_num

private theorem y1_odd (v : ℕ) (i : ℤ) : y1 v (42 + 0 - v - i) = -y1 v i := by
  by_cases hv : v = 0
  swap
  · simp [y1, hv]
  subst hv
  have e : 42 + 0 - ((0 : ℕ) : ℤ) - i = -i + 42 := by push_cast; ring
  rw [e]
  unfold y1
  by_cases h : 0 ≤ i ∧ i ≤ 42
  · rw [ite_eq_left (show (0 : ℕ) = 0 ∧ 0 ≤ -i + 42 ∧ -i + 42 ≤ 42 by omega),
      ite_eq_left (show (0 : ℕ) = 0 ∧ 0 ≤ i ∧ i ≤ 42 by omega), G0_per _ _ (by norm_num), G0_neg]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), neg_zero]

/-- The two lists with the first site at the divisor and a profile of period below it. -/
theorem topLists_instance_anchor : TopLists 42 6 3 0 6 G0 x1 y1 where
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
  x_odd := x1_odd
  y_odd := y1_odd
  x_supp u i h := by
    unfold x1 at h
    split_ifs at h with h1 h2 h3 <;> first | exact absurd rfl h | omega
  y_supp v i h := by
    unfold y1 at h
    split_ifs at h with h1
    · obtain ⟨rfl, h2, h3⟩ := h1
      have : i ≠ 0 := fun e => h (by rw [e]; rfl)
      have : i ≠ 42 := fun e => h (by rw [e]; rfl)
      omega
    · exact absurd rfl h
  x_zero i h := by
    unfold x1 at h
    split_ifs at h with h1 h2 h3 <;> first | exact absurd rfl h | omega
  x_zero_lag := by norm_num [x1]
  x_zero_gen := by
    refine le_antisymm ((AddSubgroup.closure_le _).2 fun i hi => ?_) ?_
    · rw [mem_support] at hi
      refine Int.mem_zmultiples_iff.2 ?_
      unfold x1 at hi
      split_ifs at hi with h1 h2 h3 <;> first | exact absurd rfl hi | omega
    · rw [AddSubgroup.zmultiples_le]
      have h12 : (12 : ℤ) ∈ AddSubgroup.closure (support (x1 0)) :=
        AddSubgroup.subset_closure (by norm_num [x1])
      have h6 : (6 : ℤ) ∈ AddSubgroup.closure (support (x1 0)) :=
        AddSubgroup.subset_closure (by norm_num [x1])
      exact sub_mem h12 h6
  interior := ⟨12, by norm_num, by norm_num, by norm_num [x1]⟩
  x_norm u hu _ := by
    unfold x1
    rw [ite_eq_right hu.ne']
  y_zero i h0 h1 _ := by
    unfold y1
    rw [ite_eq_left (show (0 : ℕ) = 0 ∧ 0 ≤ i ∧ i ≤ 42 by omega)]
  full_sum r _ a j k ha _ hj _ hk _ hs := by
    refine Finset.sum_eq_zero fun u hu => ?_
    have hur : u ≤ r := by
      have := Finset.mem_range.1 hu
      omega
    have key : ∀ c t s : ℤ, 0 ≤ t → 0 ≤ s → c + t + s = 42 + 0 - r →
        x1 u c * (y1 (r - u) t - y1 (r - u) (t + c + u)) = 0 := by
      intro c t s ht hs0 e
      by_cases hu0 : u = 0
      swap
      · simp [x1, hu0]
      subst hu0
      by_cases hr : r = 0
      swap
      · simp [y1, hr]
      subst hr
      by_cases hc : x1 0 c = 0
      · rw [hc, zero_mul]
      have h3 : (3 : ℤ) ∣ c ∧ 6 ≤ c := by
        unfold x1 at hc
        split_ifs at hc with h1 h2 h3 <;> first | exact absurd rfl hc | omega
      refine mul_eq_zero_of_right _ ?_
      unfold y1
      rw [ite_eq_left (show (0 - 0 : ℕ) = 0 ∧ 0 ≤ t ∧ t ≤ 42 by omega),
        ite_eq_left (show (0 - 0 : ℕ) = 0 ∧ 0 ≤ t + c + ((0 : ℕ) : ℤ) ∧
          t + c + ((0 : ℕ) : ℤ) ≤ 42 by omega),
        Nat.cast_zero, add_zero, G0_per _ _ h3.1, sub_self]
    rw [key a j k hj hk hs, key j k a hk ha (by omega), key k a j ha hj (by omega), add_zero,
      add_zero]
  prefix_rows _ c hc _ u l hl hlc := by
    unfold x1
    split_ifs with h1 h2 h3 <;> first | rfl | omega

end SkewExistenceAyb.Top
