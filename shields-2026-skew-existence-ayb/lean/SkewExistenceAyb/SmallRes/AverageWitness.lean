/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.SmallRes.HomogeneousAverage
import SkewExistenceAyb.Top.Instance

/-!
# The hypotheses of the completed averages are satisfiable

For `eq:homogeneous-average` at `q = p`: two lists with `N = 63`, `p = 9`, profile period `3`, and
a nonzero exterior pair at `a = N - p - 3 = 51` of cost `6` (and a principal pair of cost
`3`, which the vanishing of the rows below the principal square requires), so that a total `7 > c
= 3` is in the
range of `homogeneous_average_zero_all` which needs the mirrors.  Only the grade-0 opposite list is
nonzero.
-/

namespace SkewExistenceAyb.SmallRes

open Function Finset SkewExistenceAyb.Top SkewExistenceAyb.FullDiagonal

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

private def x1 (u : ℕ) (i : ℤ) : ℚ :=
  if u = 0 then (if i = 9 ∨ i = 18 then 1 else if i = 45 ∨ i = 54 then -1 else 0)
  else if u = 6 then (if i = 6 ∨ i = 12 then -1 else if i = 45 ∨ i = 51 then 1 else 0)
  else if u = 3 then (if i = 12 then 1 else if i = 48 then -1 else 0) else 0

private def y1 (v : ℕ) (i : ℤ) : ℚ := if v = 0 ∧ 0 ≤ i ∧ i ≤ 63 then -G0 i else 0

private theorem x1_odd (u : ℕ) (i : ℤ) : x1 u (63 - u - i) = -x1 u i := by
  unfold x1
  split_ifs <;> first | omega | norm_num

private theorem y1_odd (v : ℕ) (i : ℤ) : y1 v (63 + 0 - v - i) = -y1 v i := by
  by_cases hv : v = 0
  swap
  · simp [y1, hv]
  subst hv
  have e : 63 + 0 - ((0 : ℕ) : ℤ) - i = -i + 63 := by push_cast; ring
  rw [e]
  unfold y1
  by_cases h : 0 ≤ i ∧ i ≤ 63
  · rw [ite_eq_left (show (0 : ℕ) = 0 ∧ 0 ≤ -i + 63 ∧ -i + 63 ≤ 63 by omega),
      ite_eq_left (show (0 : ℕ) = 0 ∧ 0 ≤ i ∧ i ≤ 63 by omega), G0_per _ _ (by norm_num), G0_neg]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), neg_zero]

private theorem x1_ne (u : ℕ) (i : ℤ) (h : x1 u i ≠ 0) :
    u = 0 ∧ (i = 9 ∨ i = 18 ∨ i = 45 ∨ i = 54) ∨
      u = 6 ∧ (i = 6 ∨ i = 12 ∨ i = 45 ∨ i = 51) ∨ u = 3 ∧ (i = 12 ∨ i = 48) := by
  unfold x1 at h
  split_ifs at h <;> first | exact absurd rfl h | omega

/-- The two lists of the witness. -/
private theorem lists1 : TopLists 63 9 3 0 9 G0 x1 y1 where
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
  G_odd i := by rw [zero_sub, G0_neg]
  G_blank i h1 h2 := by
    obtain rfl : i = 0 := by omega
    simp [G0]
  G_least s hs := by
    have h := hs 0
    rw [zero_add] at h
    by_contra c
    have h' : s % 3 = 1 ∨ s % 3 = 2 := by omega
    rcases h' with h' | h' <;> simp [G0, h'] at h
  x_odd := x1_odd
  y_odd := y1_odd
  x_supp u i h := by
    rcases x1_ne u i h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> push_cast <;> omega
  y_supp v i h := by
    unfold y1 at h
    split_ifs at h with hc
    swap
    · exact absurd rfl h
    have h0 : i ≠ 0 := fun e => h (by simp [G0, e])
    have h1 : i ≠ 63 := fun e => h (by rw [e]; norm_num [G0])
    obtain ⟨rfl, hc0, hc1⟩ := hc
    push_cast
    omega
  x_zero i h := by
    rcases x1_ne 0 i h with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · omega
    all_goals exact absurd h (by norm_num)
  x_zero_lag := by norm_num [x1]
  x_zero_gen := by
    refine le_antisymm ((AddSubgroup.closure_le _).2 fun i hi => ?_) ?_
    · have h : x1 0 i ≠ 0 := hi
      rcases x1_ne 0 i h with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact Int.mem_zmultiples_iff.2 (by omega)
      all_goals exact absurd h (by norm_num)
    · rw [AddSubgroup.zmultiples_le]
      exact AddSubgroup.subset_closure (show x1 0 9 ≠ 0 by norm_num [x1])
  interior := ⟨18, by norm_num, by norm_num, by norm_num [x1]⟩
  x_norm u h1 h2 := by
    by_contra h
    rcases x1_ne u 9 h with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  y_zero i h0 h1 _ := by
    unfold y1
    rw [ite_eq_left ⟨rfl, h0, h1⟩]
  full_sum r _ a j k ha _ hj _ hk _ hs := by
    have key : ∀ (u : ℕ) (b c : ℤ), 0 ≤ b → 0 ≤ c → b + c + u ≤ 63 → u ≤ r →
        x1 u b * (y1 (r - u) c - y1 (r - u) (c + b + u)) = 0 := by
      intro u b c hb hc hbc hu
      by_cases hx : x1 u b = 0
      · rw [hx, zero_mul]
      by_cases hr : r - u = 0
      swap
      · simp [y1, hr]
      have h3 : (3 : ℤ) ∣ b + u := by
        rcases x1_ne u b hx with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> push_cast <;> omega
      have e : y1 (r - u) (c + b + u) = y1 (r - u) c := by
        unfold y1
        rw [ite_eq_left ⟨hr, by omega, by omega⟩, ite_eq_left ⟨hr, hc, by omega⟩, add_assoc,
          G0_per _ _ h3]
      rw [e, sub_self, mul_zero]
    refine sum_eq_zero fun u hu => ?_
    rw [mem_range] at hu
    rw [key u a j ha hj (by omega) (by omega), key u j k hj hk (by omega) (by omega),
      key u k a hk ha (by omega) (by omega), add_zero, add_zero]
  prefix_rows _ c hc h u l hl hlc := by
    by_cases h3 : 3 ≤ c
    · exact absurd (h 3 12 (by norm_num) h3 (by norm_num) (by norm_num)) (by norm_num [x1])
    by_contra hx
    rcases x1_ne _ _ hx with ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨-, h'⟩ <;> omega

/-- **The new range of `homogeneous_average_zero_all` occurs**: the measured data with `E = 3` and
`v = 1`, with a nonzero pair at `a = 51 = N - p - 3` of cost `6 < r = 7`. -/
theorem average_witness :
    ∃ (x y : ℕ → ℤ → ℚ) (G : ℤ → ℚ), Meas 63 9 3 0 G x y 1 ∧ x 6 (63 - 9 - 3) ≠ 0 := by
  refine ⟨x1, y1, G0, ?_, by norm_num [x1]⟩
  have hcount : ∀ e ∈ countedExponents x1 63 9 9, (3 : ℤ) ∣ e := by
    rintro e ⟨u, b, hu, -, hx, -, he⟩
    rcases x1_ne u b hx with ⟨h, -⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩
    · omega
    all_goals rcases he with rfl | rfl <;> push_cast <;> omega
  obtain ⟨TE, all⟩ := lists1.measured_transfers rfl (E := 3) (by norm_num) dvd_rfl (by norm_num)
    (by norm_num) hcount
  exact
    { top := TE
      lt := by norm_num
      transfers := all
      vanish := fun u h1 h2 => by omega
      v_pos := by norm_num
      v_lt := by norm_num }

/-- `homogeneous_average_zero_all` at the witness, in the new range `r > N - p - a`. -/
example : ∃ (x y : ℕ → ℤ → ℚ), x 6 51 ≠ 0 ∧
    ∑ w ∈ range 7, x w 51 * (cyc y 9 (7 - w) 0 - cyc y 9 (7 - w) (0 + 51 + w)) = 0 := by
  obtain ⟨x, y, G, M, hx⟩ := average_witness
  refine ⟨x, y, hx, ?_⟩
  exact homogeneous_average_zero_all M (by norm_num) (a := 51) (by norm_num) (by norm_num)
    (by norm_num) (r := 7) (by norm_num) (by norm_num) (j := 0) (dvd_zero _)

/-- The hypotheses of `homogeneous_average_q_ne_p_reflected` are satisfiable. -/
example := homogeneous_average_q_ne_p_reflected Top.topLists_instance (by norm_num)

end SkewExistenceAyb.SmallRes
