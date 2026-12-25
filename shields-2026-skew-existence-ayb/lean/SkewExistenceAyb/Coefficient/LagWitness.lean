/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Coefficient.LagTests

/-!
# Instances of the lag results

The hypotheses of `lem:lag-corner` and of `lem:lag-marker` in
`shields-2026-skew-existence-ayb.tex` hold on literal pairs of connected words: each pair is a
diagram and its turn.  For the corner the rows `(D, m]` are nonempty (`D = 2`, `m = 3`, span 7);
for the marker the row lies beyond the input of the row `D` (`D = 2`, `J₀ = 0`, `δ = 1`, span 6).
-/

namespace SkewExistenceAyb.Coefficient

open Finset SkewGluing SkewRestorationClock.Words
open PowerSeries (coeff)

private theorem heat_three (u : ℕ → HField) (u0 : u 0 = 1) :
    heat u 1 = hK 1 + u 1 ∧ heat u 2 = hK 2 + hK 1 * u 1 + u 2 ∧
      heat u 3 = hK 3 + hK 2 * u 1 + hK 1 * u 2 + u 3 := by
  have h0 : hK 0 = 1 := by simp [hK]
  have r : ∀ n, heat u n = ∑ y ∈ range (n + 1), hK (n - y) * u y := fun _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [r, sum_range_succ, sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
      u0, h0, mul_one, one_mul]
  · rw [r, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, zero_add,
      Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 from rfl, u0, h0, mul_one, one_mul]
  · rw [r, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero,
      zero_add, Nat.sub_zero, Nat.sub_self, show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl, u0,
      h0, mul_one, one_mul]

private theorem ratio_three {F G : Diagram} (hF : IsConnectedSkew F) (hG : IsConnectedSkew G)
    (u1 : uA hF 1 = -hK 1) (e1 : uA hG 1 = uA hF 1) :
    coeff 3 (uS hG * (uS hF)⁻¹)
      = (uA hG 3 - uA hF 3) + (uA hG 2 - uA hF 2) * hK 1 := by
  have c0 : PowerSeries.constantCoeff (uS hF) = 1 := by
    rw [uS, PowerSeries.constantCoeff_mk, uA_zero]
  have v1 : coeff 1 (uS hF)⁻¹ = hK 1 := by
    rw [PowerSeries.coeff_inv, ite_eq_right one_ne_zero, c0, inv_one, neg_one_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [sum_range_succ, sum_range_succ, sum_range_zero, zero_add,
      ite_eq_right (show ¬ (0, 1 - 0).2 < 1 by norm_num),
      ite_eq_left (show (1, 1 - 1).2 < 1 by norm_num), zero_add]
    change -(coeff 1 (uS hF) * coeff 0 (uS hF)⁻¹) = hK 1
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, c0, inv_one,
      mul_one, uS, PowerSeries.coeff_mk, u1, neg_neg]
  have e : uS hG * (uS hF)⁻¹ = 1 + (uS hG - uS hF) * (uS hF)⁻¹ := by
    rw [sub_mul, PowerSeries.mul_inv_cancel _ (constantCoeff_uS hF)]
    ring
  have d0 : coeff 0 (uS hG - uS hF) = 0 := by simp [uS, uA_zero]
  have d1 : coeff 1 (uS hG - uS hF) = 0 := by simp [uS, e1]
  rw [e, map_add, PowerSeries.coeff_one, ite_eq_right (by norm_num), zero_add,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [sum_range_succ, sum_range_zero, zero_add, d0, d1, zero_mul, Nat.sub_self,
    show 3 - 2 = 1 from rfl, v1]
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, c0, inv_one]
  simp only [uS, map_sub, PowerSeries.coeff_mk]
  ring

private theorem dh_one' (a : ℕ+) : dh a (1 : HField) = 0 := by simpa using dh_algebraMap a 1

private theorem dh_hK_ne (a : ℕ+) {n : ℕ} (h : n ≠ a) : dh a (hK n) = 0 := by
  rw [dh_hK, ite_eq_right h]

private theorem hK_one_ne : (hK 1 : HField) ≠ 0 := by
  intro c
  have := dh_hK_self (1 : ℕ+)
  rw [show hK ((1 : ℕ+) : ℕ) = hK 1 from rfl, c, dh_zero] at this
  exact zero_ne_one this

/-! ## The corner, span 7 -/

private def xC (k : ℕ) : ℤ := if k = 0 ∨ k = 4 then 0 else 1

private def yC (k : ℕ) : ℤ := if k = 5 ∨ k = 7 then 0 else 1

private theorem closedC : ClosedWord 7 xC yC := by
  refine ⟨by norm_num, by decide, by decide, fun k h1 h2 => ?_, fun k hk => ?_, ?_⟩
  · interval_cases k <;> decide
  · interval_cases k <;> decide
  · decide

/-- **The hypotheses of `lem:lag-corner` hold with a nonempty range of rows**: a diagram of span 7
against its turn, with `D = 2` and `m = 3`. -/
theorem lag_corner_instance :
    ∃ (F : Diagram) (N D m : ℕ) (h : Coequal F (rotate F) N),
      0 < D ∧ D < m ∧ m < 2 * D ∧ (∀ i < D, uA h.left i = uA h.right i) ∧
      uA h.left D ≠ uA h.right D ∧
      (∀ i j, D < i → i ≤ m → i ≤ j → j ≤ N → ent h.xM i (N - j) = 0) ∧
      ent h.xM D (N - m) ≠ 0 ∧ ∀ a < N - m, ent h.xM D a = 0 := by
  obtain ⟨F, hF, hN, words, -⟩ := exists_connectedSkew_of_closedWord closedC
  have hG := isConnectedSkew_rotate hF
  have h : Coequal F (rotate F) 7 := ⟨hF, hG, (cellSchur_rotate F).symm, hN⟩
  have hGN : span (rotate F) = 7 := h.span_right
  have xF : ∀ k ≤ 7, wordX F k = xC k := fun k hk => (words k hk).1
  have yF : ∀ k ≤ 7, wordY F k = yC k := fun k hk => (words k hk).2
  have xG : ∀ k ≤ 7, wordX (rotate F) k = yC (7 - k) := fun k hk => by
    rw [wordX_rotate hF (by omega), hN, yF _ (by omega)]
  have yG : ∀ k ≤ 7, wordY (rotate F) k = xC (7 - k) := fun k hk => by
    rw [wordY_rotate hF (by omega), hN, xF _ (by omega)]
  -- the two inputs through `z^3`
  have zF : ∀ k ∉ boundaryY F, uA h.left k = 0 := (isInput_uA h.left).support
  have zG : ∀ k ∉ boundaryY (rotate F), uA h.right k = 0 := (isInput_uA h.right).support
  have tF : ∀ x ≤ 6, xC x = 1 → heat (uA h.left) x = 0 := fun x hx e =>
    (isInput_uA h.left).test x (by
      simp only [boundaryX, mem_filter, mem_range]
      exact ⟨by omega, by rw [xF x (by omega)]; exact e⟩) (by omega)
  have tG : ∀ x ≤ 6, yC (7 - x) = 1 → heat (uA h.right) x = 0 := fun x hx e =>
    (isInput_uA h.right).test x (by
      simp only [boundaryX, mem_filter, mem_range]
      exact ⟨by omega, by rw [xG x (by omega)]; exact e⟩) (by omega)
  obtain ⟨a1, a2, a3⟩ := heat_three (uA h.left) (uA_zero _)
  obtain ⟨b1, b2, b3⟩ := heat_three (uA h.right) (uA_zero _)
  have u1 : uA h.left 1 = -hK 1 := by
    have := tF 1 (by omega) (by decide)
    rw [a1] at this
    exact eq_neg_of_add_eq_zero_right this
  have w1 : uA h.right 1 = -hK 1 := by
    have := tG 1 (by omega) (by decide)
    rw [b1] at this
    exact eq_neg_of_add_eq_zero_right this
  have u2 : uA h.left 2 = hK 1 ^ 2 - hK 2 := by
    have := tF 2 (by omega) (by decide)
    rw [a2, u1] at this
    linear_combination this
  have u3 : uA h.left 3 = -hK 3 + 2 * hK 1 * hK 2 - hK 1 ^ 3 := by
    have := tF 3 (by omega) (by decide)
    rw [a3, u1, u2] at this
    linear_combination this
  have w3 : uA h.right 3 = 0 := zG 3 fun c => by
    simp only [boundaryY, mem_filter, mem_range] at c
    rw [yG 3 (by omega)] at c
    exact absurd c.2 (by decide)
  have w2 : hK 1 * uA h.right 2 = hK 1 * hK 2 - hK 3 := by
    have := tG 3 (by omega) (by decide)
    rw [b3, w1, w3] at this
    linear_combination this
  have low : ∀ i < 2, uA h.left i = uA h.right i := by
    intro i hi
    interval_cases i
    · rw [uA_zero, uA_zero]
    · rw [u1, w1]
  have a0 := hK_one_ne
  have w2' : uA h.right 2 = hK 2 - hK 3 / hK 1 := by
    field_simp
    linear_combination w2
  have Δ2 : uA h.right 2 - uA h.left 2 = hK 2 + hK 2 - hK 3 / hK 1 - hK 1 * hK 1 := by
    rw [w2', u2]
    ring
  have d3 : dh 3 (uA h.right 2 - uA h.left 2) = -(hK 1)⁻¹ := by
    have n1 : dh 3 (hK 1) = 0 := dh_hK_ne _ (by decide)
    have n2 : dh 3 (hK 2) = 0 := dh_hK_ne _ (by decide)
    have s3 : dh 3 (hK 3) = 1 := dh_hK_self (3 : ℕ+)
    rw [Δ2, dh_sub, dh_sub, dh_add, dh_quot _ a0, dh_mul, n1, n2, s3]
    field_simp
    ring
  have ne : uA h.left 2 ≠ uA h.right 2 := fun c => by
    rw [← c, sub_self, dh_zero] at d3
    exact neg_ne_zero.mpr (inv_ne_zero a0) d3.symm
  have above : ∀ a : ℕ+, 3 < (a : ℕ) → dh a (uA h.right 2 - uA h.left 2) = 0 := by
    intro a ha
    have n1 : dh a (hK 1) = 0 := dh_hK_ne _ (by omega)
    have n2 : dh a (hK 2) = 0 := dh_hK_ne _ (by omega)
    have n3 : dh a (hK 3) = 0 := dh_hK_ne _ (by omega)
    rw [Δ2, dh_sub, dh_sub, dh_add, dh_quot _ a0, dh_mul, n1, n2, n3]
    simp
  obtain ⟨zero, slope⟩ := row_of_letters h (D := 2) (m := 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) low above
  have input : ent h.xM 2 (7 - 3) ≠ 0 := by
    rw [← slope 3 rfl, d3]
    exact neg_ne_zero.mpr (inv_ne_zero a0)
  have row3 : coeff 3 (zlog h.right) = coeff 3 (zlog h.left) := by
    have z := zlog_sub h (D := 2) (by norm_num) low 3 (by norm_num)
    rw [ratio_three h.left h.right u1 (by rw [u1, w1]), w3, u3, w2', u2] at z
    refine sub_eq_zero.1 (z.trans ?_)
    rw [mul_eq_zero]
    right
    field_simp
    ring
  refine ⟨F, 7, 2, 3, h, by norm_num, by norm_num, by norm_num, low, ne, fun i j h1 h2 h3 h4 => ?_,
    input, zero⟩
  have : i = 3 := by omega
  subst this
  exact (h.row_eq_zero_iff (by norm_num) (by norm_num)).2 row3 (7 - j) (by omega)

/-! ## The marker, span 6 -/

private def xM' (k : ℕ) : ℤ := if k = 0 ∨ k = 4 then 0 else 1

private def yM' (k : ℕ) : ℤ := if k = 4 ∨ k = 6 then 0 else 1

private theorem closedM : ClosedWord 6 xM' yM' := by
  refine ⟨by norm_num, by decide, by decide, fun k h1 h2 => ?_, fun k hk => ?_, ?_⟩
  · interval_cases k <;> decide
  · interval_cases k <;> decide
  · decide

/-- **The hypotheses of `lem:lag-marker` hold on a row beyond the input**: a diagram of span 6
against its turn, with `D = 2`, `J₀ = 0`, `δ = 1`. -/
theorem lag_marker_instance :
    ∃ (F : Diagram) (N D J₀ δ : ℕ) (h : Coequal F (rotate F) N),
      0 < D ∧ J₀ < δ ∧ δ < D ∧ (∀ i < D, uA h.left i = uA h.right i) ∧
      uA h.left D ≠ uA h.right D ∧
      (∀ y, D + J₀ < y → y ≤ D + δ → y + (D + J₀) ≤ N →
        ent h.xM (y + D) (N - (y + (D + J₀))) = 0) ∧
      (∀ i j, D < i → i ≤ D + δ → i ≤ j → j ≤ N → ent h.xM i (N - j) = 0) ∧
      ent h.xM D (N - (D + J₀)) ≠ 0 ∧ (∀ a < N - (D + J₀), ent h.xM D a = 0) ∧
      ent h.xM (D + δ) (N - (D + J₀)) = 0 := by
  obtain ⟨F, hF, hN, words, -⟩ := exists_connectedSkew_of_closedWord closedM
  have hG := isConnectedSkew_rotate hF
  have h : Coequal F (rotate F) 6 := ⟨hF, hG, (cellSchur_rotate F).symm, hN⟩
  have hGN : span (rotate F) = 6 := h.span_right
  have xF : ∀ k ≤ 6, wordX F k = xM' k := fun k hk => (words k hk).1
  have yF : ∀ k ≤ 6, wordY F k = yM' k := fun k hk => (words k hk).2
  have xG : ∀ k ≤ 6, wordX (rotate F) k = yM' (6 - k) := fun k hk => by
    rw [wordX_rotate hF (by omega), hN, yF _ (by omega)]
  have yG : ∀ k ≤ 6, wordY (rotate F) k = xM' (6 - k) := fun k hk => by
    rw [wordY_rotate hF (by omega), hN, xF _ (by omega)]
  have zG : ∀ k ∉ boundaryY (rotate F), uA h.right k = 0 := (isInput_uA h.right).support
  have tF : ∀ x ≤ 5, xM' x = 1 → heat (uA h.left) x = 0 := fun x hx e =>
    (isInput_uA h.left).test x (by
      simp only [boundaryX, mem_filter, mem_range]
      exact ⟨by omega, by rw [xF x (by omega)]; exact e⟩) (by omega)
  have tG : ∀ x ≤ 5, yM' (6 - x) = 1 → heat (uA h.right) x = 0 := fun x hx e =>
    (isInput_uA h.right).test x (by
      simp only [boundaryX, mem_filter, mem_range]
      exact ⟨by omega, by rw [xG x (by omega)]; exact e⟩) (by omega)
  obtain ⟨a1, a2, a3⟩ := heat_three (uA h.left) (uA_zero _)
  obtain ⟨b1, b2, b3⟩ := heat_three (uA h.right) (uA_zero _)
  have u1 : uA h.left 1 = -hK 1 := by
    have := tF 1 (by omega) (by decide)
    rw [a1] at this
    exact eq_neg_of_add_eq_zero_right this
  have w1 : uA h.right 1 = -hK 1 := by
    have := tG 1 (by omega) (by decide)
    rw [b1] at this
    exact eq_neg_of_add_eq_zero_right this
  have u2 : uA h.left 2 = hK 1 ^ 2 - hK 2 := by
    have := tF 2 (by omega) (by decide)
    rw [a2, u1] at this
    linear_combination this
  have u3 : uA h.left 3 = -hK 3 + 2 * hK 1 * hK 2 - hK 1 ^ 3 := by
    have := tF 3 (by omega) (by decide)
    rw [a3, u1, u2] at this
    linear_combination this
  have w2 : uA h.right 2 = 0 := zG 2 fun c => by
    simp only [boundaryY, mem_filter, mem_range] at c
    rw [yG 2 (by omega)] at c
    exact absurd c.2 (by decide)
  have w3 : uA h.right 3 = hK 1 * hK 2 - hK 3 := by
    have := tG 3 (by omega) (by decide)
    rw [b3, w1, w2] at this
    linear_combination this
  have low : ∀ i < 2, uA h.left i = uA h.right i := by
    intro i hi
    interval_cases i
    · rw [uA_zero, uA_zero]
    · rw [u1, w1]
  have Δ2 : uA h.right 2 - uA h.left 2 = hK 2 - hK 1 * hK 1 := by
    rw [w2, u2]
    ring
  have d2 : dh 2 (uA h.right 2 - uA h.left 2) = 1 := by
    have n1 : dh 2 (hK 1) = 0 := dh_hK_ne _ (by decide)
    have s2 : dh 2 (hK 2) = 1 := dh_hK_self (2 : ℕ+)
    rw [Δ2, dh_sub, dh_mul, n1, s2]
    ring
  have ne : uA h.left 2 ≠ uA h.right 2 := fun c => by
    rw [← c, sub_self, dh_zero] at d2
    exact zero_ne_one d2
  have above : ∀ a : ℕ+, 2 < (a : ℕ) → dh a (uA h.right 2 - uA h.left 2) = 0 := by
    intro a ha
    have n1 : dh a (hK 1) = 0 := dh_hK_ne _ (by omega)
    have n2 : dh a (hK 2) = 0 := dh_hK_ne _ (by omega)
    rw [Δ2, dh_sub, dh_mul, n1, n2]
    ring
  obtain ⟨zero, slope⟩ := row_of_letters h (D := 2) (m := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) low above
  have input : ent h.xM 2 (6 - 2) ≠ 0 := by
    rw [← slope 2 rfl, d2]
    exact one_ne_zero
  have row3 : coeff 3 (zlog h.right) = coeff 3 (zlog h.left) := by
    have z := zlog_sub h (D := 2) (by norm_num) low 3 (by norm_num)
    rw [ratio_three h.left h.right u1 (by rw [u1, w1]), w3, u3, w2, u2] at z
    refine sub_eq_zero.1 (z.trans ?_)
    rw [mul_eq_zero]
    right
    ring
  have r3 := (h.row_eq_zero_iff (i := 3) (by norm_num) (by norm_num)).2 row3
  refine ⟨F, 6, 2, 0, 1, h, by norm_num, by norm_num, by norm_num, low, ne,
    fun y h1 h2 h3 => ?_, fun i j h1 h2 h3 h4 => ?_, input, zero, r3 _ (by norm_num)⟩
  · have : y = 3 := by omega
    subst this
    -- `[X]_{5,1} = -[X]_{1,5}`, a row below the lag
    have e := h.ent_skew 5 1
    change ent h.xM 5 1 = 0
    rw [e, neg_eq_zero]
    exact rows_below_lag h (D := 2) (by norm_num) low (p := 1) (by norm_num) (by norm_num) 5
      (by norm_num)
  · have : i = 3 := by omega
    subst this
    exact r3 (6 - j) (by omega)

end SkewExistenceAyb.Coefficient
