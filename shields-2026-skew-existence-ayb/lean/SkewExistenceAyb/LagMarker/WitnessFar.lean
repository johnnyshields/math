/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.LagMarker.Continuation

/-!
# An instance with a nontrivial substitution and a far border

A word of span `6` and its turn, with `D = 2`, `ω = 0`, `s = δ = 1` and the substitution
`z ↦ z + z³`, satisfies every hypothesis of `lag_marker_tests_subst`, `lag_marker_unions_subst`,
`lag_marker_continuation` and `lag_polynomial_union`.  The far border at `y = 3` is in range.
-/

namespace SkewExistenceAyb.LagMarker.WitnessFar

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.Coefficient
  SkewExistenceAyb.LagMarker SkewExistenceAyb.Caps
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

private def xM' (k : ℕ) : ℤ := if k = 0 ∨ k = 4 then 0 else 1

private def yM' (k : ℕ) : ℤ := if k = 4 ∨ k = 6 then 0 else 1

private theorem closedM : ClosedWord 6 xM' yM' := by
  refine ⟨by norm_num, by decide, by decide, fun k h1 h2 => ?_, fun k hk => ?_, ?_⟩
  · interval_cases k <;> decide
  · interval_cases k <;> decide
  · decide

/-- The pair of span `6` with `D = 2`, `ω = 0`: the lag, the extreme and the row `3`. -/
theorem marker_data : ∃ (F : Diagram) (h : Coequal F (rotate F) 6),
    (∀ i < 2, uA h.left i = uA h.right i) ∧ uA h.left 2 ≠ uA h.right 2 ∧
    ent h.xM 2 (6 - 2) ≠ 0 ∧ (∀ a < 6 - 2, ent h.xM 2 a = 0) ∧
    ∀ a ≤ 6, ent h.xM 3 a = 0 := by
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
  exact ⟨F, h, low, ne, input, zero, r3⟩

/-- The transverse entry `[X]_{2,1}` vanishes on the instance: the two fragments have span `2`. -/
private theorem transverse_entry_zero {F : Diagram} (h : Coequal F (rotate F) 6)
    (low : ∀ i < 2, uA h.left i = uA h.right i) (ne : uA h.left 2 ≠ uA h.right 2)
    (input : ent h.xM 2 (6 - 2) ≠ 0)
    (last : ∀ a < 6 - 2, ent h.xM 2 a = 0) : ent h.xM 2 5 = 0 := by
  obtain ⟨-, P, Z, hP, hZ, sP, sZ, schur, amp⟩ := lag_caps h (D := 2) (m := 2) two_pos le_rfl
    (by omega) low ne (fun i j a b => by omega) input last
  have one : uA hP 1 = uA hZ 1 := by
    by_contra c
    have low1 : ∀ i < 1, uA hP i = uA hZ i := fun i hi => by
      obtain rfl : i = 0 := by omega
      rw [uA_zero, uA_zero]
    have nt : ¬ IsTranslate P Z := fun ht => c (congrFun
      (uA_congr hP hZ (sP.trans sZ.symm) fun k hk => words_of_isTranslate hP ht hk) 1)
    have := eq_half hP hZ schur nt one_pos low1 c
    omega
  have c1 : coeff 1 (uS hZ * (uS hP)⁻¹) = 0 := by
    have dvd : (PowerSeries.X : PowerSeries HField) ^ 2 ∣ uS hZ - uS hP := by
      refine PowerSeries.X_pow_dvd_iff.2 fun k hk => ?_
      rw [map_sub, sub_eq_zero, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · rw [uA_zero, uA_zero]
      · exact one.symm
    have e : uS hZ * (uS hP)⁻¹ = 1 + (uS hZ - uS hP) * (uS hP)⁻¹ := by
      rw [sub_mul, PowerSeries.mul_inv_cancel _ (constantCoeff_uS hP)]
      ring
    rw [e, map_add, PowerSeries.coeff_one, ite_eq_right (by omega), zero_add]
    exact PowerSeries.X_pow_dvd_iff.1 (dvd.mul_right _) 1 (by omega)
  have := amp 1 (by omega)
  rwa [c1, mul_zero] at this

/-- Every hypothesis of the lag marker holds with `z ↦ z + z³` and a far border in range, and the
rows, unions, continuation and `eq:lag-polynomial` follow. -/
theorem conclusion : ∃ (F : Diagram) (h : Coequal F (rotate F) 6) (φ : PowerSeries HField),
    coeff 3 φ = 1 ∧ (∀ a ≤ 6, ent h.xM 3 a = 0) ∧
      labels F 2 0 ∪ labels (rotate F) 2 0 = labels F 0 0 ∧
      (∃ (e : ℕ) (W : Diagram) (hW : IsConnectedSkew W), 3 ≤ e ∧
        ∀ k ≤ 1, uA hW k = uA h.left k) ∧
      ∃ (e : ℕ) (W : Diagram) (hW : IsConnectedSkew W), span W = e - 2 + 1 ∧
        ∀ j ≤ 1, coeff (2 + j) (uS h.right * (uS h.left)⁻¹)
          = coeff 2 (uS h.right * (uS h.left)⁻¹) * coeff j (uS hW * (uS h.left)⁻¹) := by
  obtain ⟨F, h, low, ne, input, last, row⟩ := marker_data
  have t25 := transverse_entry_zero h low ne input last
  set φ : PowerSeries HField := PowerSeries.X + PowerSeries.X ^ 3 with hφ
  have c : ∀ t, coeff t φ = (if t = 1 then 1 else 0) + if t = 3 then 1 else 0 := fun t => by
    rw [hφ, map_add, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  have p0 : PowerSeries.constantCoeff φ = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, c]
    norm_num
  have p1 : coeff 1 φ = 1 := by rw [c]; norm_num
  have p2 : coeff 2 φ = 0 := by rw [c]; norm_num
  have flat : ∀ t, 2 ≤ t → t ≤ 1 + 1 → coeff t φ = 0 := fun t a b => by
    obtain rfl : t = 2 := by omega
    exact p2
  have rows : ∀ i ≤ 1, ∀ a, substXY φ (ent h.xM) (2 + i) a
      = ∑ q ∈ range (a + 1), powC φ a q * ent h.xM (2 + i) q := fun i hi a =>
    substXY_row_flat h two_pos one_pos hi low p0 p1 flat a
  have vis : ∀ i j, 2 < i → i ≤ 2 + max 0 1 → i ≤ j → j ≤ 6 →
      substXY φ (ent h.xM) i (6 - j) = 0 := fun i j a b _ _ => by
    obtain rfl : i = 2 + 1 := by omega
    rw [rows 1 le_rfl]
    refine sum_eq_zero fun q hq => ?_
    have := mem_range.mp hq
    rw [row q (by omega), mul_zero]
  have low0 : ∀ a ≤ 4, substXY φ (ent h.xM) 2 a = powC φ a a * ent h.xM 2 a := fun a ha => by
    rw [show (2 : ℕ) = 2 + 0 from rfl, rows 0 (by omega), sum_range_succ, sum_eq_zero, zero_add]
    intro q hq
    have := mem_range.mp hq
    rw [show ent h.xM (2 + 0) q = 0 from last q (by omega), mul_zero]
  have inp : substXY φ (ent h.xM) 2 (6 - (2 + 0)) ≠ 0 := by
    rw [low0 _ (by omega), powC_self p0 p1, one_mul]
    exact input
  have lst : ∀ a < 6 - (2 + 0), substXY φ (ent h.xM) 2 a = 0 := fun a ha => by
    rw [low0 a (by omega), last a ha, mul_zero]
  have zero : ∀ p ≤ 5, ∀ q ≤ 1, ent h.xM p q = 0 := by
    intro p hp q hq
    have under : ∀ a ≤ 6, ∀ r < 2, ent h.xM r a = 0 := fun a ha r hr =>
      rows_below_lag h two_pos low hr (by omega) a ha
    rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl
    · exact ent_column_zero h p
    · rw [h.ent_skew, under p (by omega) 1 (by omega), neg_zero]
  have far : ∀ y, 2 + 0 < y → y ≤ 2 + 1 → y + (2 + 0) ≤ 6 →
      substXY φ (ent h.xM) (y + 2) (6 - (y + (2 + 0))) = 0 := fun y a b _ => by
    obtain rfl : y = 3 := by omega
    unfold substXY
    refine sum_eq_zero fun p hp => sum_eq_zero fun q hq => ?_
    have := mem_range.mp hp
    have := mem_range.mp hq
    rw [zero p (by omega) q (by omega), mul_zero]
  have vert : ∀ j, 0 < j → j ≤ 1 → substXY φ (ent h.xM) (2 + j) (6 - (2 + 0)) = 0 :=
    fun j j0 j1 => by
      obtain rfl : j = 1 := by omega
      rw [rows 1 le_rfl]
      refine sum_eq_zero fun q hq => ?_
      have := mem_range.mp hq
      rw [row q (by omega), mul_zero]
  have trans : ∀ j, 0 < j → j ≤ 1 → substXY φ (ent h.xM) 2 (6 - (2 + 0) + j) = 0 :=
    fun j j0 j1 => by
      obtain rfl : j = 1 := by omega
      rw [transverse_entry h (D := 2) (m := 2 + 0) two_pos (by omega) one_pos low last p0 p1
        (fun t a b => by omega), p2, mul_zero, zero_mul, add_zero]
      exact t25
  have r := lag_marker_tests_subst h (D := 2) (J₀ := 0) (s := 1) two_pos two_pos one_lt_two low
    ne p0 p1 vis inp lst far vert trans
  have u := lag_marker_unions_subst h (D := 2) (J₀ := 0) (s := 1) two_pos (Nat.zero_le _)
    one_lt_two low ne p0 p1 (fun i j a b => vis i j a (by omega)) inp lst far vert trans
  obtain ⟨e, W, hW, he, -, -, -, -, inputs, -⟩ := lag_marker_continuation h (D := 2) (s := 1)
    (J₀ := 0) two_pos two_pos one_lt_two low ne p0 p1 vis inp lst far vert trans
  obtain ⟨e', W', hW', -, -, -, sW', -, -, -, -, -, eq⟩ := lag_polynomial_union h (D := 2)
    (J₀ := 0) (δ := 1) two_pos two_pos one_lt_two low ne p0 p1 vis inp lst
    (fun y a b d => far y a (by omega) d)
  exact ⟨F, h, φ, by rw [c]; norm_num, (r.2 1 one_pos le_rfl).2.1, u.1,
    ⟨e, W, hW, by omega, fun k hk => (inputs k hk).1⟩,
    ⟨e', W', hW', sW', fun j hj => (eq j hj).1⟩⟩

end SkewExistenceAyb.LagMarker.WitnessFar
