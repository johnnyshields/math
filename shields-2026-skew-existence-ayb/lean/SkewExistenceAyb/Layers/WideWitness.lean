/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Layers.HolderPaper
import SkewExistenceAyb.Coefficient.Opening

/-!
# An instance of the hypotheses of item 1 of `lem:holder-price`

The word of span 8 with inputs at `0, 1, 2, 3` and outputs at `1, 3, 6, 8` against its half-turn:
`H = 2`, the item `[2, 6]` of width `H + K` with `K = 2`, `b = 2`, `a = z₀ = 2`, `T = 1`.  The two
positions agree, so the instance does not reach the clause on the change.
-/

namespace SkewExistenceAyb.Layers

open SkewGluing SkewRestorationClock.Words Finset Matrix
open PowerSeries (coeff constantCoeff)

private def x₁ (k : ℕ) : ℤ := if k = 1 ∨ k = 3 ∨ k = 6 ∨ k = 8 then 1 else 0

private def y₁ (k : ℕ) : ℤ := if k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 then 1 else 0

private def x₂ (k : ℕ) : ℤ := if k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 then 1 else 0

private def y₂ (k : ℕ) : ℤ := if k = 0 ∨ k = 2 ∨ k = 5 ∨ k = 7 then 1 else 0

private theorem closed₁ : ClosedWord 8 x₁ y₁ := by
  refine ⟨by norm_num, by decide, by decide, fun k h1 h2 => ?_, fun k hk => ?_, by decide⟩
  · interval_cases k <;> decide
  · interval_cases k <;> decide

private theorem hK_ne' (n : ℕ+) : (hK (n : ℕ) : HField) ≠ 0 := by
  intro c
  have := SkewExistenceAyb.Coefficient.dh_hK_self n
  rw [c, dh_zero] at this
  exact zero_ne_one this

private theorem hK0 : (hK 0 : HField) = 1 := by simp [hK]

private theorem unit_coeffs {P Q W : PowerSeries HField} (e : P * W = Q) (n : ℕ) :
    coeff n Q = ∑ j ∈ range (n + 1), coeff j P * coeff (n - j) W := by
  rw [← e, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- The hypotheses of `holder_item1` are satisfiable, with `K = b = 2`. -/
theorem wide_instance :
    ∃ (F D : Diagram) (h : Coequal F (rotate F) 8), Nonempty (ItemOf F 2 (2 + 2) D) ∧
      ent h.xM 2 (8 - 2 - 2) ≠ 0 ∧ (∀ i < 2, ent h.xM i (8 - 2 - i) = 0) ∧
      (∀ p q, p + q < 8 - 2 → ent h.xM p q = 0) ∧ PriceStrip 8 2 2 0 (ent h.xM) ∧
      PriceStrip 8 2 2 2 (ent h.xM) ∧ PriceStrip 8 2 2 (8 - 2 - 2 - 2) (ent h.xM) ∧
      ∀ r ≤ 8, ∀ c ≤ 8, ent h.xM r c = SkewExistenceAyb.Slab.subst 1 (ent h.xM) r c := by
  obtain ⟨F, hF, sF, words, -⟩ := exists_connectedSkew_of_closedWord closed₁
  have hG := isConnectedSkew_rotate hF
  have h : Coequal F (rotate F) 8 := ⟨hF, hG, (cellSchur_rotate F).symm, sF⟩
  have wx : ∀ k ≤ 8, wordX F k = x₁ k := fun k hk => (words k hk).1
  have wy : ∀ k ≤ 8, wordY F k = y₁ k := fun k hk => (words k hk).2
  have gx : ∀ k ≤ 8, wordX (rotate F) k = x₂ k := fun k hk => by
    rw [wordX_rotate hF (by omega), sF, wy _ (by omega)]
    interval_cases k <;> decide
  have gy : ∀ k ≤ 8, wordY (rotate F) k = y₂ k := fun k hk => by
    rw [wordY_rotate hF (by omega), sF, wx _ (by omega)]
    interval_cases k <;> decide
  have sG : span (rotate F) = 8 := h.span_right
  -- the two supports of each word
  have XF : ∀ k, k = 1 ∨ k = 3 ∨ k = 6 → k ∈ boundaryX F := fun k hk => by
    refine mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩
    rw [wx k (by omega)]
    unfold x₁
    rw [if_pos (by omega)]
  have XG : ∀ k, k = 5 ∨ k = 6 → k ∈ boundaryX (rotate F) := fun k hk => by
    refine mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩
    rw [gx k (by omega)]
    unfold x₂
    rw [if_pos (by omega)]
  have YF : ∀ k ≤ 8, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ∉ boundaryY F := by
    intro k hk n0 n1 n2 n3 m
    have e := (mem_filter.1 m).2
    rw [wy k hk] at e
    unfold y₁ at e
    rw [if_neg (by omega)] at e
    exact absurd e (by norm_num)
  have YG : ∀ k ≤ 8, k ≠ 0 → k ≠ 2 → k ≠ 5 → k ≠ 7 → k ∉ boundaryY (rotate F) := by
    intro k hk n0 n2 n5 n7 m
    have e := (mem_filter.1 m).2
    rw [gy k hk] at e
    unfold y₂ at e
    rw [if_neg (by omega)] at e
    exact absurd e (by norm_num)
  have d1 : (hK 4 - hK 1 * hK 3 : HField) ≠ 0 := by
    intro c
    have := congrArg (dh 4) c
    rw [dh_sub, dh_mul, dh_zero] at this
    rw [show (hK 4 : HField) = hK ((4 : ℕ+) : ℕ) from rfl,
      SkewExistenceAyb.Coefficient.dh_hK_self, dh_hK, dh_hK, if_neg (by decide),
      if_neg (by decide)] at this
    simp at this
  have d2 : (hK 3 - hK 1 * hK 2 : HField) ≠ 0 := by
    intro c
    have := congrArg (dh 3) c
    rw [dh_sub, dh_mul, dh_zero] at this
    rw [show (hK 3 : HField) = hK ((3 : ℕ+) : ℕ) from rfl,
      SkewExistenceAyb.Coefficient.dh_hK_self, dh_hK, dh_hK, if_neg (by decide),
      if_neg (by decide)] at this
    simp at this
  have h3 : (hK 3 : HField) ≠ 0 := hK_ne' 3
  -- the two inputs
  set u := uA h.left with hu
  set w := uA h.right with hw
  have u0 : u 0 = 1 := uA_zero _
  have w0 : w 0 = 1 := uA_zero _
  have u4 : ∀ k, 4 ≤ k → k ≤ 8 → u k = 0 := fun k k4 k8 =>
    (isInput_uA h.left).support k (YF k k8 (by omega) (by omega) (by omega) (by omega))
  have wz : ∀ k ≤ 8, k ≠ 0 → k ≠ 2 → k ≠ 5 → k ≠ 7 → w k = 0 := fun k k8 a b c d =>
    (isInput_uA h.right).support k (YG k k8 a b c d)
  have w1 : w 1 = 0 := wz 1 (by omega) (by omega) (by omega) (by omega) (by omega)
  have w3 : w 3 = 0 := wz 3 (by omega) (by omega) (by omega) (by omega) (by omega)
  have w4 : w 4 = 0 := wz 4 (by omega) (by omega) (by omega) (by omega) (by omega)
  have w6 : w 6 = 0 := wz 6 (by omega) (by omega) (by omega) (by omega) (by omega)
  have t1 : u 1 = -hK 1 := by
    have t := (isInput_uA h.left).test 1 (XF 1 (by omega)) (by rw [sF]; omega)
    simp only [heat, ← hu, sum_range_succ, sum_range_zero, zero_add, Nat.sub_self, hK0, u0,
      mul_one, one_mul, Nat.sub_zero] at t
    linear_combination t
  have t3 : hK 3 + hK 2 * u 1 + hK 1 * u 2 + u 3 = 0 := by
    have t := (isInput_uA h.left).test 3 (XF 3 (by omega)) (by rw [sF]; omega)
    simp only [heat, ← hu, sum_range_succ, sum_range_zero, zero_add, Nat.sub_self, hK0, u0,
      mul_one, one_mul, Nat.sub_zero, Nat.reduceSub] at t
    linear_combination t
  have t6 : hK 6 + hK 5 * u 1 + hK 4 * u 2 + hK 3 * u 3 = 0 := by
    have t := (isInput_uA h.left).test 6 (XF 6 (by omega)) (by rw [sF]; omega)
    simp only [heat, ← hu, sum_range_succ, sum_range_zero, zero_add, Nat.sub_self, hK0, u0,
      mul_one, one_mul, Nat.sub_zero, Nat.reduceSub, u4 4 le_rfl (by omega),
      u4 5 (by omega) (by omega), u4 6 (by omega) (by omega), mul_zero, add_zero] at t
    linear_combination t
  have s5 : hK 5 + hK 3 * w 2 + w 5 = 0 := by
    have t := (isInput_uA h.right).test 5 (XG 5 (by omega)) (by rw [sG]; omega)
    simp only [heat, ← hw, sum_range_succ, sum_range_zero, zero_add, Nat.sub_self, hK0, w0,
      mul_one, one_mul, Nat.sub_zero, Nat.reduceSub, w1, w3, w4, mul_zero, add_zero] at t
    linear_combination t
  have s6 : hK 6 + hK 4 * w 2 + hK 1 * w 5 = 0 := by
    have t := (isInput_uA h.right).test 6 (XG 6 (by omega)) (by rw [sG]; omega)
    simp only [heat, ← hw, sum_range_succ, sum_range_zero, zero_add, Nat.sub_self, hK0, w0,
      mul_one, one_mul, Nat.sub_zero, Nat.reduceSub, w1, w3, w4, w6, mul_zero, add_zero] at t
    linear_combination t
  have gap : u 2 - w 2 ≠ 0 := by
    have e : (hK 4 - hK 1 * hK 3) * (u 2 - w 2) = hK 3 * (hK 3 - hK 1 * hK 2) := by
      linear_combination t6 - hK 3 * t3 - s6 + hK 1 * s5 - (hK 5 - hK 3 * hK 2) * t1
    intro c
    rw [c, mul_zero] at e
    exact mul_ne_zero h3 d2 e.symm
  -- the columns of the two individual matrices
  have rl : uS (isConnectedSkew_rotate h.left) = uS h.right := rfl
  have rr : uS (isConnectedSkew_rotate h.right) = uS h.left := rotate_rotate_uS h.left
  have column : ∀ (A : Diagram) (hA : IsConnectedSkew A) (sA : span A = 8) (k : ℕ), k ≤ 8 →
      ∃ g v : ℕ → HField, ∃ W : ℕ → HField, Solves A 8 g v ∧
        (∀ n, ∑ j ∈ range (n + 1), uA (isConnectedSkew_rotate hA) j * g (n - j)
          = if n = k then 1 else 0) ∧
        (∀ n, ∑ j ∈ range (n + 1), uA hA j * W (n - j) = v n) ∧
        ∀ r ≤ 8, ent (cM hA sA) r (8 - k) = -W r := by
    intro A hA sA k hk
    set UR := uS (isConnectedSkew_rotate hA) with hUR
    set G : PowerSeries HField := UR⁻¹ * PowerSeries.X ^ k with hG'
    obtain ⟨v, Sv⟩ := solves_exists hA sA (fun m => coeff m G)
    set f : ℕ → HField := fun m => if m = k then 1 else 0 with hf
    have mkf : PowerSeries.mk f = PowerSeries.X ^ k := by
      ext m
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
    set W : PowerSeries HField := (uS hA)⁻¹ * PowerSeries.mk v with hW
    have unit : ∀ (B : Diagram) (hB : IsConnectedSkew B), uS hB * (uS hB)⁻¹ = 1 := fun B hB =>
      PowerSeries.mul_inv_cancel _ (by rw [uS_coeff_zero]; exact one_ne_zero)
    refine ⟨fun m => coeff m G, v, fun m => coeff m W, Sv, fun n => ?_, fun n => ?_,
      fun r hr => ?_⟩
    · have e : UR * G = PowerSeries.X ^ k := by
        rw [hG', ← mul_assoc, unit _ (isConnectedSkew_rotate hA), one_mul]
      have := unit_coeffs e n
      rw [PowerSeries.coeff_X_pow] at this
      simp only [hUR, uS, PowerSeries.coeff_mk] at this
      exact this.symm
    · have e : uS hA * W = PowerSeries.mk v := by
        rw [hW, ← mul_assoc, unit _ hA, one_mul]
      have := unit_coeffs e n
      rw [PowerSeries.coeff_mk] at this
      simp only [uS, PowerSeries.coeff_mk] at this
      exact this.symm
    · have Res := cM_response hA sA f (v := v) (by rw [mkf]; exact Sv) hr
      rw [sum_eq_single k (fun m _ ne => by simp only [hf, if_neg ne, mul_zero])
        (fun c => absurd (mem_range.2 (by omega)) c)] at Res
      simp only [hf, if_true, mul_one] at Res
      exact Res
  have X : ∀ r ≤ 8, ∀ c ≤ 8, ent h.xM r c
      = ent (cM h.right h.span_right) r c - ent (cM h.left h.span_left) r c :=
    fun r _ c _ => h.ent_xM r c
  -- row one, columns two to six
  have row1 : ∀ k, 2 ≤ k → k ≤ 8 → ent h.xM 1 (8 - k) = 0 := by
    intro k k2 k8
    obtain ⟨g, v, W, Sv, eg, eW, eC⟩ := column F h.left h.span_left k k8
    obtain ⟨g', v', W', Sv', -, eW', eC'⟩ := column (rotate F) h.right h.span_right k k8
    have g0 : g 0 = 0 := by
      have e := eg 0
      simp only [zero_add, sum_range_one, uA_zero, one_mul, Nat.sub_zero] at e
      rw [e, if_neg (by omega)]
    have g1 : g 1 = 0 := by
      have e := eg 1
      simp only [sum_range_succ, sum_range_zero, zero_add, uA_zero, one_mul, Nat.sub_zero,
        Nat.sub_self, g0, mul_zero, add_zero] at e
      rw [e, if_neg (by omega)]
    have v1 : v 1 = 0 := by
      have t := Sv.test 1 (XF 1 (by omega)) (by omega)
      simp only [heat, sum_range_succ, sum_range_zero, zero_add, Nat.sub_self, hK0, Sv.head,
        mul_zero, one_mul] at t
      rw [t, g1]
    have v1' : v' 1 = 0 := Sv'.support 1 fun m => by
      have e := (mem_filter.1 m).2
      rw [gy 1 (by omega)] at e
      exact absurd e (by decide)
    have first : ∀ (A : Diagram) (hA : IsConnectedSkew A) (v W : ℕ → HField), v 0 = 0 →
        v 1 = 0 → (∀ n, ∑ j ∈ range (n + 1), uA hA j * W (n - j) = v n) → W 1 = 0 := by
      intro A hA v W a b e
      have e0 := e 0
      have e1 := e 1
      simp only [zero_add, sum_range_one, uA_zero, one_mul, Nat.sub_zero] at e0
      simp only [sum_range_succ, sum_range_zero, zero_add, uA_zero, one_mul, Nat.sub_zero,
        Nat.sub_self] at e1
      rw [e0, a, mul_zero, add_zero, b] at e1
      exact e1
    rw [X 1 (by omega) _ (by omega), eC 1 (by omega), eC' 1 (by omega),
      first F h.left v W Sv.head v1 eW, first (rotate F) h.right v' W' Sv'.head v1' eW',
      sub_self]
  -- columns five and four
  have solveF : ∀ k, 4 ≤ k → k ≤ 8 → ∃ g W2 W3 v2 v3 : HField,
      g = (if (6 : ℕ) = k then 1 else 0) - (w 2 * if (4 : ℕ) = k then 1 else 0) ∧
        hK 1 * v2 + v3 = 0 ∧ hK 4 * v2 + hK 3 * v3 = g ∧ W2 = v2 ∧ W3 = v3 + hK 1 * v2 ∧
        ent (cM h.left h.span_left) 2 (8 - k) = -W2 ∧
        ent (cM h.left h.span_left) 3 (8 - k) = -W3 := by
    intro k k4 k8
    obtain ⟨g, v, W, Sv, eg, eW, eC⟩ := column F h.left h.span_left k k8
    have eg' : ∀ n, ∑ j ∈ range (n + 1), w j * g (n - j) = if n = k then 1 else 0 := eg
    have low : ∀ n < k, g n = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro nk
        have e := eg' n
        rw [sum_range_succ', if_neg (by omega), Nat.sub_zero, w0, one_mul,
          sum_eq_zero (fun j hj => by
            rw [mem_range] at hj
            rw [ih (n - (j + 1)) (by omega) (by omega), mul_zero]), zero_add] at e
        exact e
    have g1 : g 1 = 0 := low 1 (by omega)
    have g3 : g 3 = 0 := low 3 (by omega)
    have g6 : g 6 = (if (6 : ℕ) = k then 1 else 0) - (w 2 * if (4 : ℕ) = k then 1 else 0) := by
      have g4 : g 4 = if (4 : ℕ) = k then 1 else 0 := by
        have e := eg' 4
        simp only [sum_range_succ, sum_range_zero, zero_add, w0, one_mul, Nat.sub_zero,
          Nat.reduceSub, w1, w3, w4, zero_mul, add_zero, low 2 (by omega),
          low 0 (by omega), mul_zero] at e
        exact e
      have e := eg' 6
      simp only [sum_range_succ, sum_range_zero, zero_add, w0, one_mul, Nat.sub_zero,
        Nat.sub_self, Nat.reduceSub, w1, w3, w4, w6, zero_mul, add_zero, g1,
        low 0 (by omega), mul_zero] at e
      rw [g4] at e
      linear_combination e
    have v1 : v 1 = 0 := by
      have t := Sv.test 1 (XF 1 (by omega)) (by omega)
      simp only [heat, sum_range_succ, sum_range_zero, zero_add, Nat.sub_self, hK0, Sv.head,
        mul_zero, one_mul] at t
      rw [t, g1]
    have vz : ∀ n, 4 ≤ n → n ≤ 8 → v n = 0 := fun n a b =>
      Sv.support n (YF n b (by omega) (by omega) (by omega) (by omega))
    have a3 : hK 1 * v 2 + v 3 = 0 := by
      have t := Sv.test 3 (XF 3 (by omega)) (by omega)
      simp only [heat, sum_range_succ, sum_range_zero, zero_add, Nat.sub_self, hK0, Sv.head,
        v1, mul_zero, one_mul, Nat.reduceSub, add_zero] at t
      rw [t, g3]
    have a6 : hK 4 * v 2 + hK 3 * v 3 = g 6 := by
      have t := Sv.test 6 (XF 6 (by omega)) (by omega)
      simp only [heat, sum_range_succ, sum_range_zero, zero_add, Nat.sub_self, hK0, Sv.head,
        v1, mul_zero, one_mul, Nat.reduceSub, add_zero, vz 4 le_rfl (by omega),
        vz 5 (by omega) (by omega), vz 6 (by omega) (by omega)] at t
      exact t
    have W0 : W 0 = 0 := by
      have e := eW 0
      simp only [zero_add, sum_range_one, uA_zero, one_mul, Nat.sub_zero] at e
      rw [e, Sv.head]
    have W1 : W 1 = 0 := by
      have e := eW 1
      simp only [sum_range_succ, sum_range_zero, zero_add, uA_zero, one_mul, Nat.sub_zero,
        Nat.sub_self, W0, mul_zero, add_zero] at e
      rw [e, v1]
    have W2 : W 2 = v 2 := by
      have e := eW 2
      simp only [sum_range_succ, sum_range_zero, zero_add, uA_zero, one_mul, Nat.sub_zero,
        Nat.sub_self, Nat.reduceSub, W0, W1, mul_zero, add_zero] at e
      exact e
    have W3 : W 3 = v 3 + hK 1 * v 2 := by
      have e := eW 3
      simp only [sum_range_succ, sum_range_zero, zero_add, ← hu, u0, one_mul, Nat.sub_zero,
        Nat.sub_self, Nat.reduceSub, W0, W1, mul_zero, add_zero, t1, W2] at e
      linear_combination e
    exact ⟨g 6, W 2, W 3, v 2, v 3, g6, a3, a6, W2, W3, eC 2 (by omega), eC 3 (by omega)⟩
  have solveG : ∀ k, 4 ≤ k → k ≤ 5 → ∃ g5 g6 W2 W3 v2 v5 : HField,
      g5 = (if (5 : ℕ) = k then 1 else 0) + hK 1 * (if (4 : ℕ) = k then 1 else 0) ∧
      g6 = hK 1 * g5 - u 2 * (if (4 : ℕ) = k then 1 else 0) ∧
      hK 3 * v2 + v5 = g5 ∧ hK 4 * v2 + hK 1 * v5 = g6 ∧ W2 = v2 ∧ W3 = 0 ∧
      ent (cM h.right h.span_right) 2 (8 - k) = -W2 ∧
      ent (cM h.right h.span_right) 3 (8 - k) = -W3 := by
    intro k k4 k5
    obtain ⟨g, v, W, Sv, eg, eW, eC⟩ := column (rotate F) h.right h.span_right k (by omega)
    have eg' : ∀ n, ∑ j ∈ range (n + 1), u j * g (n - j) = if n = k then 1 else 0 := by
      intro n
      have e := eg n
      have c : uA (isConnectedSkew_rotate h.right) = u := by
        have := congrArg (fun P : PowerSeries HField => fun j => coeff j P) rr
        simpa only [uS, PowerSeries.coeff_mk, ← hu] using this
      rwa [c] at e
    have low : ∀ n < k, g n = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro nk
        have e := eg' n
        rw [sum_range_succ', if_neg (by omega), Nat.sub_zero, u0, one_mul,
          sum_eq_zero (fun j hj => by
            rw [mem_range] at hj
            rw [ih (n - (j + 1)) (by omega) (by omega), mul_zero]), zero_add] at e
        exact e
    have g4 : g 4 = if (4 : ℕ) = k then 1 else 0 := by
      have e := eg' 4
      simp only [sum_range_succ, sum_range_zero, zero_add, u0, one_mul, Nat.sub_zero,
        Nat.sub_self, Nat.reduceSub, low 3 (by omega), low 2 (by omega), low 1 (by omega),
        low 0 (by omega), mul_zero, add_zero, u4 4 le_rfl (by omega)] at e
      simpa using e
    have g5 : g 5 = (if (5 : ℕ) = k then 1 else 0) + hK 1 * g 4 := by
      have e := eg' 5
      simp only [sum_range_succ, sum_range_zero, zero_add, u0, one_mul, Nat.sub_zero,
        Nat.sub_self, Nat.reduceSub, low 3 (by omega), low 2 (by omega), low 1 (by omega),
        low 0 (by omega), mul_zero, add_zero, u4 4 le_rfl (by omega),
        u4 5 (by omega) (by omega), zero_mul, t1] at e
      linear_combination e
    have g6 : g 6 = hK 1 * g 5 - u 2 * g 4 := by
      have e := eg' 6
      simp only [sum_range_succ, sum_range_zero, zero_add, u0, one_mul, Nat.sub_zero,
        Nat.sub_self, Nat.reduceSub, low 3 (by omega), low 2 (by omega), low 1 (by omega),
        low 0 (by omega), mul_zero, add_zero, u4 4 le_rfl (by omega),
        u4 5 (by omega) (by omega), u4 6 (by omega) (by omega), zero_mul, t1] at e
      rw [if_neg (by omega)] at e
      linear_combination e
    have vz : ∀ n ≤ 8, n ≠ 0 → n ≠ 2 → n ≠ 5 → n ≠ 7 → v n = 0 := fun n n8 a b c d =>
      Sv.support n (YG n n8 a b c d)
    have v1 : v 1 = 0 := vz 1 (by omega) (by omega) (by omega) (by omega) (by omega)
    have v3 : v 3 = 0 := vz 3 (by omega) (by omega) (by omega) (by omega) (by omega)
    have v4 : v 4 = 0 := vz 4 (by omega) (by omega) (by omega) (by omega) (by omega)
    have v6 : v 6 = 0 := vz 6 (by omega) (by omega) (by omega) (by omega) (by omega)
    have a5 : hK 3 * v 2 + v 5 = g 5 := by
      have t := Sv.test 5 (XG 5 (by omega)) (by omega)
      simp only [heat, sum_range_succ, sum_range_zero, zero_add, Nat.sub_self, hK0, Sv.head,
        v1, v3, v4, mul_zero, one_mul, Nat.reduceSub, add_zero] at t
      exact t
    have a6 : hK 4 * v 2 + hK 1 * v 5 = g 6 := by
      have t := Sv.test 6 (XG 6 (by omega)) (by omega)
      simp only [heat, sum_range_succ, sum_range_zero, zero_add, Nat.sub_self, hK0, Sv.head,
        v1, v3, v4, v6, mul_zero, one_mul, Nat.reduceSub, add_zero] at t
      exact t
    have W0 : W 0 = 0 := by
      have e := eW 0
      simp only [zero_add, sum_range_one, uA_zero, one_mul, Nat.sub_zero] at e
      rw [e, Sv.head]
    have W1 : W 1 = 0 := by
      have e := eW 1
      simp only [sum_range_succ, sum_range_zero, zero_add, uA_zero, one_mul, Nat.sub_zero,
        Nat.sub_self, W0, mul_zero, add_zero] at e
      rw [e, v1]
    have W2 : W 2 = v 2 := by
      have e := eW 2
      simp only [sum_range_succ, sum_range_zero, zero_add, uA_zero, one_mul, Nat.sub_zero,
        Nat.sub_self, Nat.reduceSub, W0, W1, mul_zero, add_zero] at e
      exact e
    have W3 : W 3 = 0 := by
      have e := eW 3
      simp only [sum_range_succ, sum_range_zero, zero_add, ← hw, w0, w1, one_mul, Nat.sub_zero,
        Nat.sub_self, Nat.reduceSub, W0, W1, mul_zero, zero_mul, add_zero] at e
      rw [e, v3]
    rw [g4] at g5 g6
    exact ⟨g 5, g 6, W 2, W 3, v 2, v 5, g5, g6, a5, a6, W2, W3, eC 2 (by omega),
      eC 3 (by omega)⟩
  -- the entries
  have z23 : ent h.xM 2 3 = 0 := by
    obtain ⟨g, W2, W3, v2, v3, eg, a3, a6, e2, -, cF, -⟩ := solveF 5 (by omega) (by omega)
    obtain ⟨g5, g6, W2', W3', v2', v5, h5, h6, b5, b6, e2', -, cG, -⟩ :=
      solveG 5 (by omega) le_rfl
    simp only [show (6 : ℕ) ≠ 5 by omega, show (4 : ℕ) ≠ 5 by omega, if_false, if_true,
      mul_zero, sub_zero, add_zero, mul_one] at eg h5 h6
    have p : v2 = 0 := by
      have : (hK 4 - hK 1 * hK 3) * v2 = 0 := by linear_combination a6 - hK 3 * a3 + eg
      exact (mul_eq_zero.1 this).resolve_left d1
    have q : v2' = 0 := by
      have : (hK 4 - hK 1 * hK 3) * v2' = 0 := by
        linear_combination b6 - hK 1 * b5 + h6
      exact (mul_eq_zero.1 this).resolve_left d1
    rw [X 2 (by omega) 3 (by omega), show (3 : ℕ) = 8 - 5 from rfl, cF, cG, e2, e2', p, q,
      sub_self]
  have z34 : ent h.xM 3 4 = 0 := by
    obtain ⟨g, W2, W3, v2, v3, -, a3, -, -, e3, -, cF⟩ := solveF 4 le_rfl (by omega)
    obtain ⟨g5, g6, W2', W3', v2', v5, -, -, -, -, -, e3', -, cG⟩ := solveG 4 le_rfl (by omega)
    rw [X 3 (by omega) 4 (by omega), show (4 : ℕ) = 8 - 4 from rfl, cF, cG, e3, e3',
      add_comm v3, a3, sub_self]
  have n24 : ent h.xM 2 4 ≠ 0 := by
    obtain ⟨g, W2, W3, v2, v3, eg, a3, a6, e2, -, cF, -⟩ := solveF 4 le_rfl (by omega)
    obtain ⟨g5, g6, W2', W3', v2', v5, h5, h6, b5, b6, e2', -, cG, -⟩ :=
      solveG 4 le_rfl (by omega)
    simp only [show (6 : ℕ) ≠ 4 by omega, show (5 : ℕ) ≠ 4 by omega, if_false, if_true,
      zero_add, zero_sub, mul_one] at eg h5 h6
    have e : (hK 4 - hK 1 * hK 3) * (v2 - v2') = u 2 - w 2 := by
      linear_combination a6 - hK 3 * a3 + eg - b6 + hK 1 * b5 - h6
    rw [X 2 (by omega) 4 (by omega), show (4 : ℕ) = 8 - 4 from rfl, cF, cG, e2, e2']
    intro c
    refine gap ?_
    rw [← e, show v2 - v2' = 0 by linear_combination c, mul_zero]
  -- assembling the support
  have skew : ∀ p q, ent h.xM p q = -ent h.xM q p := h.ent_skew
  have diag : ∀ p, ent h.xM p p = 0 := fun p => self_eq_neg.1 (skew p p)
  have zero_row : ∀ q ≤ 8, ent h.xM 0 q = 0 := fun q hq => by
    rw [ent_of_lt _ (by omega) (by omega)]
    exact h.xM_zero_row _
  have one : ∀ q, 2 ≤ q → q ≤ 6 → ent h.xM 1 q = 0 := fun q a b => by
    have := row1 (8 - q) (by omega) (by omega)
    rwa [show 8 - (8 - q) = q by omega] at this
  have upper : ∀ p q, p < q → p + q < 6 → ent h.xM p q = 0 := by
    intro p q pq s
    rcases (show p = 0 ∨ p = 1 ∨ p = 2 by omega) with rfl | rfl | rfl
    · exact zero_row q (by omega)
    · exact one q (by omega) (by omega)
    · rw [show q = 3 by omega]
      exact z23
  have below : ∀ p q, p + q < 6 → ent h.xM p q = 0 := by
    intro p q s
    rcases lt_trichotomy p q with c | rfl | c
    · exact upper p q c s
    · exact diag p
    · rw [skew, upper q p c (by omega), neg_zero]
  have strip : ∀ x, x = 0 ∨ x = 2 → PriceStrip 8 2 2 x (ent h.xM) := by
    intro x hx i j i0 ib ji
    have i1 : i = 1 := by omega
    subst i1
    rcases hx with rfl | rfl <;> rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact one 6 (by omega) le_rfl
    · exact one 5 (by omega) (by omega)
    · exact z34
    · exact diag 3
  have item : IsPositiveItem (wordX F) (wordY F) 2 6 := by
    have H : ∀ k < 8, heightB F k = if 2 ≤ k ∧ k < 6 then 2 else 1 := by
      intro k hk
      have e : heightB F k = ∑ j ∈ range (k + 1), (y₁ j - x₁ j) := by
        unfold heightB wordHeight
        refine sum_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        rw [wx j (by omega), wy j (by omega)]
      rw [e]
      interval_cases k <;> decide
    refine ⟨by omega, by omega, ?_, ?_, fun k k1 k2 => ?_⟩
    · change heightB F 1 = 1
      rw [H 1 (by omega), if_neg (by omega)]
    · change heightB F 6 = 1
      rw [H 6 (by omega), if_neg (by omega)]
    · change 1 < heightB F k
      rw [H k (by omega), if_pos ⟨k1, k2⟩]
      omega
  obtain ⟨D, I⟩ := exists_itemOf hF item (by omega)
  refine ⟨F, D, h, ⟨I⟩, n24, fun i hi => ?_, below, strip 0 (by omega), strip 2 (by omega),
    strip 2 (by omega), fun r _ c _ => ?_⟩
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact zero_row 6 (by omega)
    · exact one 5 (by omega) (by omega)
  · unfold SkewExistenceAyb.Slab.subst
    simp only [mul_one, ← pow_mul, one_mul, PowerSeries.coeff_X_pow]
    rw [sum_eq_single r, sum_eq_single c]
    · simp
    · intro j _ ne
      rw [if_neg (Ne.symm ne), mul_zero]
    · intro c'
      exact absurd (mem_range.2 (by omega)) c'
    · intro i _ ne
      exact sum_eq_zero fun j _ => by rw [if_neg (Ne.symm ne), mul_zero, zero_mul]
    · intro c'
      exact absurd (mem_range.2 (by omega)) c'

/-- **Item 1 applies to the instance.** -/
theorem wide_instance_gauges :
    ∃ (F D : Diagram) (h : Coequal F (rotate F) 8) (J : ItemOf F 2 (2 + 2) D), ∀ i < 2,
      coeff i (J.nu h.left) = coeff i (1 : PowerSeries HField) ∧
        coeff i (J.mu h.left) = coeff i (1 : PowerSeries HField) := by
  obtain ⟨F, D, h, ⟨J⟩, active, first, below, s₀, s₁, s₂, subs⟩ := wide_instance
  have out := (holder_item1 (b := 2) (T := 1) h J (by simp) (by omega) (by omega) le_rfl active
    first (ent h.xM) below subs s₀ s₁ s₂).1 D J
  refine ⟨F, D, h, J, fun i hi => ?_⟩
  have := out i hi
  simpa only [one_pow] using this

end SkewExistenceAyb.Layers
