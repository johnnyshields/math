/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.LagMarker.Tests

/-!
# The union word of `eq:lag-polynomial`

On a coequal pair of lag `D` of `shields-2026-skew-existence-ayb.tex`, let the head end at `m` with
one change, and let `e ≥ m` be a cut of the first word past which up to `e` the two words agree.
The union of the heads followed by the common pieces, closed by a fall, is a connected word `W` of
span `e - D + 1` whose input is `(U_G - U_F)[D + k] / (U_G - U_F)[D]`.  Hence
`R[D + j] = R[D] P_j` with `R = U_G / U_F` and `P_j = [z^j] (U_W / U_F)`.
-/

namespace SkewExistenceAyb.LagMarker

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Layers
open PowerSeries (coeff)

variable {F G : Diagram} {N D m e : ℕ}

/-- **The union word.** -/
theorem union_word_input (h : Coequal F G N) (hD : 0 < D) (hDm : D ≤ m) (hme : m ≤ e)
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    (cF : IsCut F m) (cG : IsCut G m) (one : changes F G D m = 1)
    (input : ent h.xM D (N - m) ≠ 0) (cFe : IsCut F e)
    (agree : ∀ k, m < k → k ≤ e → wordX G k = wordX F k ∧ wordY G k = wordY F k) :
    ∃ (W : Diagram) (hW : IsConnectedSkew W), span W = e - D + 1 ∧
      (∀ k ≤ e - D, wordX W k = min (wordX F (D + k)) (wordX G (D + k)) ∧
        wordY W k = max (wordY F (D + k)) (wordY G (D + k))) ∧
      (∀ k ≤ e - D, uA hW k
        = (uA h.right (D + k) - uA h.left (D + k)) / (uA h.right D - uA h.left D)) ∧
      ∀ j ≤ e - D, coeff (D + j) (uS h.right * (uS h.left)⁻¹)
        = (uA h.right D - uA h.left D) * coeff j (uS hW * (uS h.left)⁻¹) := by
  classical
  have hFN := h.span_left
  have hGN := h.span_right
  have hmN : m < N := hFN ▸ cF.1
  have heN : e < N := hFN ▸ cFe.1
  have cwF := closedWord_wordX_wordY h.left
  have cwG := closedWord_wordX_wordY h.right
  obtain ⟨-, bF, -, bG, -⟩ := cutWindow F G h.left h.right h.schur D hD low ne
  have bit : ∀ k, D ≤ k → k < N → (wordX F k = 0 ∨ wordX F k = 1) ∧
      (wordY F k = 0 ∨ wordY F k = 1) ∧ (wordX G k = 0 ∨ wordX G k = 1) ∧
      (wordY G k = 0 ∨ wordY G k = 1) := fun k h1 h3 =>
    ⟨(cwF.binary k (by omega) (by omega)).1, (cwF.binary k (by omega) (by omega)).2,
      (cwG.binary k (by omega) (by omega)).1, (cwG.binary k (by omega) (by omega)).2⟩
  have memY : ∀ {A : Diagram}, span A = N → ∀ k < N, (k ∈ boundaryY A ↔ wordY A k = 1) := by
    intro A hA k hk
    unfold boundaryY
    rw [mem_filter, mem_range]
    exact and_iff_right (by omega)
  have memX : ∀ {A : Diagram}, span A = N → ∀ k < N, (k ∈ boundaryX A ↔ wordX A k = 1) := by
    intro A hA k hk
    unfold boundaryX
    rw [mem_filter, mem_range]
    exact and_iff_right (by omega)
  set Xw : ℕ → ℤ := fun k => if k ≤ e - D then min (wordX F (D + k)) (wordX G (D + k)) else 1
    with hXw
  set Yw : ℕ → ℤ := fun k => if k ≤ e - D then max (wordY F (D + k)) (wordY G (D + k)) else 0
    with hYw
  -- the height of the union
  have height : ∀ (A B : Diagram), span A = N → span B = N → heightB A (D - 1) = 1 →
      (∀ k, D ≤ k → k ≤ e → min (wordX F k) (wordX G k) = wordX A k - (if k ∈ boundaryX A ∧
          k ∉ boundaryX B then 1 else 0) ∧
        max (wordY F k) (wordY G k) = wordY A k + (if k ∈ boundaryY B ∧ k ∉ boundaryY A
          then 1 else 0)) →
      ∀ k ≤ e - D, wordHeight Xw Yw k
        = heightB A (D + k) - 1 + ∑ i ∈ range (k + 1), (gain A B (D + i) : ℤ) := by
    intro A B hA hB cut st k
    have term : ∀ i ≤ e - D, Yw i - Xw i
        = (wordY A (D + i) - wordX A (D + i)) + (gain A B (D + i) : ℤ) := by
      intro i hi
      obtain ⟨x, y⟩ := st (D + i) (by omega) (by omega)
      simp only [hXw, hYw, ite_eq_left hi, x, y, gain]
      push_cast
      ring
    have base : heightB A (D + k) = 1 + ∑ i ∈ range (k + 1),
        (wordY A (D + i) - wordX A (D + i)) := by
      rw [← cut]
      unfold heightB wordHeight
      rw [show D + k + 1 = (D - 1 + 1) + (k + 1) by omega, sum_range_add]
      congr 1
      exact sum_congr rfl fun i _ => by rw [show D - 1 + 1 + i = D + i by omega]
    intro hk
    unfold wordHeight
    rw [base, sum_congr rfl fun i hi => term i (by have := mem_range.mp hi; omega),
      sum_add_distrib]
    ring
  have stF : ∀ k, D ≤ k → k ≤ e → min (wordX F k) (wordX G k) = wordX F k
        - (if k ∈ boundaryX F ∧ k ∉ boundaryX G then 1 else 0) ∧
      max (wordY F k) (wordY G k) = wordY F k
        + (if k ∈ boundaryY G ∧ k ∉ boundaryY F then 1 else 0) := by
    intro k h1 h3
    obtain ⟨x, y, x', y'⟩ := bit k h1 (by omega)
    simp only [memX hFN k (by omega), memX hGN k (by omega), memY hFN k (by omega),
      memY hGN k (by omega)]
    rcases x with x | x <;> rcases y with y | y <;> rcases x' with x' | x' <;>
      rcases y' with y' | y' <;> simp [x, y, x', y']
  have stG : ∀ k, D ≤ k → k ≤ e → min (wordX F k) (wordX G k) = wordX G k
        - (if k ∈ boundaryX G ∧ k ∉ boundaryX F then 1 else 0) ∧
      max (wordY F k) (wordY G k) = wordY G k
        + (if k ∈ boundaryY F ∧ k ∉ boundaryY G then 1 else 0) := by
    intro k h1 h3
    obtain ⟨x, y, x', y'⟩ := bit k h1 (by omega)
    simp only [memX hFN k (by omega), memX hGN k (by omega), memY hFN k (by omega),
      memY hGN k (by omega)]
    rcases x with x | x <;> rcases y with y | y <;> rcases x' with x' | x' <;>
      rcases y' with y' | y' <;> simp [x, y, x', y']
  have hF := height F G hFN hGN bF.2 stF
  have hG := height G F hGN hFN bG.2 stG
  obtain ⟨-, gsum⟩ := heads_of_cuts h hD hDm low ne cF cG one input
  have gsumZ : ∑ i ∈ range (m - D + 1), (gain F G (D + i) : ℤ) = 1 := by exact_mod_cast gsum
  have late : ∀ i, m < D + i → D + i ≤ e → gain F G (D + i) = 0 := by
    intro i h1 h3
    obtain ⟨x, y⟩ := agree (D + i) h1 h3
    unfold gain
    simp only [memX hFN (D + i) (by omega), memX hGN (D + i) (by omega),
      memY hFN (D + i) (by omega), memY hGN (D + i) (by omega), x, y, and_not_self_iff,
      ite_false, add_zero]
  have all : ∀ k, m - D ≤ k → k ≤ e - D → ∑ i ∈ range (k + 1), (gain F G (D + i) : ℤ) = 1 := by
    intro k h1 h3
    rw [← gsumZ]
    symm
    refine sum_subset (range_mono (by omega)) fun i hi ni => ?_
    have := mem_range.mp hi
    have : m - D < i := by
      by_contra c
      exact ni (mem_range.mpr (by omega))
    rw [late i (by omega) (by omega), Nat.cast_zero]
  have positive : ∀ k ≤ e - D, 0 < wordHeight Xw Yw k := by
    intro k hk
    have p : 0 < heightB F (D + k) := cwF.height_pos _ (by omega)
    have q : 0 < heightB G (D + k) := cwG.height_pos _ (by omega)
    rcases Nat.lt_or_ge (D + k) m with c | c
    swap
    · rw [hF k hk, all k (by omega) hk]
      omega
    have a := hF k hk
    have b := hG k hk
    have g : 0 ≤ ∑ i ∈ range (k + 1), (gain F G (D + i) : ℤ) :=
      sum_nonneg fun _ _ => Int.natCast_nonneg _
    have l : 0 ≤ ∑ i ∈ range (k + 1), (gain G F (D + i) : ℤ) :=
      sum_nonneg fun _ _ => Int.natCast_nonneg _
    by_contra z
    exact no_common_cut h hD hmN (by omega) c (k := D + k) ⟨by omega, show _ = _ by omega⟩
      ⟨by omega, show _ = _ by omega⟩ input
  have bin : ∀ k < e - D + 1, (Xw k = 0 ∨ Xw k = 1) ∧ (Yw k = 0 ∨ Yw k = 1) := by
    intro k hk
    have hk' : k ≤ e - D := by omega
    obtain ⟨x, y, x', y'⟩ := bit (D + k) (by omega) (by omega)
    simp only [hXw, hYw, ite_eq_left hk']
    rcases x with x | x <;> rcases y with y | y <;> rcases x' with x' | x' <;>
      rcases y' with y' | y' <;> simp [x, y, x', y']
  have word : ClosedWord (e - D + 1) Xw Yw := by
    refine ⟨by omega, ?_, ?_, fun k _ hk => bin k hk, fun k hk => positive k (by omega), ?_⟩
    · have p := positive 0 (by omega)
      rw [wordHeight_zero] at p
      obtain ⟨x, y⟩ := bin 0 (by omega)
      omega
    · simp only [hXw, hYw, ite_eq_right (show ¬ e - D + 1 ≤ e - D by omega), and_self]
    · rw [wordHeight_succ, hF _ le_rfl, all _ (by omega) le_rfl,
        show D + (e - D) = e by omega, cFe.2]
      simp only [hXw, hYw, ite_eq_right (show ¬ e - D + 1 ≤ e - D by omega)]
      norm_num
  obtain ⟨W, hW, hs, hw, -⟩ := exists_connectedSkew_of_closedWord word
  have letters : ∀ k ≤ e - D, wordX W k = min (wordX F (D + k)) (wordX G (D + k)) ∧
      wordY W k = max (wordY F (D + k)) (wordY G (D + k)) := by
    intro k hk
    obtain ⟨x, y⟩ := hw k (by omega)
    exact ⟨by rw [x]; simp only [hXw, ite_eq_left hk], by rw [y]; simp only [hYw, ite_eq_left hk]⟩
  set Δ : ℕ → HField := fun k => uA h.right k - uA h.left k with hΔ
  have ΔD : Δ D ≠ 0 := sub_ne_zero.mpr (Ne.symm ne)
  have Δlow : ∀ k < D, Δ k = 0 := fun k hk => by simp only [hΔ, low k hk, sub_self]
  set v : ℕ → HField := fun k => if k ≤ e - D then Δ (D + k) / Δ D else 0 with hv
  have isIn : IsInput W v := by
    refine ⟨fun k hk => ?_, ?_, fun x hx hxs => ?_⟩
    · by_cases c : k ≤ e - D
      swap
      · simp only [hv, ite_eq_right c]
      have nY : wordY W k ≠ 1 := fun q => hk (by
        unfold boundaryY
        rw [mem_filter, mem_range]
        exact ⟨by omega, q⟩)
      rw [(letters k c).2] at nY
      obtain ⟨-, y, -, y'⟩ := bit (D + k) (by omega) (by omega)
      have yF : D + k ∉ boundaryY F := fun q => by
        rw [memY hFN _ (by omega)] at q
        rcases y' with y' | y' <;> simp [q, y'] at nY
      have yG : D + k ∉ boundaryY G := fun q => by
        rw [memY hGN _ (by omega)] at q
        rcases y with y | y <;> simp [q, y] at nY
      simp only [hv, ite_eq_left c, hΔ, (isInput_uA h.right).support _ yG,
        (isInput_uA h.left).support _ yF, sub_self, zero_div]
    · simp only [hv, ite_eq_left (Nat.zero_le _), Nat.add_zero, div_self ΔD]
    · have xs : x ≤ e - D := by
        unfold boundaryX at hx
        have := mem_range.mp (mem_filter.mp hx).1
        omega
      have q : wordX W x = 1 := by
        unfold boundaryX at hx
        exact (mem_filter.mp hx).2
      rw [(letters x xs).1] at q
      obtain ⟨a, -, b, -⟩ := bit (D + x) (by omega) (by omega)
      have xF : D + x ∈ boundaryX F := by
        rw [memX hFN _ (by omega)]
        rcases a with a | a <;> rcases b with b | b <;> simp [a, b] at q ⊢
      have xG : D + x ∈ boundaryX G := by
        rw [memX hGN _ (by omega)]
        rcases a with a | a <;> rcases b with b | b <;> simp [a, b] at q ⊢
      have zero : ∑ y ∈ range (D + x + 1), hK (D + x - y) * Δ y = 0 := by
        have a := (isInput_uA h.right).test _ xG (by omega)
        have b := (isInput_uA h.left).test _ xF (by omega)
        unfold heat at a b
        simp only [hΔ, mul_sub, sum_sub_distrib, a, b, sub_self]
      rw [show D + x + 1 = D + (x + 1) by omega, sum_range_add,
        sum_eq_zero fun y hy => by rw [Δlow y (mem_range.mp hy), mul_zero], zero_add] at zero
      have : heat v x = (∑ y ∈ range (x + 1), hK (D + x - (D + y)) * Δ (D + y)) / Δ D := by
        unfold heat
        rw [sum_div]
        refine sum_congr rfl fun y hy => ?_
        have := mem_range.mp hy
        simp only [hv, ite_eq_left (show y ≤ e - D by omega),
          show D + x - (D + y) = x - y by omega, mul_div_assoc]
      rw [this, zero, zero_div]
  have value : ∀ k ≤ e - D, uA hW k = Δ (D + k) / Δ D := fun k hk => by
    rw [← congrFun (eq_uA hW isIn) k]
    simp only [hv, ite_eq_left hk]
  refine ⟨W, hW, hs, letters, value, fun j hj => ?_⟩
  have e1 : uS h.right * (uS h.left)⁻¹ = 1 + (uS h.right - uS h.left) * (uS h.left)⁻¹ := by
    rw [sub_mul, PowerSeries.mul_inv_cancel _ (constantCoeff_uS h.left)]
    ring
  have dvd : (PowerSeries.X : PowerSeries HField) ^ (e + 1)
      ∣ (uS h.right - uS h.left) - PowerSeries.X ^ D * (PowerSeries.C (Δ D) * uS hW) := by
    refine PowerSeries.X_pow_dvd_iff.2 fun k hk => ?_
    rw [map_sub, sub_eq_zero, PowerSeries.coeff_X_pow_mul']
    have l : coeff k (uS h.right - uS h.left) = Δ k := by
      simp only [uS, map_sub, PowerSeries.coeff_mk, hΔ]
    rw [l]
    split_ifs with c
    · rw [PowerSeries.coeff_C_mul, uS, PowerSeries.coeff_mk, value (k - D) (by omega),
        show D + (k - D) = k by omega, mul_div_cancel₀ _ ΔD]
    · exact Δlow k (by omega)
  have z := PowerSeries.X_pow_dvd_iff.1 (dvd.mul_right (uS h.left)⁻¹) (D + j) (by omega)
  rw [sub_mul, map_sub, sub_eq_zero, mul_assoc, mul_assoc] at z
  rw [e1, map_add, PowerSeries.coeff_one, ite_eq_right (by omega), zero_add, z, Nat.add_comm D j,
    PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_C_mul]

end SkewExistenceAyb.LagMarker
