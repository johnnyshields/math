/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Layers.StoppedUnion
import SkewExistenceAyb.Boundary.NativeSupport

/-!
# Weak heads

A weak head of width `c` at `a` is a balanced interval `[a, a + c]` between cuts.  Its labels are
the inputs on it and the absent tests.  When the labels of `G` differ from those of `F` by one
gain (and so one loss), the union of the two words has excess one, which is the excess used by
`lem:stopped-power` and by `lem:cap-input`.
-/

namespace SkewExistenceAyb.Layers

open SkewGluing SkewRestorationClock.Words Finset
open PowerSeries (coeff)

/-- The number of labels of `G` at `p` which are not labels of `F`: an input gained, or a test
lost. -/
def gain (F G : Diagram) (p : ℕ) : ℕ :=
  (if p ∈ boundaryY G ∧ p ∉ boundaryY F then 1 else 0)
    + if p ∈ boundaryX F ∧ p ∉ boundaryX G then 1 else 0

/-- The height is the running sum of the two supports. -/
theorem height_interval {F : Diagram} (hF : IsConnectedSkew F) {a e : ℕ} (ha : 1 ≤ a)
    (h : a + e ≤ span F) :
    heightB F (a + e) = heightB F (a - 1)
      + ∑ i ∈ range (e + 1), ((if a + i ∈ boundaryY F then (1 : ℤ) else 0)
        - if a + i ∈ boundaryX F then 1 else 0) := by
  have cw := closedWord_wordX_wordY hF
  have split : a + e + 1 = (a - 1 + 1) + (e + 1) := by omega
  unfold heightB wordHeight
  rw [split, sum_range_add]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [show a - 1 + 1 + i = a + i by omega]
  have b := cw.binary_le (k := a + i) (by omega)
  unfold boundaryY boundaryX
  simp only [mem_filter, mem_range, show a + i < span F + 1 by omega, true_and]
  rcases b with ⟨x | x, y | y⟩ <;> simp [x, y]

/-- **Excess one at the stop.**  With cuts of `F` before `a` and at `a + e`, one gain of `G` on
`[a, a + e]`, and no common test at `a`, the union has excess one through `e`. -/
theorem excess_one {F G : Diagram} (hF : IsConnectedSkew F) {a e : ℕ} (ha : 1 ≤ a)
    (h : a + e ≤ span F) (cut : heightB F (a - 1) = 1) (cut' : heightB F (a + e) = 1)
    (one : ∑ i ∈ range (e + 1), gain F G (a + i) = 1)
    (head : ¬(a ∈ boundaryX F ∧ a ∈ boundaryX G)) :
    (unionInputs F G a e).card = (commonTests F G a e).card + 1 := by
  have bal := height_interval hF ha h
  rw [cut, cut'] at bal
  have cY : ((unionInputs F G a e).card : ℤ) = ∑ i ∈ range (e + 1),
      (if a + i ∈ boundaryY F ∨ a + i ∈ boundaryY G then (1 : ℤ) else 0) := by
    unfold unionInputs
    rw [card_filter, Nat.cast_sum]
    exact sum_congr rfl fun i _ => by split_ifs <;> simp
  have cX : ((commonTests F G a e).card : ℤ) = ∑ i ∈ range (e + 1),
      (if a + i ∈ boundaryX F ∧ a + i ∈ boundaryX G then (1 : ℤ) else 0) := by
    unfold commonTests
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [if_neg (fun c => absurd c.1 (by omega)), Nat.cast_zero, if_neg]
      simpa using head
    · have : 1 ≤ i := hi
      simp only [this, true_and]
      split_ifs <;> simp
  have key : ∀ i ∈ range (e + 1),
      (if a + i ∈ boundaryY F ∨ a + i ∈ boundaryY G then (1 : ℤ) else 0)
        - (if a + i ∈ boundaryX F ∧ a + i ∈ boundaryX G then 1 else 0)
      = ((if a + i ∈ boundaryY F then (1 : ℤ) else 0) - if a + i ∈ boundaryX F then 1 else 0)
        + (gain F G (a + i) : ℤ) := by
    intro i _
    unfold gain
    by_cases h1 : a + i ∈ boundaryY F <;> by_cases h2 : a + i ∈ boundaryY G <;>
      by_cases h3 : a + i ∈ boundaryX F <;> by_cases h4 : a + i ∈ boundaryX G <;>
      simp [h1, h2, h3, h4]
  have total := sum_congr rfl key
  rw [sum_sub_distrib, sum_add_distrib, ← cY, ← cX, ← Nat.cast_sum, one] at total
  omega

/-- The excess one from the head alone, the following letters being literal. -/
theorem gain_of_literal {F G : Diagram} {a w e : ℕ} (hwe : w ≤ e)
    (one : ∑ i ∈ range (w + 1), gain F G (a + i) = 1)
    (literal : ∀ i, w < i → i ≤ e → (a + i ∈ boundaryY F ↔ a + i ∈ boundaryY G) ∧
      (a + i ∈ boundaryX F ↔ a + i ∈ boundaryX G)) :
    ∑ i ∈ range (e + 1), gain F G (a + i) = 1 := by
  refine (sum_subset (range_mono (Nat.succ_le_succ hwe)) fun i hi hi' => ?_).symm.trans one
  rw [mem_range] at hi hi'
  obtain ⟨y, x⟩ := literal i (by omega) (by omega)
  unfold gain
  rw [if_neg (fun c => c.2 (y.2 c.1)), if_neg (fun c => c.2 (x.1 c.1))]
  rfl

/-- **`lem:stopped-power` from the weak head.**  `F` and `G` carry a weak head of width `w` at
`a`, `G` with one gain over `F` on it, the letters after it through the stop at `a + e` are
literal, `F` is cut before `a` and at the stop, and `s ≤ e < D + w`.  Then the union with the
same continuation, capped by a fall, is a connected word whose input is `T U_F` through `s`. -/
theorem stopped_power_weak {F G : Diagram} (hF : IsConnectedSkew F) (hG : IsConnectedSkew G)
    (D a w s e : ℕ) (ℓ : ℕ+) (hℓ : (ℓ : ℕ) = a + w) (B : HField)
    (T : PowerSeries HField) (hB : B ≠ 0) (hT : coeff 0 T = 1) (hsD : s < D)
    (lag : ∀ k < D, uA hG k = uA hF k)
    (cut : ∀ k < a, coeff k (qS hF ℓ) = 0)
    (low : ∀ k < a, coeff k (qS hG ℓ - qS hF ℓ) = 0)
    (series : ∀ i ≤ s, coeff (a + i) (qS hG ℓ - qS hF ℓ) = B * coeff i T)
    (hse : s ≤ e) (hwe : w ≤ e) (heD : e < D + w) (hFe : a + e < span F) (hGe : a + e < span G)
    (before : heightB F (a - 1) = 1) (stop : heightB F (a + e) = 1)
    (one : ∑ i ∈ range (w + 1), gain F G (a + i) = 1)
    (literal : ∀ i, w < i → i ≤ e → (a + i ∈ boundaryY F ↔ a + i ∈ boundaryY G) ∧
      (a + i ∈ boundaryX F ↔ a + i ∈ boundaryX G)) :
    ∃ (W : Diagram) (hW : IsConnectedSkew W), span W = e + 1 ∧ Stopped F G W a ∧
      (∀ k ≤ e, k ∈ boundaryY W ↔ a + k ∈ boundaryY F ∨ a + k ∈ boundaryY G) ∧
      (∀ k, 1 ≤ k → k ≤ e →
        (k ∈ boundaryX W ↔ a + k ∈ boundaryX F ∧ a + k ∈ boundaryX G)) ∧
      ∀ k ≤ s, uA hW k = coeff k (T * uS hF) := by
  have a1 : 1 ≤ a := by
    by_contra h
    have a0 : a = 0 := by omega
    have h0 := series 0 (Nat.zero_le _)
    rw [a0, hT, mul_one, add_zero] at h0
    apply hB
    rw [← h0, map_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have z : ∀ {A : Diagram} (hA : IsConnectedSkew A),
        PowerSeries.constantCoeff (qS hA ℓ) = 0 := fun hA => by
      rw [qS, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply (dS ℓ (uS hA)), dS,
        PowerSeries.coeff_mk, uS, PowerSeries.coeff_mk, uA_zero, dh_one, zero_mul]
    rw [z, z, sub_zero]
  have head : ¬(a ∈ boundaryX F ∧ a ∈ boundaryX G) := by
    rintro ⟨x, y⟩
    obtain ⟨q, q0, -, -, test⟩ :=
      deriv_solution hF hG D a w s ℓ hℓ B T hB hT hsD lag cut low series
    have h := test 0 (by omega) x (by omega) y (by omega)
    rw [heat, sum_range_one, q0, mul_one] at h
    exact one_ne_zero ((show hK (0 - 0) = 1 by simp [hK]).symm.trans h)
  have proper : ∀ m, 1 ≤ m → m ≤ e → a + m ∈ boundaryX F → a + m ∈ boundaryX G →
      a + m ≠ span F ∧ a + m ≠ span G := fun m _ hm _ _ => ⟨by omega, by omega⟩
  exact stopped_power_union hF hG D a w s e ℓ hℓ B T hB hT hsD lag cut low series hse heD proper
    (excess_one hF a1 hFe.le before stop (gain_of_literal hwe one literal) head)

end SkewExistenceAyb.Layers
