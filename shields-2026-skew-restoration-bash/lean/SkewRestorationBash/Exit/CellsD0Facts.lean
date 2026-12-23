/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsBoardCut
import SkewRestorationBash.Exit.FrameTurnGauge
import SkewRestorationBash.Exit.OneTailTerminalFirstRow
import SkewRestorationBash.Exit.CellsZeroCut

/-!
# The zero-reference difference `D_0`

For the two native reads whose zero boards are half-turns of each other, `D_0 = N.zeroModel - O.zeroModel`
has zero top-right corner when both zero boards are nonspanning, has its last column supported on the
last square components of the two boards, and is sent to `-D_0` by the frame turn.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

section D0

variable {w : ℕ}

theorem gauge_lower (g : (PowerSeries CohField)ˣ) :
    ((capSeriesGauge w g : (Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)ˣ) :
      Matrix (Fin (w + 1)) (Fin (w + 1)) CohField).IsLowerTriangular := by
  intro a b hab
  change Shields.toeplitzLower (fun k => PowerSeries.coeff k (g : PowerSeries CohField)) (w + 1) a b = 0
  rw [Shields.toeplitzLower_apply, ite_eq_right (not_le.mpr (show a.val < b.val from hab))]

theorem gauge_inv_lower (g : (PowerSeries CohField)ˣ) :
    ((↑((capSeriesGauge w g)⁻¹) : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)).IsLowerTriangular := by
  intro a b hab
  change Shields.toeplitzLower (fun k => PowerSeries.coeff k (↑g⁻¹ : PowerSeries CohField)) (w + 1) a b = 0
  rw [Shields.toeplitzLower_apply, ite_eq_right (not_le.mpr (show a.val < b.val from hab))]

theorem gauge_upper_zero (g : (PowerSeries CohField)ˣ) (a b : Fin (w + 1)) (h : a < b) :
    ((capSeriesGauge w g : (Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)ˣ) :
      Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) a b = 0 := gauge_lower g h

theorem gauge_inv_upper_zero (g : (PowerSeries CohField)ˣ) (a b : Fin (w + 1)) (h : a < b) :
    ((↑((capSeriesGauge w g)⁻¹) : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)) a b = 0 :=
  gauge_inv_lower g h

theorem normalized_corner (g : (PowerSeries CohField)ˣ) (P : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hg : PowerSeries.constantCoeff (g : PowerSeries CohField) = 1) :
    normalizedInverse (capSeriesGauge w g) P 0 (Fin.last w) = P 0 (Fin.last w) := by
  have h1 : ((↑((capSeriesGauge w g)⁻¹) : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)) 0 0 = 1 := by
    change Shields.toeplitzLower (fun k => PowerSeries.coeff k (↑g⁻¹ : PowerSeries CohField)) (w + 1) 0 0 = 1
    rw [Shields.toeplitzLower_apply, if_pos (le_refl _)]
    simp only [Fin.val_zero, Nat.sub_self]
    have := congrArg PowerSeries.constantCoeff g.inv_mul
    rw [map_mul, hg, mul_one, map_one] at this
    rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have h2 : ((capSeriesGauge w g : (Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)ˣ) :
      Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (Fin.last w) (Fin.last w) = 1 := by
    change Shields.toeplitzLower (fun k => PowerSeries.coeff k (g : PowerSeries CohField)) (w + 1)
      (Fin.last w) (Fin.last w) = 1
    rw [Shields.toeplitzLower_apply, if_pos (le_refl _)]
    simp only [Nat.sub_self]
    rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  unfold normalizedInverse
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last w)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (w + 1))]
    · rw [h1, h2]; ring
    · intro a _ ha
      have : (0 : Fin (w + 1)) < a := Fin.pos_iff_ne_zero.mpr ha
      rw [gauge_inv_upper_zero g 0 a this, zero_mul]
    · simp
  · intro b _ hb
    have : b < Fin.last w := lt_of_le_of_ne (Fin.le_last b) hb
    rw [gauge_upper_zero g b (Fin.last w) this, mul_zero]
  · simp

theorem normalized_last_col_support (g : (PowerSeries CohField)ˣ)
    (P : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (L : ℕ)
    (hP : ∀ b : Fin (w + 1), b.val + L < w → P b (Fin.last w) = 0)
    (a : Fin (w + 1)) (ha : a.val + L < w) :
    normalizedInverse (capSeriesGauge w g) P a (Fin.last w) = 0 := by
  unfold normalizedInverse
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last w)]
  · rw [Matrix.mul_apply, Finset.sum_eq_zero, zero_mul]
    intro c _
    by_cases hca : c ≤ a
    · have : c.val + L < w := by have : c.val ≤ a.val := hca; omega
      rw [hP c this, mul_zero]
    · have : a < c := lt_of_not_ge hca
      rw [gauge_inv_upper_zero g a c this, zero_mul]
  · intro b _ hb
    have : b < Fin.last w := lt_of_le_of_ne (Fin.le_last b) hb
    rw [gauge_upper_zero g b (Fin.last w) this, mul_zero]
  · simp

/-- **The zero-reference difference `D_0` of the two native reads.** -/
theorem D0_facts (N O : H8NativeRead w)
    (hg0 : PowerSeries.constantCoeff (N.gauge : PowerSeries CohField) = 1)
    (hh0 : PowerSeries.constantCoeff (O.gauge : PowerSeries CohField) = 1)
    (hturn : ordinaryCapTurn O.zero.physicalInverse = N.zero.physicalInverse)
    (hzN : 0 ∉ N.zero.cols ∨ Fin.last w ∉ N.zero.rows ∨ N.zero.HasZeroCut)
    (hzO : 0 ∉ O.zero.cols ∨ Fin.last w ∉ O.zero.rows ∨ O.zero.HasZeroCut) :
    (N.zeroModel - O.zeroModel) 0 (Fin.last w) = 0 ∧
    (∃ L ≤ w, ∀ a : Fin (w + 1), a.val + L < w →
      (N.zeroModel - O.zeroModel) a (Fin.last w) = 0) ∧
    ordinaryCapFrameTurn O.gauge N.gauge (N.zeroModel - O.zeroModel) =
      -(N.zeroModel - O.zeroModel) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.sub_apply]
    unfold H8NativeRead.zeroModel
    rw [normalized_corner _ _ hg0, normalized_corner _ _ hh0,
      ordinary_weak_zero_raw_corner N.zero (physical_raw_lower w) hzN,
      ordinary_weak_zero_raw_corner O.zero (physical_raw_lower w) hzO, sub_zero]
  · obtain ⟨LN, hLN, hN⟩ := gapBoard_last_col_support N.zero
    obtain ⟨LO, hLO, hO⟩ := gapBoard_last_col_support O.zero
    refine ⟨max LN LO, max_le hLN hLO, fun a ha => ?_⟩
    rw [Matrix.sub_apply]
    unfold H8NativeRead.zeroModel
    rw [normalized_last_col_support N.gauge _ LN hN a (by have := le_max_left LN LO; omega),
      normalized_last_col_support O.gauge _ LO hO a (by have := le_max_right LN LO; omega), sub_zero]
  · have hN : ordinaryCapFrameTurn O.gauge N.gauge N.zeroModel = O.zeroModel := by
      unfold H8NativeRead.zeroModel
      rw [ordinary_cap_frame_turn_normalized O.gauge N.gauge N.zero.physicalInverse, ← hturn]
      rw [cap_turn_turn']
    have hO : ordinaryCapFrameTurn O.gauge N.gauge O.zeroModel = N.zeroModel := by
      rw [← hN, frame_turn_frame_turn]
    have hneg : ordinaryCapFrameTurn O.gauge N.gauge (-O.zeroModel) = -N.zeroModel := by
      rw [← neg_one_smul CohField O.zeroModel, frame_turn_smul, hO, neg_one_smul]
    rw [sub_eq_add_neg, frame_turn_add, hN, hneg]
    abel

end D0

end SkewRestorationBash
