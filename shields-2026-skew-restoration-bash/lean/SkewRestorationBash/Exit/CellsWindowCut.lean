/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsBoardLastColumn
import SkewRestorationBash.Exit.CellsD0Facts
import SkewRestorationBash.Exit.CellsWindowRecognition

/-!
# A node of a run has the cut of the native terminal block

The normalized window of a free grid is the normalized inverse of a weak board.  When the window
difference `X` of the mate and the source vanishes in the last column at every output `b ≤ s` (the
offset `w - b` exceeds the ceiling), and the source board has a strict cut at `s` with a nonzero
corner, the raw inverse of the mate's board agrees with the source's in the last column up to `s`, so
it vanishes below `s` and equals the nonzero corner at `s`.  `gapBoard_cut_of_last_column` then gives
the strict cut of the mate's board at `s`.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

variable {w : ℕ}

theorem gaugeInv_diag (g : (PowerSeries CohField)ˣ) (hg0 : PowerSeries.constantCoeff (g : PowerSeries CohField) = 1)
    (b : Fin (w + 1)) :
    ((↑((capSeriesGauge w g)⁻¹) : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)) b b = 1 := by
  change Shields.toeplitzLower (fun k => PowerSeries.coeff k (↑g⁻¹ : PowerSeries CohField)) (w + 1) b b = 1
  rw [Shields.toeplitzLower_apply, if_pos (le_refl _)]
  simp only [Nat.sub_self]
  have := congrArg PowerSeries.constantCoeff g.inv_mul
  rw [map_mul, hg0, mul_one, map_one] at this
  rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem gauge_last_col (g : (PowerSeries CohField)ˣ)
    (hg0 : PowerSeries.constantCoeff (g : PowerSeries CohField) = 1)
    (P : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (b : Fin (w + 1)) :
    normalizedInverse (capSeriesGauge w g) P b (Fin.last w) =
      ∑ c : Fin (w + 1), ((↑((capSeriesGauge w g)⁻¹) : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)) b c *
        P c (Fin.last w) := by
  unfold normalizedInverse
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last w)]
  · rw [Matrix.mul_apply]
    have : ((capSeriesGauge w g : (Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)ˣ) :
        Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (Fin.last w) (Fin.last w) = 1 := by
      change Shields.toeplitzLower (fun k => PowerSeries.coeff k (g : PowerSeries CohField)) (w + 1)
        (Fin.last w) (Fin.last w) = 1
      rw [Shields.toeplitzLower_apply, if_pos (le_refl _)]
      simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hg0
    rw [this, mul_one]
  · intro c _ hc
    have : c < Fin.last w := lt_of_le_of_ne (Fin.le_last c) hc
    rw [gauge_upper_zero g c (Fin.last w) this, mul_zero]
  · simp

/-- **Equal normalized last columns up to `s` give equal raw last columns up to `s`.** -/
theorem last_col_eq_of_normalized (g : (PowerSeries CohField)ˣ)
    (hg0 : PowerSeries.constantCoeff (g : PowerSeries CohField) = 1)
    (P P' : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (s : ℕ)
    (h : ∀ b : Fin (w + 1), b.val ≤ s →
      normalizedInverse (capSeriesGauge w g) P b (Fin.last w) =
        normalizedInverse (capSeriesGauge w g) P' b (Fin.last w)) :
    ∀ b : Fin (w + 1), b.val ≤ s → P b (Fin.last w) = P' b (Fin.last w) := by
  intro b
  induction' hb : b.val using Nat.strong_induction_on with k ih generalizing b
  intro hks
  have hh := h b (hb ▸ hks)
  rw [gauge_last_col g hg0, gauge_last_col g hg0] at hh
  have hsum : ∑ c : Fin (w + 1), ((↑((capSeriesGauge w g)⁻¹) : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)) b c *
      (P c (Fin.last w) - P' c (Fin.last w)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hh
  rw [Finset.sum_eq_single b] at hsum
  · rw [gaugeInv_diag g hg0, one_mul] at hsum
    exact sub_eq_zero.mp hsum
  · intro c _ hcb
    by_cases hlt : c < b
    · have hck : c.val < k := by rw [← hb]; exact hlt
      have := ih c.val hck c rfl (by omega)
      rw [this, sub_self, mul_zero]
    · have : b < c := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hcb)
      rw [gauge_inv_upper_zero g b c this, zero_mul]
  · simp

/-- **The mate's board has the source's last column up to `s`.** -/
theorem board_last_col_of_ceiling (g : (PowerSeries CohField)ˣ)
    (hg0 : PowerSeries.constantCoeff (g : PowerSeries CohField) = 1)
    (WH WF : OrdinaryGapBoard (physicalRawMatrix (w + 1))) (s : ℕ)
    (h : ∀ b : Fin (w + 1), b.val ≤ s →
      normalizedInverse (capSeriesGauge w g) WH.physicalInverse b (Fin.last w) =
        normalizedInverse (capSeriesGauge w g) WF.physicalInverse b (Fin.last w))
    (hFcut : ∀ b : Fin (w + 1), b.val < s → WF.physicalInverse b (Fin.last w) = 0)
    (b0 : Fin (w + 1)) (hb0 : b0.val = s) (hF0 : WF.physicalInverse b0 (Fin.last w) ≠ 0) :
    Fin.last w ∈ WH.rows ∧ (∀ b : Fin (w + 1), b.val < s → WH.physicalInverse b (Fin.last w) = 0) ∧
      WH.physicalInverse b0 (Fin.last w) ≠ 0 := by
  have heq := last_col_eq_of_normalized g hg0 _ _ s h
  have hb0' : WH.physicalInverse b0 (Fin.last w) = WF.physicalInverse b0 (Fin.last w) :=
    heq b0 (by omega)
  refine ⟨?_, fun b hb => ?_, by rw [hb0']; exact hF0⟩
  · by_contra hr
    apply hF0
    rw [← hb0']
    exact WH.input_absent hr
  · rw [heq b hb.le, hFcut b hb]

end SkewRestorationBash
