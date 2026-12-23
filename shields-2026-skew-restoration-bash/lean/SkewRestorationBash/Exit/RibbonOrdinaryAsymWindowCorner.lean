/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinarySeatGeometry
import SkewRestorationBash.OrdinaryUnitSeat
import SkewRestorationBash.PhysicalRawShift
import SkewRestorationBash.EmbeddedInverse

/-!
# The corner of a normalized window is the raw corner

Conjugating by a unit lower triangular Toeplitz gauge fixes the extreme corner of a matrix.  At an
interior window with both cuts, the corner of the normalized window is therefore the raw corner of
the negative inverse.
-/

open scoped Matrix

namespace SkewRestorationBash

/-- The Toeplitz gauge normalization fixes the extreme corner. -/
theorem normalized_toeplitz_gauge_corner {K : Type*} [CommRing K] {w : ℕ} (g : ℕ → K)
    (hg : g 0 = 1) (P : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    normalizedInverse (toeplitzGaugeUnit (w + 1) hg) P 0 (Fin.last w) = P 0 (Fin.last w) := by
  change (Shields.toeplitzLower (Shields.recipCoeff g) (w + 1) * P *
    Shields.toeplitzLower g (w + 1)) 0 (Fin.last w) = _
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last w)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (w + 1))]
    · simp [Shields.toeplitzLower_apply, hg]
    · intro b _ hb
      have : ¬ (b.val ≤ (0 : Fin (w + 1)).val) := fun h' => hb (Fin.ext (by simpa using h'))
      simp [Shields.toeplitzLower_apply, this, hb]
    · simp
  · intro b _ hb
    have : ¬ (w ≤ b.val) := by
      intro h'
      apply hb
      exact Fin.ext (by have := b.isLt; simp only [Fin.val_last]; omega)
    simp [Shields.toeplitzLower_apply, this]
  · simp

/-- At an interior window with both cuts, the corner of the normalized window is the raw
corner. -/
theorem normalized_window_corner {K : Type*} [CommRing K] {N a w : ℕ}
    (W : Matrix (Fin N) (Fin N) K) (h : a + (w + 1) ≤ N) (g : ℕ → K) (hg : g 0 = 1)
    (hl : ordinarySeatCut W a) (hr : ordinarySeatCut W (a + (w + 1))) :
    (normalizedInverse (toeplitzGaugeUnit N hg) W) (strideWindow h 0)
        (strideWindow h (Fin.last w)) =
      W (strideWindow h 0) (strideWindow h (Fin.last w)) := by
  have hwin := ordinary_normalized_window W h g hg hl hr
  have h1 := congrFun (congrFun hwin 0) (Fin.last w)
  simp only [Matrix.submatrix_apply] at h1
  rw [h1, normalized_toeplitz_gauge_corner]
  rfl

end SkewRestorationBash
