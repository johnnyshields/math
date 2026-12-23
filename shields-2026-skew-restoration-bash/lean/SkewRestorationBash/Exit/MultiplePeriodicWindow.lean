/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleReadings
import SkewRestorationBash.Exit.MultipleWindowFlags
import SkewRestorationBash.SameChildWindowRelabel

/-!
# Windows with the same labels have the same normalized block in a Toeplitz gauge

Two complete windows of the residue field with the same child labels `(r, s)` have the same raw
block `H = (raw_{d+1}).submatrix r s`, so the same full child inverse.  In a Toeplitz gauge with the
same series, the normalized block of the board on the window is `G_w^{-1} · embedded(−H^{-1}) · G_w`
with `G_w` the Toeplitz gauge of that series, whatever the window's position and the ambient size.
So the reference blocks of a periodic native probe are the same at every grid.
-/

open scoped Matrix

namespace SkewRestorationBash

open Shields SkewCornerDescent.Matrix

section Periodic

variable {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y}
  (c : SelectedCoordinate Y hY)

/-- The restriction of a Toeplitz gauge to a window is the Toeplitz gauge of the same series. -/
theorem regularWindowGauge_toeplitzUnit {N d : ℕ} {a : ℕ} (h : a + d ≤ N) (g : ℕ → OtherField c.top)
    (g0 : g 0 = 1) :
    regularWindowGauge h (toeplitzGaugeUnit N g0) (toeplitzGaugeUnit_lower g0) =
      toeplitzGaugeUnit d g0 := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change (toeplitzLower g N).submatrix (strideWindow h) (strideWindow h) i j = toeplitzLower g d i j
  simp only [Matrix.submatrix_apply, toeplitzLower_apply]
  change (if a + j.val ≤ a + i.val then g (a + i.val - (a + j.val)) else 0) =
    (if j.val ≤ i.val then g (i.val - j.val) else 0)
  by_cases hji : j.val ≤ i.val
  · rw [if_pos (by omega), if_pos hji]; congr 1; omega
  · rw [if_neg (by omega), if_neg hji]

/-- Two full inverses of the same raw block coincide. -/
theorem childInverse_unique {N N' d : ℕ} {I I' J : Type*} [Fintype I] [Fintype I'] [Fintype J]
    [DecidableEq I] [DecidableEq I'] [DecidableEq J] {r s : J ↪ Fin (d + 1)}
    (W : ResidueChildWindow c N (d + 1) I J r s) (W' : ResidueChildWindow c N' (d + 1) I' J r s) :
    W.childInverse = W'.childInverse := by
  obtain ⟨h1, h2, -⟩ := W.child_receipt
  obtain ⟨h1', h2', -⟩ := W'.child_receipt
  calc W.childInverse = W.childInverse * 1 := (Matrix.mul_one _).symm
    _ = W.childInverse * (_ * W'.childInverse) := by rw [h1']
    _ = (W.childInverse * _) * W'.childInverse := (Matrix.mul_assoc _ _ _).symm
    _ = W'.childInverse := by rw [h2, Matrix.one_mul]

/-- **The periodic native window block.**  For two windows with the same child labels, the normalized
blocks of their boards in Toeplitz gauges of the same series agree. -/
theorem normalized_window_block_eq {N N' d : ℕ} {I I' J : Type*} [Fintype I] [Fintype I']
    [Fintype J] [DecidableEq I] [DecidableEq I'] [DecidableEq J] {r s : J ↪ Fin (d + 1)}
    (W : ResidueChildWindow c N (d + 1) I J r s) (W' : ResidueChildWindow c N' (d + 1) I' J r s)
    (g : ℕ → OtherField c.top) (g0 : g 0 = 1) :
    (normalizedInverse (toeplitzGaugeUnit N g0) W.negative).submatrix
        (strideWindow W.fits) (strideWindow W.fits) =
      (normalizedInverse (toeplitzGaugeUnit N' g0) W'.negative).submatrix
        (strideWindow W'.fits) (strideWindow W'.fits) := by
  rw [normalized_regular_window W.fits _ _ (toeplitzGaugeUnit_lower g0) W.negative_cuts.1
      W.negative_cuts.2,
    normalized_regular_window W'.fits _ _ (toeplitzGaugeUnit_lower g0) W'.negative_cuts.1
      W'.negative_cuts.2,
    regularWindowGauge_toeplitzUnit c W.fits g g0, regularWindowGauge_toeplitzUnit c W'.fits g g0]
  obtain ⟨-, -, hw⟩ := W.child_receipt
  obtain ⟨-, -, hw'⟩ := W'.child_receipt
  rw [hw, hw', childInverse_unique c W W']

/-- **The periodic native window block, for windows with matched labels.**  If a bijection `e` of
the child labels carries the row and column positions of one window to those of the other, the
normalized blocks agree. -/
theorem normalized_window_block_eq_of_equiv {N N' d : ℕ} {I I' J J' : Type*} [Fintype I]
    [Fintype I'] [Fintype J] [Fintype J'] [DecidableEq I] [DecidableEq I'] [DecidableEq J]
    [DecidableEq J'] {r s : J ↪ Fin (d + 1)} {r' s' : J' ↪ Fin (d + 1)}
    (W : ResidueChildWindow c N (d + 1) I J r s) (W' : ResidueChildWindow c N' (d + 1) I' J' r' s')
    (e : J ≃ J') (hr : ∀ j, r j = r' (e j)) (hs : ∀ j, s j = s' (e j))
    (g : ℕ → OtherField c.top) (g0 : g 0 = 1) :
    (normalizedInverse (toeplitzGaugeUnit N g0) W.negative).submatrix
        (strideWindow W.fits) (strideWindow W.fits) =
      (normalizedInverse (toeplitzGaugeUnit N' g0) W'.negative).submatrix
        (strideWindow W'.fits) (strideWindow W'.fits) :=
  normalized_window_block_eq c W (W'.relabel e hr hs) g g0

end Periodic

end SkewRestorationBash
