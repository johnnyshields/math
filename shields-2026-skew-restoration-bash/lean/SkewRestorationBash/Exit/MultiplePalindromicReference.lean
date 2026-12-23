/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleReflectedRun

/-!
# The reference window is its own mirror

The unnormalized window block of a board depends only on the labels of the window: two
`ResidueChildWindow`s with the same labels `(r, s)` have the same child inverse, since each inverts
`H.submatrix r s` for the same raw matrix `H`.  So the reflected normalized block of the reference
board at the mirrored window is the reversed transpose of the forward window block at *any* window
with the same labels, in particular at the run's own window: this is the palindromic reference
`F₂ = C⁻¹ P^* C` of `hrefl_of_node`.  The input is that the windows at the start and at the mirrored
start carry the same labels, which is the periodicity of the native flags.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCornerDescent.Matrix

variable {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
  (c : SelectedCoordinate X hX)

/-- Windows with the same labels have the same child inverse. -/
theorem childInverse_eq_of_same_labels {N M d : ℕ} {I I₀ J : Type*}
    [Fintype I] [Fintype I₀] [Fintype J] [DecidableEq I] [DecidableEq I₀] [DecidableEq J]
    {r s : J ↪ Fin d} (W : ResidueChildWindow c N d I J r s)
    (W' : ResidueChildWindow c M d I₀ J r s) : W.childInverse = W'.childInverse := by
  let H := (residuePhysicalRawMatrix c d).submatrix r s
  obtain ⟨h1, h1', -⟩ := W.child_receipt
  obtain ⟨h2, -, -⟩ := W'.child_receipt
  calc W.childInverse = W.childInverse * (H * W'.childInverse) := by rw [h2, Matrix.mul_one]
    _ = (W.childInverse * H) * W'.childInverse := (Matrix.mul_assoc _ _ _).symm
    _ = W'.childInverse := by rw [h1', Matrix.one_mul]

/-- **The reflected reference block at the mirrored window.**  Let `U` be a window of the reference
board (ambient `Fin (N+1)`) at start `a` with labels `(r, s)`, and `U'` a window with the same labels
(the run's window).  The normalized block of the reversed transpose of `U`'s board at the mirrored
start, in any lower triangular gauge `Gr` with window gauge `Cw`, is `Cw⁻¹ (P_{U'})^* Cw`, where
`P_{U'}` is the window block of the board of `U'`. -/
theorem reference_reflected_window {N M d : ℕ} {I I₀ J : Type*}
    [Fintype I] [Fintype I₀] [Fintype J] [DecidableEq I] [DecidableEq I₀] [DecidableEq J]
    {r s : J ↪ Fin (d + 1)} (U : ResidueChildWindow c (N + 1) (d + 1) I J r s)
    (U' : ResidueChildWindow c M (d + 1) I₀ J r s)
    (Gr : (Matrix (Fin (N + 1)) (Fin (N + 1)) (OtherField c.top))ˣ)
    (hGr : (↑Gr : Matrix (Fin (N + 1)) (Fin (N + 1)) (OtherField c.top)).IsLowerTriangular)
    (hw' : (N + 1 - (U.start + (d + 1))) + (d + 1) ≤ N + 1) :
    (normalizedInverse Gr (U.negative.transpose.submatrix Fin.rev Fin.rev)).submatrix
        (strideWindow hw') (strideWindow hw') =
      (↑(regularWindowGauge hw' Gr hGr)⁻¹ : Matrix (Fin (d + 1)) (Fin (d + 1)) (OtherField c.top)) *
        revConj (embeddedNegativeInverse r s U'.childInverse) *
        (↑(regularWindowGauge hw' Gr hGr) : Matrix (Fin (d + 1)) (Fin (d + 1)) (OtherField c.top)) := by
  rw [normalized_window_halfTurn U.fits U.negative U.negative_cuts.1 U.negative_cuts.2 Gr hGr hw',
    U.child_receipt.2.2, childInverse_eq_of_same_labels c U U']

end SkewRestorationBash
