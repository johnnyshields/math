/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairReflect.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Operators.HeadBorder
import SkewRestorationClock.Operators.SpanHeadAbs
import SkewRestorationClock.Compensation.Comp2PairSource

/-!
# `lem:native-pair`: the reflection of the matrix `K`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`eq:operators`): "The two \(\mathcal K\)'s are transposes in the antidiagonal."

`kBoard m L H = M_{1/U} L M_{1/U'}` with `U = unitU m L H`, `U' = unitU m (antiT L) H` is the matrix
`K` of the board `L`.  `antiT_kBoard`: the antidiagonal transpose of `K` of `L` is `K` of the turned
board `antiT L`.  `blk_kBoard_antiT`: at a window, the block of `K` of the turned board at the
reflected window is the antidiagonal transpose of the block of `K` of the board.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries SkewRestorationClock.Operators

section

variable {K : Type*} [Field K] {m : ℕ}

/-- **The matrix `K = M_{1/U} L M_{1/U'}` of a board.** -/
noncomputable def kBoard (m : ℕ) (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H : K⟦X⟧) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
  mulMat m (unitU m L H)⁻¹ * L * mulMat m (unitU m (antiT L) H)⁻¹

/-- **The two `K`'s are antidiagonal transposes.** -/
theorem antiT_kBoard (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H : K⟦X⟧) :
    antiT (kBoard m L H) = kBoard m (antiT L) H := by
  unfold kBoard
  rw [antiT_mul, antiT_mul, antiT_mulMat, antiT_mulMat, antiT_antiT, Matrix.mul_assoc]

/-- **The block of `K` of the turned board at the reflected window is the turn of the block.** -/
theorem blk_kBoard_antiT (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H : K⟦X⟧) {a a' ℓ : ℕ}
    (h : a + ℓ + a' = m + 1) :
    blk (kBoard m (antiT L) H) a' a' ℓ = antiT (blk (kBoard m L H) a a ℓ) := by
  rw [← antiT_kBoard, blk_antiT _ h]

/-- **The head block of `K` is `M_{1/U} L_win M_{1/U'}`** for a board with cuts at the window. -/
theorem blk_kBoard_eq (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H : K⟦X⟧) {a w : ℕ}
    (hw : a + (w + 1) ≤ m + 1) (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1)))
    (hU : PowerSeries.constantCoeff (unitU m L H) ≠ 0)
    (hU' : PowerSeries.constantCoeff (unitU m (antiT L) H) ≠ 0) :
    blk (kBoard m L H) a a (w + 1) =
      mulMat w (unitU m L H)⁻¹ * blk L a a (w + 1) * mulMat w (unitU m (antiT L) H)⁻¹ := by
  have hHU : ((unitU m L H) * (unitU m (antiT L) H))⁻¹ * unitU m L H =
      (unitU m (antiT L) H)⁻¹ := by
    rw [PowerSeries.mul_inv_rev, mul_assoc, PowerSeries.inv_mul_cancel _ hU, mul_one]
  have hk : kBoard m L H = projOpOf L ((unitU m L H * unitU m (antiT L) H)⁻¹) (unitU m L H) := by
    unfold kBoard projOpOf
    rw [hHU]
  rw [hk, blk_projOpOf_local L _ _ hw hc1 hc2 (unitU m L H) (fun _ _ => rfl) hU]
  unfold projOpOf
  rw [hHU]

end

/-- **First row only in both readings is a multiple of `E_{0w}`.**  If `D` has only a first row and
its antidiagonal transpose has only a first row, then `D` is its `(0, w)` entry times the unit
`E_{0w}`.  Use: the difference of the two neutral matrices `K` of one reading has a first row only,
and its turn is the corresponding difference in the other reading. -/
theorem eq_unit_of_firstRow_antiT {R : Type*} [Ring R] {w : ℕ}
    (D : Matrix (Fin (w + 1)) (Fin (w + 1)) R) (h1 : ∀ i j, i ≠ 0 → D i j = 0)
    (h2 : ∀ i j, i ≠ 0 → antiT D i j = 0) (i j : Fin (w + 1)) :
    D i j = if i = 0 ∧ j = Fin.last w then D 0 (Fin.last w) else 0 := by
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = Fin.last w
    · subst hj; simp
    · have hr : j.rev ≠ 0 := fun h => hj (by simpa using congrArg Fin.rev h)
      have := h2 j.rev (Fin.last w) hr
      rw [antiT_apply] at this
      simp only [Fin.rev_rev, Fin.rev_last] at this
      simpa [hj] using this
  · simp [h1 i j hi, hi]

end SkewRestorationClock.Compensation
