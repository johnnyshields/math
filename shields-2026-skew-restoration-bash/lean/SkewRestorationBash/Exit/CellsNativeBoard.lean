/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryOneTailCalibration
import SkewRestorationBash.OrdinaryAsymmetricChart

/-!
# Native boards over the raw field from flag sets with nonnegative prefix height

`exists_ordinary_board_of_prefix` produces a board over `rawBeforePole w` in the physical coframe
field from two flag sets with equal cardinality and nonnegative prefix heights.  The inclusion
`positiveRawEmbedding` sends `rawBeforePole w` to `physicalRawMatrix (w + 1)`
(`one_tail_raw_before_pole_map`), so the board transports, with the same flags, to the field and
raw matrix of the exit.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

/-- Transport of a board along the inclusion of the physical coframe field. -/
noncomputable def OrdinaryGapBoard.toPhysical {w : ℕ} (B : OrdinaryGapBoard (rawBeforePole w)) :
    OrdinaryGapBoard (physicalRawMatrix (w + 1)) where
  rows := B.rows
  cols := B.cols
  inverse := B.inverse.map positiveRawEmbedding
  raw_mul_inverse := by
    have h := congrArg (fun M => M.map positiveRawEmbedding) B.raw_mul_inverse
    simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h
    rw [← one_tail_raw_before_pole_map w]
    exact h
  inverse_mul_raw := by
    have h := congrArg (fun M => M.map positiveRawEmbedding) B.inverse_mul_raw
    simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h
    rw [← one_tail_raw_before_pole_map w]
    exact h

/-- A board over the exit's raw matrix with prescribed flags, from nonnegative prefix height. -/
theorem exists_native_board_of_prefix {w : ℕ} (X Y : Finset ℤ) (hsq : X.card = Y.card)
    (hX : ∀ i ∈ X, 0 ≤ i ∧ i ≤ w) (hY : ∀ i ∈ Y, 0 ≤ i ∧ i ≤ w)
    (hheight : ∀ c, 0 ≤ SkewRibbonPeriod.height X Y c) :
    ∃ B : OrdinaryGapBoard (physicalRawMatrix (w + 1)), ∀ i : Fin (w + 1),
      (i ∈ B.rows ↔ (i.val : ℤ) ∈ X) ∧ (i ∈ B.cols ↔ (i.val : ℤ) ∈ Y) := by
  obtain ⟨B, hB⟩ := exists_ordinary_board_of_prefix X Y hsq hX hY hheight
  exact ⟨B.toPhysical, hB⟩

end SkewRestorationBash
