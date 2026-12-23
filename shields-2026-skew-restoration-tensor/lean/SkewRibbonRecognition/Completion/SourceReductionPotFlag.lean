-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionPotFlag.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionPotFlag.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionPotFlag.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionNativeRightTop

/-!
# The potential at the right flag vertex

`shields-2026-skew-ribbon-recognition.tex`, proof of `rt:principal-star`: at the native vertex
whose row label is `period * span + width` the potential is `2 * span`.

Sorry-free.
-/

namespace SkewRibbonRecognition

theorem pot_flag {r v : ℤ} (hr : 0 < r) (hv0 : 0 ≤ v) (hv : v < r) (k : ℤ) :
    pot r v (r * k + v) = 2 * k := by
  unfold pot
  have h1 : (r * k + v) / r = k := by
    rw [Int.add_comm, Int.add_mul_ediv_left _ _ hr.ne', Int.ediv_eq_zero_of_lt hv0 hv]; simp
  have h2 : (r * k + v) % r = v := by
    rw [Int.add_comm, Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt hv0 hv
  rw [h1, h2]; simp

end SkewRibbonRecognition
