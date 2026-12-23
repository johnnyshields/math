-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionTagCost.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionTagCost.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionTagCost.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionWeightPot

/-!
# The cost of a tag entry

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "Moving pivots and their
weighted budget"): "a direct source occurrence of `t_* = r L_0 + 2v - w` costs at least `L_0`.
Equality is possible only in the private/private sector, since `v < 2v - w ≤ 2v`."  With the doubled
potentials of `pot`, an entry `h_{x-y}` whose label is `r L_0 + e`, `v < e < 2 r`, has cost
`pot x - pot y ≥ 2 L_0`, and equality forces both vertices to be private (`tag_cost`).

Sorry-free.
-/

namespace SkewRibbonRecognition

theorem tag_cost {r v : ℤ} (hr : 0 < r) (hv0 : 0 ≤ v) (hv : v < r) {L0 e : ℤ} (he1 : v < e)
    {x y : ℤ} (h : x - y = r * L0 + e) :
    2 * L0 ≤ pot r v x - pot r v y ∧
      (pot r v x - pot r v y = 2 * L0 → pot r v x % 2 = 1 ∧ pot r v y % 2 = 1) := by
  have hx := Int.emod_add_mul_ediv x r
  have hy := Int.emod_add_mul_ediv y r
  have hx0 := Int.emod_nonneg x hr.ne'
  have hx1 := Int.emod_lt_of_pos x hr
  have hy0 := Int.emod_nonneg y hr.ne'
  have hy1 := Int.emod_lt_of_pos y hr
  unfold pot
  generalize x / r = qx at *
  generalize y / r = qy at *
  generalize x % r = rx at *
  generalize y % r = ry at *
  have hm : r * (qx - qy - L0) = e - rx + ry := by nlinarith
  have hm0 : 0 ≤ qx - qy - L0 := by
    by_contra hneg
    push Not at hneg
    have : r * (qx - qy - L0) ≤ -r := by nlinarith
    omega
  rcases hm0.eq_or_lt with h0 | h1
  · have hm' : e = rx - ry := by rw [← h0] at hm; linarith
    have hpriv : ¬ rx ≤ v := by omega
    rw [if_neg hpriv]
    have hqq : qx - qy = L0 := by omega
    by_cases hyv : ry ≤ v
    · rw [if_pos hyv]; constructor <;> [omega; (intro hh; omega)]
    · rw [if_neg hyv]
      constructor
      · omega
      · intro _; omega
  · have : 1 ≤ qx - qy - L0 := h1
    have hq2 : L0 + 1 ≤ qx - qy := by omega
    split_ifs <;> constructor <;> (try omega) <;> intro hh <;> omega

end SkewRibbonRecognition
