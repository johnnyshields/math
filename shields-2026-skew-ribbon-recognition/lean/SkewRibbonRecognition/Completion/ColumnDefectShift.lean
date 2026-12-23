/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.ColumnZeroRelation

/-!
# The column defect of a chart with shift positions

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`, `ph:P-borders`.  A chart
alphabet `h = P / G` satisfies `∑_y G_y h(x - y) = P_x` for every `x` (the coefficients of `H G = P`).
Split the support of `G` into the flags `Y` and a disjoint set `T` of shift positions.  Then at every
row `x`, `∑_{y ∈ Y} G_y h(x - y) = P_x - ∑_{y ∈ T} G_y h(x - y)`, and with `P_x = 0` on the rows the
defect of `column_defect_of_right_vector` is explicit:

* `shift_defect`: `G y₀ · ∑_x cf_x h(x - y₀) = - ∑_x cf_x ∑_{y ∈ T} G_y h(x - y)`.

For the dual finer the positions `T = {t + j r}` carry the transported shift `G_{t + j r} = (-1)^{jr} R_j / R_0`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

theorem shift_defect {K : Type*} [Field K] (h : ℤ → K) (X Y T : Finset ℤ) (hYT : Disjoint Y T)
    (cf G P : ℤ → K) (y₀ : ℤ) (hy₀ : y₀ ∈ Y)
    (hfull : ∀ x ∈ X, ∑ y ∈ Y ∪ T, G y * h (x - y) = P x) (hP : ∀ x ∈ X, P x = 0)
    (hcol : ∀ y ∈ Y, y ≠ y₀ → ∑ x ∈ X, cf x * h (x - y) = 0) :
    G y₀ * ∑ x ∈ X, cf x * h (x - y₀) =
      -∑ x ∈ X, cf x * ∑ y ∈ T, G y * h (x - y) := by
  have := column_defect_of_right_vector h X Y cf G (fun x => -∑ y ∈ T, G y * h (x - y)) y₀ hy₀
    (fun x hx => by
      have h1 := hfull x hx
      rw [Finset.sum_union hYT, hP x hx] at h1
      exact eq_neg_of_add_eq_zero_left h1) hcol
  rw [this, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => by ring

end SkewRibbonRecognition.Comparison
