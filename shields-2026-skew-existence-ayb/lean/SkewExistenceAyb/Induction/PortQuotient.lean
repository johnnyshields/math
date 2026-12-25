/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.Statements

/-!
# `lem:port-quotient`, the outers

Two charts with one marked inner and coequal parents have coequal outers, by fixed-mark
faithfulness.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing

/-- **`lem:port-quotient`, first assertion**, for two charts in the same reading (the same marked
inner). -/
theorem cellSchur_outer_eq (hf : FaithfulCompositionStatement) {χ χ' : Chart} {F G : Diagram}
    (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal) (hω : χ'.ω = χ.ω) (hF : χ.IsChartOf F)
    (hG : χ'.IsChartOf G) (h : cellSchur F = cellSchur G) : cellSchur χ.D = cellSchur χ'.D := by
  refine hf χ.ω hχ.2.2.2 _ _ hχ.1 hχ'.1 ?_
  obtain ⟨s, rfl⟩ := hF
  obtain ⟨t, rfl⟩ := hG
  rw [cellSchur_translate, cellSchur_translate] at h
  have hp : χ'.parent = χ.ω.compose χ'.D := by rw [Chart.parent, hω]
  rw [hp] at h
  exact h

end SkewExistenceAyb.Induction
