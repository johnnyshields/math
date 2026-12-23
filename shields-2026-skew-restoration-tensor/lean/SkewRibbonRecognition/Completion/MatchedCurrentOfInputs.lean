-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/MatchedCurrentOfInputs.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/MatchedCurrentOfInputs.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/MatchedCurrentOfInputs.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.MatchedMarksNormalized
import SkewRibbonRecognition.Completion.ActivationProofs10Main

/-!
# `CurrentEq` of a landing from the matched upper mark and two named clauses

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:current` at the matched narrow upper
comparison of `rt:preprocessing`.

With the original upper mark `ω0` carried to `normalize L.E` and its transfer
`mk (normalize L.U) ω0.W ω0.v ω0.case` to `normalize L.U` (both from `preprocessing_transfer`),
`currentEq_of_matched_inputs` gives `CurrentEq L` from the two clauses that the transfer does not
supply:

* the equal two-copy Schur functions `cellSchur (twoCopy ω0) = cellSchur (twoCopy ω1)`,
* the exclusion of an empty upper over a mixed finer.

The proof applies the proved `phActivation_proved'` on the normalized landing and transports
`CurrentEq` back (`currentEq_normalizeV`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

theorem cellSchur_twoCopy_translate (u : ℤ × ℤ) (ω : MarkedInner) :
    cellSchur (twoCopy (ω.translate u)) = cellSchur (twoCopy ω) := by
  unfold twoCopy
  rw [MarkedInner.compose_translate, cellSchur_translate]

theorem currentEq_of_matched_inputs (L : LandingData) (ω0 : MarkedInner) (hl : ω0.IsLegal)
    (hE0 : ω0.E = SkewGluing.normalize L.E) (hw : ω0.width = L.w)
    (hU0 : (MarkedInner.mk (SkewGluing.normalize L.U) ω0.W ω0.v ω0.case).IsLegal)
    (hC : cellSchur (twoCopy ω0) =
      cellSchur (twoCopy (MarkedInner.mk (SkewGluing.normalize L.U) ω0.W ω0.v ω0.case)))
    (hD : ¬ (ω0.W = ∅ ∧ L.μ.case.IsMixed)) : CurrentEq L := by
  obtain ⟨ω, ω', s, s', rfl, rfl, hl1, hl2, hE, hU, hw1, hw2, hW, hc⟩ :=
    matched_marks_normalized L ω0 hl hE0 hw hU0
  have hact : ActivationHyp' L.normalizeV (ω0.translate s)
      ((MarkedInner.mk (SkewGluing.normalize L.U) ω0.W ω0.v ω0.case).translate s') := by
    refine ⟨⟨hl1, hl2, hE, hU, hw1, hw2, ?_, ?_⟩, hW, hc⟩
    · rw [cellSchur_twoCopy_translate, cellSchur_twoCopy_translate]; exact hC
    · simp only [MarkedInner.translate_W]
      intro ⟨h1, h2⟩
      apply hD ⟨?_, h2⟩
      unfold SkewGluing.translate at h1
      exact Finset.image_eq_empty.mp h1
  have := (phActivation_proved' L.normalizeV _ _ hact).1
  exact (L.currentEq_normalizeV).mp this

end SkewRibbonRecognition
