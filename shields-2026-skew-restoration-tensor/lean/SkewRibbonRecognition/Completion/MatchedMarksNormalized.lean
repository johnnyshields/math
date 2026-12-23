-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/MatchedMarksNormalized.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/MatchedMarksNormalized.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/MatchedMarksNormalized.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LandingNormalizeCurrent
import SkewRibbonRecognition.Completion.PreprocessingData
import SkewRibbonRecognition.Completion.ActivationProofs

/-!
# The matched upper marks on the normalized landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:preprocessing` ("The complete windows
... agree as cell sets ... The mark-locality lemma transfers the full upper mark").

On the landing with southwest-normalized coarse factors the two sources have the same southwest
corner (`LandingData.sw_normalizeV`), so a legal mark of `normalize L.E` and its transfer to
`normalize L.U` (`preprocessing_transfer`) translate by that common corner to marks `ω`, `ω'` of
`E` and `U` with the same overlap `W` and the same attachment case.

* `matched_marks_normalized`: the clauses of `ActivationHyp'` other than the equal two-copy Schur
  functions and the empty-upper exclusion.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

theorem normalize_translate_eq (D : Diagram) (hD : IsConnectedSkew D) (s : ℤ × ℤ) :
    normalize (translate s D) = normalize D := by
  unfold SkewGluing.normalize
  rw [sw_translate hD.2.1, translate_translate]
  congr 1
  ext <;> simp

theorem matched_marks_normalized (L : LandingData) (ω0 : MarkedInner) (hl : ω0.IsLegal)
    (hE0 : ω0.E = SkewGluing.normalize L.E) (hw : ω0.width = L.w)
    (hU0 : (MarkedInner.mk (SkewGluing.normalize L.U) ω0.W ω0.v ω0.case).IsLegal) :
    ∃ (ω ω' : MarkedInner) (s s' : ℤ × ℤ), ω = ω0.translate s ∧
      ω' = (MarkedInner.mk (SkewGluing.normalize L.U) ω0.W ω0.v ω0.case).translate s' ∧
      ω.IsLegal ∧ ω'.IsLegal ∧ ω.E = L.normalizeV.E ∧ ω'.E = L.normalizeV.U ∧
      ω.width = L.w ∧ ω'.width = L.w ∧ ω.W = ω'.W ∧ ω.case = ω'.case := by
  have hV := L.connV
  have hV' := L.connV'
  have hEc : IsConnectedSkew L.E := L.legal.isConnectedSkew_compose hV
  have hUc : IsConnectedSkew L.U := L.legal.isConnectedSkew_compose hV'
  have e1 : L.normalizeV.E = translate (L.μ.outerShift (-(sw L.V))) L.E :=
    MarkedInner.compose_translate_outer _ hV.2.1 L.μ
  have e2 : L.normalizeV.U = translate (L.μ.outerShift (-(sw L.V'))) L.U :=
    MarkedInner.compose_translate_outer _ hV'.2.1 L.μ
  have hEn : IsConnectedSkew L.normalizeV.E := by rw [e1]; exact isConnectedSkew_translate _ hEc
  have hUn : IsConnectedSkew L.normalizeV.U := by rw [e2]; exact isConnectedSkew_translate _ hUc
  have n1 : SkewGluing.normalize L.normalizeV.E = SkewGluing.normalize L.E := by
    rw [e1]; exact normalize_translate_eq _ hEc _
  have n2 : SkewGluing.normalize L.normalizeV.U = SkewGluing.normalize L.U := by
    rw [e2]; exact normalize_translate_eq _ hUc _
  have hsw := L.sw_normalizeV
  have back : ∀ D : Diagram, translate (sw D) (SkewGluing.normalize D) = D := fun D => by
    unfold SkewGluing.normalize; exact translate_cancel _ _
  refine ⟨ω0.translate (sw L.normalizeV.E),
    (MarkedInner.mk (SkewGluing.normalize L.U) ω0.W ω0.v ω0.case).translate (sw L.normalizeV.U),
    sw L.normalizeV.E, sw L.normalizeV.U, rfl, rfl,
    MarkedInner.isLegal_translate _ hl, MarkedInner.isLegal_translate _ hU0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [MarkedInner.translate_E, hE0, ← n1, back]
  · simp only [MarkedInner.translate_E]
    rw [← n2, back]
  · rw [MarkedInner.width_translate, hw]
  · rw [MarkedInner.width_translate]
    have : (MarkedInner.mk (SkewGluing.normalize L.U) ω0.W ω0.v ω0.case).width = ω0.width := rfl
    rw [this, hw]
  · simp only [MarkedInner.translate_W, hsw]
  · simp only [MarkedInner.translate_case]

end SkewRibbonRecognition
