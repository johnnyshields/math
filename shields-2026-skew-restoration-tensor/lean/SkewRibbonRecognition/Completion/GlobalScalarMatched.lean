-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/GlobalScalarMatched.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/GlobalScalarMatched.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/GlobalScalarMatched.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.MatchedCurrentOfInputs
import SkewRibbonRecognition.Completion.OrdinaryActivationEmpty
import SkewRibbonRecognition.Completion.ActivationProofs5Assembly

/-!
# The global scalars of a landing from the matched upper mark

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:activation`, `ph:ordinary-activation`: at
a matched narrow upper comparison with a common upper overlap, `𝒢_Q(E) = 𝒢_Q(U)`.

* `globalScalar_eq_of_hyp_empty`: at an empty upper the global scalars of `E` and `U` are the
  Schur functions of the two-copy diagrams (`ordinaryActivation_empty_proved`), equal by the
  whole-parent clause of `ActivationHyp'`.
* `globalScalar_normalizeV_iff`: the equality is invariant under the southwest normalization.
* `globalScalar_of_matched_inputs`: the global scalar equality of a landing from the matched upper
  mark, empty or ordinary of positive width, and the equal two-copy Schur functions.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

theorem globalScalar_eq_of_hyp_empty {L : LandingData} {ω ω' : MarkedInner}
    (h : ActivationHyp' L ω ω') (hW : ω.W = ∅) :
    diagramGlobalScalar L.E L.Q = diagramGlobalScalar L.U L.Q := by
  obtain ⟨⟨hl, hl', hE, hU, hw, hw', hpar, -⟩, hWW, -⟩ := h
  have hW' : ω'.W = ∅ := hWW ▸ hW
  have e1 := (show ω.IsLegalEmpty from ⟨hl, hW⟩).isEmptyMark
  have e2 := (show ω'.IsLegalEmpty from ⟨hl', hW'⟩).isEmptyMark
  have g1 := ordinaryActivation_empty_proved e1 hl hl.1.1
    (n := (cellProfile ω.E).1) (P := (cellProfile ω.E).2) rfl
  have g2 := ordinaryActivation_empty_proved e2 hl' hl'.1.1
    (n := (cellProfile ω'.E).1) (P := (cellProfile ω'.E).2) rfl
  have hQ : (span ω.E : ℤ) - ω.width = L.Q := by
    unfold LandingData.Q LandingData.S; rw [hE, hw]
  have hQ' : (span ω'.E : ℤ) - ω'.width = L.Q := by
    unfold LandingData.Q LandingData.S
    rw [hU, hw', ← span_E_U L]
  rw [hQ] at g1
  rw [hQ'] at g2
  rw [hE] at g1
  rw [hU] at g2
  exact g1.trans (hpar.trans g2.symm)

theorem diagramGlobalScalar_translate {D : Diagram} (hD : IsConnectedSkew D) (v : ℤ × ℤ) (Q : ℤ) :
    diagramGlobalScalar (translate v D) Q = diagramGlobalScalar D Q := by
  unfold diagramGlobalScalar
  rw [cellProfile_translate hD]

theorem globalScalar_normalizeV_iff (L : LandingData) :
    diagramGlobalScalar L.normalizeV.E L.normalizeV.Q =
        diagramGlobalScalar L.normalizeV.U L.normalizeV.Q ↔
      diagramGlobalScalar L.E L.Q = diagramGlobalScalar L.U L.Q := by
  have hV := L.connV
  have hV' := L.connV'
  have hEc : IsConnectedSkew L.E := L.legal.isConnectedSkew_compose hV
  have hUc : IsConnectedSkew L.U := L.legal.isConnectedSkew_compose hV'
  have e1 : L.normalizeV.E = translate (L.μ.outerShift (-(sw L.V))) L.E :=
    MarkedInner.compose_translate_outer _ hV.2.1 L.μ
  have e2 : L.normalizeV.U = translate (L.μ.outerShift (-(sw L.V'))) L.U :=
    MarkedInner.compose_translate_outer _ hV'.2.1 L.μ
  have hQ : L.normalizeV.Q = L.Q := by
    unfold LandingData.Q LandingData.S
    rw [e1, span_translate]; rfl
  rw [hQ, e1, e2, diagramGlobalScalar_translate hEc, diagramGlobalScalar_translate hUc]

/-- **The global scalar equality of a landing from the matched upper mark.**  The upper is empty or
ordinary of positive width, and the two-copy Schur functions agree. -/
theorem globalScalar_of_matched_inputs (L : LandingData) (ω0 : MarkedInner) (hl : ω0.IsLegal)
    (hE0 : ω0.E = SkewGluing.normalize L.E) (hw : ω0.width = L.w)
    (hU0 : (MarkedInner.mk (SkewGluing.normalize L.U) ω0.W ω0.v ω0.case).IsLegal)
    (hC : cellSchur (twoCopy ω0) =
      cellSchur (twoCopy (MarkedInner.mk (SkewGluing.normalize L.U) ω0.W ω0.v ω0.case)))
    (hD : ¬ (ω0.W = ∅ ∧ L.μ.case.IsMixed))
    (hcase : ω0.W = ∅ ∨ (ω0.W.Nonempty ∧ ¬ ω0.case.IsMixed)) :
    diagramGlobalScalar L.E L.Q = diagramGlobalScalar L.U L.Q := by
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
  refine (globalScalar_normalizeV_iff L).mp ?_
  rcases hcase with hW0 | ⟨hWn, hord⟩
  · refine globalScalar_eq_of_hyp_empty hact ?_
    simp only [MarkedInner.translate_W, hW0]
    simp [SkewGluing.translate]
  · refine globalScalarComparison_ordinary hact ?_ ?_
    · simp only [MarkedInner.translate_W]
      exact hWn.image _
    · simpa [MarkedInner.translate] using hord

end SkewRibbonRecognition
