-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SelfEmptyFinal.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SelfEmptyFinal.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SelfEmptyFinal.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SelfEmptyReader

/-!
# `rt:self-inner`, the reader case at an empty finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The empty finer": at a
self-rotational empty finer, equal whole global contractions give the entire endpoint product
`L_V R_V = L_{V'} R_{V'}` unless the residue conditions of the no-reader case hold
(`selfInnerReader_empty`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **`SelfInnerReader` at an empty finer.** -/
theorem selfInnerReader_empty (L : LandingData) (hRef : Reflection L) (hW : L.μ.W = ∅)
    (hG : diagramGlobalScalar L.E L.Q = diagramGlobalScalar L.U L.Q)
    (hNR : ¬ SelfInnerNoReader L) : EndpointProductEq L.V L.V' := by
  have hl := L.legal
  have hc : L.μ.case = .a := MarkedInner.IsLegalEmpty.case_a ⟨L.legal, hW⟩
  obtain ⟨t, ht'⟩ := hRef
  have ht : L.μ.E = translate t (SkewGluing.rotate L.μ.E) := by
    have := congrArg MarkedInner.E ht'
    rw [← MarkedInner.translate_eq_translateBy, MarkedInner.translate_E,
      MarkedInner.rotate_E] at this
    exact this
  have hper := empty_period_eq hW hl hc
  have hv0 : L.μ.width = 0 := MarkedInner.width_eq_zero_of_eq_empty hW
  have hw0 : 0 < L.w := by
    have := L.w_ne
    omega
  have hw : L.w < span L.μ.E := by
    have := L.w_lt
    omega
  have hQ : L.Q = (span L.V : ℤ) * L.μ.period - L.w := by
    have := MarkedInner.span_compose L.connV L.legal
    unfold LandingData.Q LandingData.S
    have h2 : (span L.E : ℤ) = (span L.V : ℤ) * L.μ.period + L.μ.width := this
    rw [h2, hv0]; push_cast; ring
  have hG' : diagramGlobalScalar (L.μ.compose L.V) ((span L.V : ℤ) * L.μ.period - L.w) =
      diagramGlobalScalar (L.μ.compose L.V') ((span L.V : ℤ) * L.μ.period - L.w) := by
    rw [← hQ]; exact hG
  have hnat : L.μ.period.toNat = span L.μ.E := by omega
  have hnot : ¬ (EmptyCycles.EmptyCyclesData L.μ.E (span L.μ.E) L.w ∧
      wordB L.μ.E (((span L.μ.E - L.w : ℕ)) : ℤ) = 1) := by
    rintro ⟨h1, h2⟩
    apply hNR
    left
    refine ⟨hW, ?_, ?_⟩
    · rw [hnat]; exact h1
    · rw [hnat]; exact h2
  exact selfEmpty_core hl hc hW L.connV L.connV' L.span_eq ht hw0 hw hG'
    (reader_of_not_noReader hl.1.1 ht hw0 hw hnot)

end SkewRibbonRecognition
