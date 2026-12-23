-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/Activation.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/Activation.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/Activation.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.CurrentDegree
import SkewRibbonRecognition.Comparison.MateImplications

/-!
# The activation lemma `ph:activation`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Finite comparisons on actual composition
charts" (`sec:comparison`, `ph:activation`, `ph:current`, `ph:UM`).

`PhActivation` is the lemma: at the matched narrow upper comparison of a landing, two legal upper
marks `ω`, `ω'` of the original width `w` on the sources `E` and `U`, with equal whole parents
`s_{Row₂ ∘_ω E} = s_{Row₂ ∘_{ω'} U}`, give the equal raised currents `T_Q(E) = T_Q(U)` and the open
mate implications on both sources.  The excluded configuration is the mixed finer with an empty
upper, disposed of by `rt:mixed-empty`.

The proof of the paper has two halves, which are proved separately:

* the mate implications are proved outright for any legal upper mark (`mates_of_originalMark`);
* the current equality follows from the equality of the whole global contractions `𝒢_Q`
  (`currentEq_of_globalScalar_eq`, the degree argument through `ph:jacobi-current`).  The
  comparison `𝒢_Q(E) = 𝒢_Q(U)` is what `ph:ordinary-activation`, the structured dual and
  `ph:mixed-compound` supply, and is stated here as `GlobalScalarComparison`.

`phActivation_of_globalScalar` proves `PhActivation` from `GlobalScalarComparison`; the one open
input is that comparison.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- The matched narrow upper comparison of `ph:activation`: legal upper marks of the original width
on the two sources, with equal whole parents, other than a mixed finer with an empty upper. -/
def ActivationHyp (L : LandingData) (ω ω' : MarkedInner) : Prop :=
  ω.IsLegal ∧ ω'.IsLegal ∧ ω.E = L.E ∧ ω'.E = L.U ∧ ω.width = L.w ∧ ω'.width = L.w ∧
    cellSchur (twoCopy ω) = cellSchur (twoCopy ω') ∧ ¬ (ω.W = ∅ ∧ L.μ.case.IsMixed)

/-- **`ph:activation`.** -/
def PhActivation : Prop :=
  ∀ (L : LandingData) (ω ω' : MarkedInner), ActivationHyp L ω ω' → ActivationStatement L

/-- The comparison of the whole global contractions at a matched narrow upper comparison: the
output of `ph:ordinary-activation`, the structured dual and `ph:mixed-compound`. -/
def GlobalScalarComparison : Prop :=
  ∀ (L : LandingData) (ω ω' : MarkedInner), ActivationHyp L ω ω' →
    diagramGlobalScalar L.E L.Q = diagramGlobalScalar L.U L.Q

/-- The mate implications of `ph:activation` hold for any matched pair of legal upper marks. -/
theorem activation_mates {L : LandingData} {ω ω' : MarkedInner} (h : ActivationHyp L ω ω') :
    Mates L.E L.w L.Q ∧ Mates L.U L.w L.Q := by
  obtain ⟨hl, hl', hE, hU, hw, hw', -, -⟩ := h
  have h1 := mates_of_legal hl
  have h2 := mates_of_legal hl'
  have hS : ((span ω.E : ℤ) - ω.width) = L.Q := by
    unfold LandingData.Q LandingData.S; rw [hE, hw]
  have hS' : ((span ω'.E : ℤ) - ω'.width) = L.Q := by
    have hspan : span L.E = span L.U := by
      unfold LandingData.E LandingData.U
      rw [← Nat.cast_inj (R := ℤ), MarkedInner.span_compose L.connV L.legal,
        MarkedInner.span_compose L.connV' L.legal, L.span_eq]
    unfold LandingData.Q LandingData.S; rw [hU, hw', ← hspan]
  rw [hS, hE, hw] at h1
  rw [hS', hU, hw'] at h2
  exact ⟨h1, h2⟩

theorem phActivation_of_globalScalar (hG : GlobalScalarComparison) : PhActivation :=
  fun L ω ω' h => ⟨currentEq_of_globalScalar_eq L (hG L ω ω' h), activation_mates h⟩

/-- At horizontal row marks of case (a) the global scalar comparison is the whole-parent equality
itself, so `ph:activation` holds there unconditionally. -/
theorem activation_of_rowMarks {L : LandingData} {ω ω' : MarkedInner} (h : ActivationHyp L ω ω')
    (hrow : IsRowMark ω) (hrow' : IsRowMark ω') (hc : ω.case = .a) (hc' : ω'.case = .a) :
    ActivationStatement L := by
  obtain ⟨hl, hl', hE, hU, hw, hw', hpar, -⟩ := id h
  exact ⟨currentEq_of_rowMarks L hrow hrow' hl hl' hc hc' hE hU hw hw' hpar,
    activation_mates h⟩

end SkewRibbonRecognition
