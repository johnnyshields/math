/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Endpoints.EndpointIncidence
import SkewRibbonRecognition.Completion.WholeAntitranspose

/-!
# The pinches in every orientation

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:pinches`): "The same statements hold after the actual whole
transports needed for the other orientations."

`pinches_of_original` uses the phases `(s, t)` of a nonempty lower copy and nothing of the
attachment case, so the four assertions hold for a finer of case (a), (b), (c) or (d) directly
(`pinches_orientation_free`).  For an empty finer the hypothesis `w < v` of the lemma cannot hold,
since the width is zero (`not_lt_widthZ_of_empty`).  The whole antitransposition of a landing on a
nonempty finer carries an original upper of positive width to an original upper of the same width,
and its phases are the phases of the original (`pinches_anti`), which is the transported statement.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewRibbonRecognition.Comparison

/-- **`ph:pinches` in every attachment case.**  For a landing whose finer has a nonempty lower copy
and phases `(s, t)`, an original upper mark of width `w < v` gives the four assertions, whatever the
case of the finer. -/
theorem pinches_orientation_free (L : LandingData) (O : OriginalMark L) (hW : L.μ.W.Nonempty)
    (hw : (L.w : ℤ) < L.μ.widthZ) :
    ∀ s t : ℤ, L.μ.IsPhases s t → Pinches L s t := fun _ _ hph =>
  pinches_of_original L hW hph hw O

/-- An empty finer has width zero, so no upper width `w` satisfies `w < v`: the lemma is vacuous
there. -/
theorem not_lt_widthZ_of_empty (L : LandingData) (hW : L.μ.W = ∅) : ¬ (L.w : ℤ) < L.μ.widthZ := by
  have h : L.μ.IsLegalEmpty := ⟨L.legal, hW⟩
  rw [h.width_zero]
  omega

/-- **The transported statement.**  The whole antitransposition of a landing on a nonempty finer
carries an original upper mark of nonempty lower copy to an original upper mark of the same width,
and the phases of the transported finer are those of the original, so the four assertions hold on
the transported landing. -/
theorem pinches_anti (L : LandingData) (O : OriginalMark L) (hW : L.μ.W.Nonempty)
    (hOW : O.ω.W.Nonempty) (hw : (L.w : ℤ) < L.μ.widthZ) :
    ∀ s t : ℤ, L.μ.IsPhases s t → Pinches (L.anti hW) s t := by
  intro s t hph
  have hl : L.μ.IsLegalNonempty := ⟨L.legal, hW⟩
  have hph' : (L.anti hW).μ.IsPhases s t := hl.isPhases_anti hph
  let O' : OriginalMark (L.anti hW) :=
    { ω := O.ω.anti
      legal := MarkedInner.isLegal_anti O.legal hOW
      inner := by rw [MarkedInner.anti_E, O.inner, LandingData.anti_E]
      width_eq := by rw [MarkedInner.width_anti]; exact O.width_eq }
  refine pinches_of_original (L.anti hW) ?_ hph' ?_ O'
  · exact antitranspose_nonempty_iff.mpr hW
  · change (L.w : ℤ) < L.μ.anti.widthZ
    rw [MarkedInner.widthZ_anti]; exact hw

end SkewRibbonRecognition.Endpoints
