-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs10Main.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs10Main.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs10Main.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs10Assembly
import SkewRibbonRecognition.Completion.WholeRotation
import SkewRibbonRecognition.Comparison.LandingGradient3Current

/-!
# `MixedUpperInput` and `PhActivation'`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-compound` and `ph:activation`
(`sec:comparison`).  The mixed upper (d) is `compoundData_d` and `currentEq_of_compound`.  The mixed
upper (c) is the whole rotation: the half-turn landing `L.rotate` carries the marks `ω.rotate`,
`ω'.rotate` of case (d), the raised trace is unchanged by the half-turn
(`diagramRaisedTrace_rotate`), and the two-copy Schur function is unchanged because
`ω.compose D = (ω.rotate.compose D*)*` in case (c) (`cellSchur_twoCopy_rotate`).  Hence
`MixedUpperInput` and `PhActivation'`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

set_option linter.style.longLine false

open SkewGluing

theorem rotate_row2 : SkewGluing.rotate row2 = SkewGluing.translate (0, -1) row2 := by
  ext y
  simp only [mem_rotate, mem_translate, row2, Finset.mem_insert, Finset.mem_singleton]
  obtain ⟨a, b⟩ := y
  simp only [Prod.mk.injEq, Prod.neg_mk, Prod.mk_sub_mk]
  omega

/-- **The two-copy Schur function is unchanged by the half-turn of a mark of case (c).** -/
theorem cellSchur_twoCopy_rotate {ω : MarkedInner} (hc : ω.case = .c) :
    cellSchur (twoCopy ω.rotate) = cellSchur (twoCopy ω) := by
  have hne : row2.Nonempty := ⟨(0, 0), by simp [row2]⟩
  have h1 := MarkedInner.compose_rotate_c (D := SkewGluing.rotate row2) hc (hne.image _)
  rw [SkewGluing.rotate_rotate] at h1
  have h2 : ω.rotate.compose row2 =
      SkewGluing.rotate (ω.compose (SkewGluing.rotate row2)) := by
    rw [h1, SkewGluing.rotate_rotate]
  unfold twoCopy
  rw [h2, cellSchur_rotate, rotate_row2, MarkedInner.compose_translate_outer _ hne,
    cellSchur_translate]

/-- **The mixed upper (c) of positive width: `ph:current`, by whole rotation.** -/
theorem currentEq_c (L : LandingData) (ω ω' : MarkedInner) (hl : ω.IsLegal)
    (hl' : ω'.IsLegal) (hE : ω.E = L.E) (hU : ω'.E = L.U) (hw : ω.width = L.w)
    (hw' : ω'.width = L.w) (hpar : cellSchur (twoCopy ω) = cellSchur (twoCopy ω'))
    (hcc : ω.case = ω'.case) (hc : ω.case = .c) : CurrentEq L := by
  have hc' : ω'.case = .c := hcc ▸ hc
  have hd : ω.rotate.case = .d := by
    rw [MarkedInner.rotate_case, hc]; rfl
  have key := compoundData_d L.rotate ω.rotate ω'.rotate (MarkedInner.isLegal_rotate hl)
    (MarkedInner.isLegal_rotate hl')
    (by rw [MarkedInner.rotate_E, hE, LandingData.rotate_E])
    (by rw [MarkedInner.rotate_E, hU, LandingData.rotate_U])
    (by rw [MarkedInner.width_rotate, hw]; rfl)
    (by rw [MarkedInner.width_rotate, hw']; rfl)
    (by rw [cellSchur_twoCopy_rotate hc, cellSchur_twoCopy_rotate hc', hpar])
    (by rw [MarkedInner.rotate_case, MarkedInner.rotate_case, hcc]) hd
  exact (currentEq_rotate L).mp (currentEq_of_compound L.rotate (landing_Q_pos L.rotate).ne' key)

end SkewRibbonRecognition.Comparison

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **`MixedUpperInput`.**  The mixed uppers (c) and (d) of positive width have the raised current
equality `T_Q(E) = T_Q(U)` at a matched pair with a common nonempty upper overlap. -/
theorem mixedUpperInput_proved : MixedUpperInput := by
  intro L ω ω' h hW hm
  obtain ⟨⟨hl, hl', hE, hU, hw, hw', hpar, -⟩, hWW, hcc⟩ := h
  rcases hm with hc | hd
  · exact currentEq_c L ω ω' hl hl' hE hU hw hw' hpar hcc hc
  · exact currentEq_of_compound L (landing_Q_pos L).ne'
      (compoundData_d L ω ω' hl hl' hE hU hw hw' hpar hcc hd)

/-- **`PhActivation'`.** -/
theorem phActivation_proved' : PhActivation' := phActivation_of_mixed mixedUpperInput_proved

end SkewRibbonRecognition
