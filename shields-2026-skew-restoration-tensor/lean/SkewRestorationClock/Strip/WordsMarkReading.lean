/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsMarkReading.lean (dependency closure of the cell admission)
import SkewMarkedFactor.MarkAtlas

/-!
# The change of reading of an outer under two marks of the same inner

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "Any other such mark reconciles at this pitch by the ordinary change of reading on
its own outer, by the fixed-inner mark lemmas of \\cite{Shields2026SkewMarkedFactor}"; the sibling
statements are `SkewMarkedFactor.ordinary_mark_unique` and `ordinary_mark_gauge`
(the change-of-reading identity: `D ∘_{η_a} E = AT(D) ∘_{η_b} E` for `v_a - v_b = e`).

`markReading`: legal marks `ω`, `ω'` of the same period whose inners differ by a translate, of equal
case or of the ordinary pair `(a, b)` in either order, and a connected outer `D'`: there is a
connected outer `Di` of the same span with `ω' ∘ D'` a translate of `ω ∘ Di`
(`Di = D'` for equal cases, `Di = AT(D')` for the pair).  `markReading_words` is the equality of the
closed words, and `childData_of_chartChild` produces the `ChildData` of the trial child `Di` reading
as `ω` from a child `D'` of the mate whose chart is over `ω'`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewMarkedFactor

theorem markReading {ω ω' : MarkedInner} {t : ℤ × ℤ} (hω : ω.IsLegal) (hω' : ω'.IsLegal)
    (hE : ω'.E = translate t ω.E) (hp : ω'.period = ω.period)
    (hcase : ω'.case = ω.case ∨ (ω'.case = .a ∧ ω.case = .b) ∨ (ω'.case = .b ∧ ω.case = .a))
    {D' : Diagram} (hD' : IsConnectedSkew D') :
    ∃ Di : Diagram, IsConnectedSkew Di ∧ span Di = span D' ∧
      ω'.compose D' = translate t (ω.compose Di) := by
  have hne : D'.Nonempty := hD'.2.1
  set ω'' : MarkedInner := ω'.translate (-t) with hω''
  have hE'' : ω''.E = ω.E := by
    rw [hω'', MarkedInner.translate_E, hE, SkewGluing.translate_translate, neg_add_cancel,
      SkewGluing.translate_zero]
  have hp'' : ω''.period = ω.period := by rw [hω'', MarkedInner.period_translate]; exact hp
  have hc'' : ω''.case = ω'.case := rfl
  have hl'' : ω''.IsLegal := MarkedInner.isLegal_translate _ hω'
  have hcomp : ω'.compose D' = translate t (ω''.compose D') := by
    rw [hω'', MarkedInner.compose_translate, SkewGluing.translate_translate, add_neg_cancel,
      SkewGluing.translate_zero]
  rcases hcase with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hu := ordinary_mark_unique hω.readoutLegal hl''.readoutLegal hE'' hp''
      (by rw [hc'']; exact h)
    exact ⟨D', hD', rfl, by rw [hcomp, hu]⟩
  · have hg := ordinary_mark_gauge hl''.readoutLegal hω.readoutLegal hE''.symm hp''.symm
      (by rw [hc'']; exact h1) h2 hne
    exact ⟨antitranspose D', isConnectedSkew_antitranspose hD', span_antitranspose,
      by rw [hcomp, hg]⟩
  · have hg := ordinary_mark_gauge hω.readoutLegal hl''.readoutLegal hE'' hp''
      h2 (by rw [hc'']; exact h1) (antitranspose_nonempty_iff.2 hne)
    refine ⟨antitranspose D', isConnectedSkew_antitranspose hD', span_antitranspose, ?_⟩
    rw [hcomp, ← antitranspose_antitranspose (D := D'), ← hg, antitranspose_antitranspose]

/-- **Instance of the ordinary pair** on `(4, 4, 2) / (2)`: the double `gaugeInnerA` (case `a`),
`gaugeInnerB` (case `b`) of the gluing paper, with the outer `(2, 1)`. -/
theorem markReading_gauge_instance :
    ∃ Di : Diagram, IsConnectedSkew Di ∧ span Di = span (skewOf [2, 1] []) ∧
      gaugeInnerA.compose (skewOf [2, 1] []) = translate (0, 0) (gaugeInnerB.compose Di) :=
  markReading (t := (0, 0)) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (Or.inr (Or.inl ⟨by decide, by decide⟩)) (by decide)

/-- **At a fixed inner and period two legal marks are of equal case or the ordinary pair.**  A mixed
legal mark with nonempty `W₋` is the only legal mark of its width on its inner
(`MarkedInner.IsLegal.eq_of_isMixed`), and at width zero the legal marks are the empty edge
readings, of cases `a`, `b`. -/
theorem case_compat {ω ω' : MarkedInner} (hω : ω.IsLegal) (hω' : ω'.IsLegal)
    (hE : ω'.E = ω.E) (hp : ω'.period = ω.period) :
    ω'.case = ω.case ∨ (ω'.case = .a ∧ ω.case = .b) ∨ (ω'.case = .b ∧ ω.case = .a) := by
  have hw : ω'.width = ω.width := MarkAtlas.width_eq hω.readoutLegal hω'.readoutLegal hE hp
  by_cases hW : ω.W.Nonempty
  · have hW' : ω'.W.Nonempty := MarkAtlas.nonempty_of_width_eq hw hW
    by_cases hm : ω.case.IsMixed
    · have := hω.eq_of_isMixed hω' hW hW' hE hw hm
      left; rw [this]
    · by_cases hm' : ω'.case.IsMixed
      · have := hω'.eq_of_isMixed hω hW' hW hE.symm hw.symm hm'
        left; rw [this]
      · simp only [AttachCase.IsMixed, not_or] at hm hm'
        rcases hc : ω.case <;> rcases hc' : ω'.case <;> simp_all
  · have hWe : ω.W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hW
    have hWe' : ω'.W = ∅ := by
      by_contra hn
      have hpw := MarkAtlas.width_pos (Finset.nonempty_iff_ne_empty.mpr hn)
      rw [hw] at hpw
      simp [MarkedInner.width, hWe, span, contents] at hpw
    have h1 := MarkAtlas.empty_cases hω.readoutLegal hWe
    have h2 := MarkAtlas.empty_cases hω'.readoutLegal hWe'
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      simp [congrArg MarkedInner.case h1, congrArg MarkedInner.case h2, emptyMarkH, emptyMarkV]

/-- **`markReading` for legal marks of one period on translates of one inner**: no hypothesis on
the attachment cases. -/
theorem markReading_legal {ω ω' : MarkedInner} {t : ℤ × ℤ} (hω : ω.IsLegal) (hω' : ω'.IsLegal)
    (hE : ω'.E = translate t ω.E) (hp : ω'.period = ω.period) {D' : Diagram}
    (hD' : IsConnectedSkew D') :
    ∃ Di : Diagram, IsConnectedSkew Di ∧ span Di = span D' ∧
      ω'.compose D' = translate t (ω.compose Di) := by
  have hE'' : (ω'.translate (-t)).E = ω.E := by
    rw [MarkedInner.translate_E, hE, SkewGluing.translate_translate, neg_add_cancel,
      SkewGluing.translate_zero]
  have hcc := case_compat hω (MarkedInner.isLegal_translate (-t) hω') hE''
    (by rw [MarkedInner.period_translate]; exact hp)
  exact markReading hω hω' hE hp hcc hD'

/-- Equal period and inners differing by a translate give equal widths. -/
theorem width_eq_of_translate {ω ω' : MarkedInner} {t : ℤ × ℤ} (hω : ω.IsLegal)
    (hω' : ω'.IsLegal) (hE : ω'.E = translate t ω.E) (hp : ω'.period = ω.period) :
    ω'.width = ω.width := by
  have hE'' : (ω'.translate (-t)).E = ω.E := by
    rw [MarkedInner.translate_E, hE, SkewGluing.translate_translate, neg_add_cancel,
      SkewGluing.translate_zero]
  have := MarkAtlas.width_eq hω.readoutLegal (MarkedInner.isLegal_translate (-t) hω').readoutLegal
    hE'' (by rw [MarkedInner.period_translate]; exact hp)
  rwa [MarkedInner.width_translate] at this

end SkewRestorationClock.Strip
