/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsMarkChild.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Strip.WordsMarkReading
import SkewRestorationClock.Strip.WordsLayoutBridge

/-!
# A chart child over another mark of the same inner reads as the trial's mark

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`, l. 548: "Any other such mark reconciles at this pitch by the ordinary change of
reading on its own outer").

`markReading_words`: for legal marks `ω`, `ω'` of period `p` and equal width whose inners differ by
a translate, of equal case or of the ordinary pair `(a, b)`, and a connected outer `D'`, there is a
connected outer `Di` of the same span whose composite over `ω` has the closed words of `ω' ∘ D'`
(`Di = D'` or `Di = AT(D')`, `markReading`).
`childData_of_chartChild` turns a child `D'` of the mate
given by `ChildSetting P₂ ω' p D' a` into `ChildData P₂ ω p Di a` for that `Di`, the input of
`childLayout_of_childData` and `extendsThrough_of_childData`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Probes SkewRestorationClock.Grid
  SkewRestorationClock.Windows

theorem markReading_words {ω ω' : MarkedInner} {p : ℕ} {t : ℤ × ℤ} (hω : ω.IsLegal)
    (hω' : ω'.IsLegal) (hE : ω'.E = translate t ω.E) (hp : ω'.period = ω.period)
    (hper : ω.period = p) (hw : ω'.width = ω.width)
    (hcase : ω'.case = ω.case ∨ (ω'.case = .a ∧ ω.case = .b) ∨ (ω'.case = .b ∧ ω.case = .a))
    {D' : Diagram} (hD' : IsConnectedSkew D') :
    ∃ Di : Diagram, IsConnectedSkew Di ∧ span Di = span D' ∧
      ∀ j ≤ span D' * p + ω.width, wordX (ω'.compose D') j = wordX (ω.compose Di) j ∧
        wordY (ω'.compose D') j = wordY (ω.compose Di) j := by
  obtain ⟨Di, hDi, hsp, hc⟩ := markReading hω hω' hE hp hcase hD'
  refine ⟨Di, hDi, hsp, fun j hj => ?_⟩
  have hC := hω.isConnectedSkew_compose hDi
  have hs := span_compose_nat hω hper hDi
  rw [hsp] at hs
  rw [hc]
  exact ⟨wordX_translate hC t (by omega), wordY_translate hC t (by omega)⟩

theorem childData_of_chartChild {n₂ : ℕ} {P₂ : Profile n₂} {ω ω' : MarkedInner} {p a : ℕ}
    {t : ℤ × ℤ} (hω : ω.IsLegal) (hω' : ω'.IsLegal) (hE : ω'.E = translate t ω.E)
    (hp : ω'.period = ω.period) (hper : ω.period = p) (hw : ω'.width = ω.width)
    (hcase : ω'.case = ω.case ∨ (ω'.case = .a ∧ ω.case = .b) ∨ (ω'.case = .b ∧ ω.case = .a))
    {D' : Diagram} (hD' : IsConnectedSkew D') (h : ChildSetting P₂ ω' p D' a) :
    ∃ Di : Diagram, IsConnectedSkew Di ∧ span Di = span D' ∧ ChildData P₂ ω p Di a := by
  obtain ⟨Di, hDi, hsp, hwords⟩ := markReading_words hω hω' hE hp hper hw hcase hD'
  refine ⟨Di, hDi, hsp, fun j hj => ?_, ?_⟩
  · have hj' : j ≤ span D' * p + ω'.width := by rw [hw, ← hsp]; exact hj
    have hm := hmate_of_childSetting hω' (hp.trans hper) hD' h hj'
    have hx := hwords j (by rw [← hsp]; exact hj)
    exact ⟨hm.1.trans hx.1, hm.2.trans hx.2⟩
  · have := isPosComp_of_childSetting h
    rw [hsp, ← hw]
    exact this

/-- **Instance at the `p = 3` pair** (same mark, `t = 0`, case equal): the child `cellD` of the mate
read as `markP3W1` has `ChildData`; every hypothesis of `childData_of_chartChild` holds. -/
theorem p3_childData_of_chartChild :
    ∃ Di : Diagram, IsConnectedSkew Di ∧ span Di = span cellD ∧ ChildData p3Mate markP3W1 3 Di 4 :=
  childData_of_chartChild (t := (0, 0)) markP3W1_legal markP3W1_legal
    (by rw [show ((0, 0) : ℤ × ℤ) = 0 from rfl, translate_zero]) rfl markP3W1_period rfl
    (Or.inl rfl) cellD_connected p3_childSetting

/-- **`childData_of_chartChild` for legal marks of one period on translates of one inner**: no
hypothesis on the cases or the widths. -/
theorem childData_of_chartChild_legal {n₂ : ℕ} {P₂ : Profile n₂} {ω ω' : MarkedInner} {p a : ℕ}
    {t : ℤ × ℤ} (hω : ω.IsLegal) (hω' : ω'.IsLegal) (hE : ω'.E = translate t ω.E)
    (hp : ω'.period = ω.period) (hper : ω.period = p) {D' : Diagram} (hD' : IsConnectedSkew D')
    (h : ChildSetting P₂ ω' p D' a) :
    ∃ Di : Diagram, IsConnectedSkew Di ∧ span Di = span D' ∧ ChildData P₂ ω p Di a := by
  have hE'' : (ω'.translate (-t)).E = ω.E := by
    rw [MarkedInner.translate_E, hE, SkewGluing.translate_translate, neg_add_cancel,
      SkewGluing.translate_zero]
  exact childData_of_chartChild hω hω' hE hp hper (width_eq_of_translate hω hω' hE hp)
    (case_compat (ω' := ω'.translate (-t)) hω (MarkedInner.isLegal_translate (-t) hω') hE''
      (by rw [MarkedInner.period_translate]; exact hp)) hD' h

end SkewRestorationClock.Strip
