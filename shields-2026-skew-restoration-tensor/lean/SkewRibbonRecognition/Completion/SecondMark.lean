-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SecondMark.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SecondMark.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SecondMark.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.MatchedTwoCopyEmpty

/-!
# Two legal marks of one width on one diagram

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:preprocessing` ("The fixed-width atlas
permits only the ordinary double; applying its genuine gauge also changes the actual upper
domino"): two legal marks of the same width with nonempty overlap on the same diagram are equal or
form the ordinary double, whose displacements differ by `e` and whose cases are `(b)` then `(a)`.

* `second_mark_eq_transfer`: the trichotomy.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing

theorem second_mark_eq_transfer {ω ω' : MarkedInner} (h : ω.IsLegal) (h' : ω'.IsLegal)
    (hW : ω.W.Nonempty) (hW' : ω'.W.Nonempty) (hE : ω'.E = ω.E) (hw : ω'.width = ω.width) :
    ω' = ω ∨ (ω.case = .b ∧ ω'.case = .a ∧ ω'.v = ω.v + eCell) ∨
      (ω'.case = .b ∧ ω.case = .a ∧ ω.v = ω'.v + eCell) := by
  rcases MarkedInner.IsLegal.displacement_adjacent h h' hW hW' hE hw with a | a | a
  · exact Or.inl (MarkedInner.IsLegal.eq_of_displacement h h' hW hW' hE a)
  · obtain ⟨c1, c2⟩ := MarkedInner.IsLegal.double_cases h h' hW hW' hE hw a
    exact Or.inr (Or.inl ⟨c1, c2, a⟩)
  · obtain ⟨c1, c2⟩ := MarkedInner.IsLegal.double_cases h' h hW' hW hE.symm hw.symm a
    exact Or.inr (Or.inr ⟨c1, c2, a⟩)

end SkewRibbonRecognition
