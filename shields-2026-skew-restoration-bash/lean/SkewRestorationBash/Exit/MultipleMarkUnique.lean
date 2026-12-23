/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleInnerEq

/-!
# Step 7: marks on one inner

Two legal marks of the same period whose inners are translates of one another are translates, or
the ordinary double of cases `(a)` and `(b)` with displacements differing by `(1,1)`.  In the double
`A ∘_{ω_a} E = AT(A) ∘_{ω_b} E`, so a chart through one mark is a chart through the other.  Hence a
child that is a chart through one mark on the common inner is a chart through any other.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner

theorem marks_same_inner {ω ω' : MarkedInner} (h : ω.IsLegal) (h' : ω'.IsLegal)
    (hq : ω'.period = ω.period) {δ : ℤ × ℤ} (hE : ω'.E = translate δ ω.E) :
    ∃ δ' : ℤ × ℤ, ω'.E = translate δ' ω.E ∧
      (ω' = ω.translate δ' ∨
        (0 < ω.width ∧
          ((ω.case = .a ∧ ω'.case = .b ∧ ω.v = ω'.v + eCell) ∨
            (ω.case = .b ∧ ω'.case = .a ∧ ω'.v = ω.v + eCell)))) := by
  have hz : IsConnectedSkew ({(0, 0)} : Diagram) := isConnectedSkew_singleton (0, 0)
  refine h.equal_periods_cases h' hz hz hq (t := ω'.origin {(0, 0)} (0, 0) + δ -
    ω.origin {(0, 0)} (0, 0)) ?_
  rw [MarkedInner.compose_singleton', MarkedInner.compose_singleton', hE, SkewGluing.translate_translate,
    SkewGluing.translate_translate]
  congr 1
  abel

theorem childThrough_transfer {ω ωi : MarkedInner} (h : ω.IsLegal) (hi : ωi.IsLegal)
    (hq : ωi.period = ω.period) {δ : ℤ × ℤ} (hE : ωi.E = translate δ ω.E) {Y : Diagram}
    (hch : ChildThrough ωi Y) : ChildThrough ω Y := by
  obtain ⟨A, v, hA, hY⟩ := hch
  obtain ⟨δ', hE', hcases⟩ := marks_same_inner h hi hq hE
  rcases hcases with heq | ⟨-, hdouble⟩
  · refine ⟨A, v + δ', hA, ?_⟩
    rw [hY, heq, MarkedInner.compose_translate, SkewGluing.translate_translate]
  · have hAne := hA.2.1
    have hATc := isConnectedSkew_antitranspose hA
    have hE1 : (ω.translate δ').E = ωi.E := by rw [hE']; rfl
    rcases hdouble with ⟨ha, hb, hv⟩ | ⟨hb, ha, hv⟩
    · have hg := MarkedInner.compose_antitranspose_gauge (D := antitranspose A) hATc.2.1
        (ωa := ω.translate δ') (ωb := ωi) hE1 ha hb hv
      rw [antitranspose_antitranspose] at hg
      refine ⟨antitranspose A, v + δ', hATc, ?_⟩
      rw [hY, ← hg, MarkedInner.compose_translate, SkewGluing.translate_translate]
    · have hg := MarkedInner.compose_antitranspose_gauge (D := A) hAne
        (ωa := ωi) (ωb := ω.translate δ') hE1.symm ha hb hv
      refine ⟨antitranspose A, v + δ', hATc, ?_⟩
      rw [hY, hg, MarkedInner.compose_translate, SkewGluing.translate_translate]

end SkewRestorationBash
