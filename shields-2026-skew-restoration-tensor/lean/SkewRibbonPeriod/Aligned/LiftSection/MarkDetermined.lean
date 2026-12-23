-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/MarkDetermined.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/MarkDetermined.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/MarkDetermined.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.InnerEqWindows

/-!
# A composite depends on the mark only through the inner diagram

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:capped-core-quotient`): two legal marks that are both
empty, or both of positive width with one attachment case and one width, on translates of one
inner diagram, are translates of each other; hence every composite through one is a translate of the
composite through the other.  The only legal marks of a diagram sharing a width are one mark at each
displacement, and two displacements occur only as the ordinary double of cases `(b)` and `(a)`.

For a legal ordinary or empty mark whose rotated inner is a translate of its inner (which the two
inner windows give, by `inner_windows_eq`), `rotate ν = ν.translate u`, so the rotation of a
composite through `ν` is a composite through `ν` itself of the rotated outer.

Checked by `scripts/check_mark_determined.py`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

variable {ν ν' : MarkedInner}

/-- Two legal marks of positive width on one diagram, of one width and one attachment case, are
equal: the displacements agree because two displacements form a double of cases `(b)` and `(a)`. -/
theorem eq_of_same_case (h : ν.IsLegal) (h' : ν'.IsLegal) (hW : ν.W.Nonempty)
    (hW' : ν'.W.Nonempty) (hE : ν'.E = ν.E) (hw : ν'.width = ν.width)
    (hc : ν'.case = ν.case) : ν' = ν := by
  rcases h.displacement_adjacent h' hW hW' hE hw with a | a | a
  · exact h.eq_of_displacement h' hW hW' hE a
  · obtain ⟨c1, c2⟩ := h.double_cases h' hW hW' hE hw a
    rw [c1, c2] at hc
    exact absurd hc (by simp)
  · obtain ⟨c1, c2⟩ := h'.double_cases h hW' hW hE.symm hw.symm a
    rw [c1, c2] at hc
    exact absurd hc (by simp)

/-- **A legal mark of positive width is determined by its inner, width and case up to
translation.** -/
theorem eq_translate_of_inner (h : ν.IsLegal) (h' : ν'.IsLegal) (hW : ν.W.Nonempty)
    (hW' : ν'.W.Nonempty) {u : ℤ × ℤ} (hE : ν'.E = translate u ν.E) (hw : ν'.width = ν.width)
    (hc : ν'.case = ν.case) : ν' = ν.translate u := by
  refine eq_of_same_case (isLegal_translate u h) h' ?_ hW' hE ?_ hc
  · exact hW.image (· + u)
  · rw [width_translate, hw]

/-- **A legal empty mark is determined by its inner up to translation.** -/
theorem eq_translate_of_inner_empty (h : ν.IsLegal) (h' : ν'.IsLegal) (hW : ν.W = ∅)
    (hW' : ν'.W = ∅) {u : ℤ × ℤ} (hE : ν'.E = translate u ν.E) : ν' = ν.translate u := by
  obtain ⟨-, hv, hc⟩ := IsLegalEmpty.isEmptyMark ⟨h, hW⟩
  have e2 := MarkedInner.eq_emptyMarkH (IsLegalEmpty.isEmptyMark ⟨h', hW'⟩)
  have hz : translate u (∅ : Diagram) = ∅ := by unfold SkewGluing.translate; simp
  have : ν.translate u = emptyMarkH (translate u ν.E) := by
    simp only [MarkedInner.translate, emptyMarkH, hW, hz, hv, hc, vH_translate]
  rw [this, ← hE]
  exact e2

/-- The two kinds of agreement of a pair of marks: both empty, or both of positive width with one
width and one attachment case. -/
def SameMarkKind (ν ν' : MarkedInner) : Prop :=
  (ν.W = ∅ ∧ ν'.W = ∅) ∨
    (ν.W.Nonempty ∧ ν'.W.Nonempty ∧ ν'.width = ν.width ∧ ν'.case = ν.case)

theorem eq_translate_of_sameKind (h : ν.IsLegal) (h' : ν'.IsLegal) (hk : SameMarkKind ν ν')
    {u : ℤ × ℤ} (hE : ν'.E = translate u ν.E) : ν' = ν.translate u := by
  rcases hk with ⟨a, b⟩ | ⟨a, b, c, d⟩
  · exact eq_translate_of_inner_empty h h' a b hE
  · exact eq_translate_of_inner h h' a b hE c d

/-- **A composite depends on the mark only through its inner diagram.**  Legal marks of one kind on
translates of one inner give translated composites with every outer. -/
theorem compose_translate_of_inner (h : ν.IsLegal) (h' : ν'.IsLegal) (hk : SameMarkKind ν ν')
    {u : ℤ × ℤ} (hE : ν'.E = translate u ν.E) (D : Diagram) :
    ν'.compose D = translate u (ν.compose D) := by
  rw [eq_translate_of_sameKind h h' hk hE, compose_translate]

/-- **A composite through a mark is a composite through any mark of the same kind on a translate of
its inner**, in the sense of equality of cell sets up to translation. -/
theorem exists_translate_compose_of_inner (h : ν.IsLegal) (h' : ν'.IsLegal)
    (hk : SameMarkKind ν ν') {u : ℤ × ℤ} (hE : ν'.E = translate u ν.E) (D : Diagram) :
    ∃ v, ν'.compose D = translate v (ν.compose D) :=
  ⟨u, compose_translate_of_inner h h' hk hE D⟩

/-! ### Orientation -/

/-- The kind of a mark is preserved by rotation when the mark is empty or ordinary. -/
theorem sameMarkKind_rotate (hk : ν.W = ∅ ∨ (ν.W.Nonempty ∧ (ν.case = .a ∨ ν.case = .b))) :
    SameMarkKind ν ν.rotate := by
  rcases hk with hW | ⟨hW, hc⟩
  · left
    refine ⟨hW, ?_⟩
    simp [MarkedInner.rotate, MarkedInner.upper, hW, SkewGluing.translate, SkewGluing.rotate]
  · right
    refine ⟨hW, rotate_W_nonempty hW, width_rotate ν, ?_⟩
    rcases hc with hc | hc <;> simp [MarkedInner.rotate, hc, AttachCase.rotate]

/-- **Orientation.**  For a legal empty or ordinary mark whose rotated inner is a translate of its
inner, the rotated mark is a translate of the mark. -/
theorem rotate_eq_translate (h : ν.IsLegal)
    (hk : ν.W = ∅ ∨ (ν.W.Nonempty ∧ (ν.case = .a ∨ ν.case = .b))) {u : ℤ × ℤ}
    (hE : SkewGluing.rotate ν.E = translate u ν.E) : ν.rotate = ν.translate u :=
  eq_translate_of_sameKind h (isLegal_rotate h) (sameMarkKind_rotate hk) hE

/-- **Orientation for composites.**  The rotation of a composite through such a mark is a translate
of the composite through the mark itself of the rotated outer. -/
theorem rotate_compose_translate (h : ν.IsLegal)
    (hk : ν.W = ∅ ∨ (ν.W.Nonempty ∧ (ν.case = .a ∨ ν.case = .b))) {u : ℤ × ℤ}
    (hE : SkewGluing.rotate ν.E = translate u ν.E) {D : Diagram} (hD : D.Nonempty) :
    SkewGluing.rotate (ν.compose D) = translate u (ν.compose (SkewGluing.rotate D)) := by
  rw [← rotate_compose hD, rotate_eq_translate h hk hE, compose_translate]

/-- **Orientation from the two inner windows.**  Matched windows of the inner against its own
rotation give the rotated mark as a translate of the mark. -/
theorem rotate_eq_translate_of_windows (h : ν.IsLegal)
    (hk : ν.W = ∅ ∨ (ν.W.Nonempty ∧ (ν.case = .a ∨ ν.case = .b)))
    (h1 : InnerWindows ν.E (SkewGluing.rotate ν.E) ν.period)
    (h2 : InnerWindows (SkewGluing.rotate ν.E) ν.E ν.period) :
    ∃ u : ℤ × ℤ, ν.rotate = ν.translate u := by
  obtain ⟨u, hu⟩ := inner_windows_eq h (isLegal_rotate h) (period_rotate ν).symm
    (width_rotate ν).symm h1 (by simpa [MarkedInner.rotate, SkewGluing.rotate_rotate] using h2)
  exact ⟨u, rotate_eq_translate h hk hu⟩

end SkewRibbonPeriod
