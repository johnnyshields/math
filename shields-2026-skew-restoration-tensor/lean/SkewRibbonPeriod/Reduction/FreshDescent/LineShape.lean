-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/FreshDescent/LineShape.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/FreshDescent/LineShape.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/FreshDescent/LineShape.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.FreshDescent.Descent
import SkewGluing.Lines

/-!
# Marks on a line

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `lem:fresh-descent`), line natives: a legal mark on a row has case (a) and
displacement `(0, q)`; on a column it has either case (b) and displacement with second component
zero, or is the horizontal empty mark with displacement second component one.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

theorem line_mark_shape {ω : MarkedInner} (hω : ω.IsLegal) (hE2 : 2 ≤ ω.E.card)
    (h : LineInner ω) :
    (IsRowDiagram ω.E ∧ ω.case = .a ∧ ω.v.1 = 0) ∨
    (IsColumnDiagram ω.E ∧ ω.case = .b ∧ ω.v.2 = 0) ∨
    (IsColumnDiagram ω.E ∧ ω.case = .a ∧ ω.v.2 = 1 ∧ ω.W = ∅) := by
  rcases h with hrow | hcol
  · left
    obtain ⟨u, hu⟩ := exists_translate_rowCells_of_isRow hω.1.1 hrow
    obtain ⟨s, hs⟩ := hω.exists_isRowMark hu hE2
    refine ⟨hrow, ?_, ?_⟩
    · rw [hs.2.2.2]; rfl
    · rw [hs.2.2.1]; rfl
  · right
    by_cases hW : ω.W.Nonempty
    · left
      have hanti := hω.anti_of_column hW hcol
      have hAT : IsRowDiagram ω.anti.E := isRowDiagram_antitranspose hcol
      have hc2 : 2 ≤ ω.anti.E.card := by
        change 2 ≤ (antitranspose ω.E).card
        rw [card_antitranspose]; exact hE2
      obtain ⟨u, hu⟩ := exists_translate_rowCells_of_isRow hanti.1.1 hAT
      obtain ⟨s, hs⟩ := hanti.exists_isRowMark hu hc2
      refine ⟨hcol, ?_, ?_⟩
      · have h1 : ω.case.anti = .a := by
          have := hs.2.2.2
          exact this
        exact AttachCase.eq_b_of_anti_eq_a h1
      · have h1 : atVec ω.v = (0, (s.q : ℤ)) := hs.2.2.1
        have := congrArg Prod.fst h1
        simp [atVec] at this
        omega
    · right
      have hWe : ω.W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hW
      have hemp : ω.IsEmptyMark := by
        rcases hω.1.2 with h | h
        · exact h
        · exact (h.1.ne_empty hWe).elim
      have hωeq : ω = emptyMarkH ω.E := MarkedInner.eq_emptyMarkH hemp
      refine ⟨hcol, hemp.2.2, ?_, hWe⟩
      have hne := hω.1.1.2.1
      obtain ⟨c, hc⟩ := hcol
      have h1 := hc _ (ne_mem hne)
      have h2 := hc _ (sw_mem hne)
      rw [hemp.2.1]
      simp only [vH, Prod.snd_add, Prod.snd_sub]
      omega

theorem lat_fst (ω : MarkedInner) (d : ℤ × ℤ) :
    (ω.lat d).1 = content d * ω.v.1 + ω.ordSign * d.1 := by
  unfold lat; simp [content, eCell]

theorem lat_snd (ω : MarkedInner) (d : ℤ × ℤ) :
    (ω.lat d).2 = content d * ω.v.2 + ω.ordSign * d.1 := by
  unfold lat; simp [content, eCell]

theorem cell_mem_compose {ω : MarkedInner} (hord : ¬ ω.case.IsMixed) {V : Diagram}
    (hV : V.Nonempty) {x d : ℤ × ℤ} (hx : x ∈ ω.E) (hd : d ∈ V) :
    x + ω.lat d ∈ ω.compose V := by
  rw [mem_compose hV]
  left
  refine ⟨d, hd, ?_⟩
  rw [mem_translate, origin_eq_lat hord]
  simpa using hx

theorem not_mixed_of_line {ω : MarkedInner} (hω : ω.IsLegal) (hE2 : 2 ≤ ω.E.card)
    (h : LineInner ω) : ¬ ω.case.IsMixed := by
  rcases line_mark_shape hω hE2 h with ⟨-, hc, -⟩ | ⟨-, hc, -⟩ | ⟨-, hc, -⟩ <;>
    simp [AttachCase.IsMixed, hc]

/-- Two distinct cells of a row (resp. column) differ in the second (resp. first) coordinate. -/
theorem exists_two_cells {E : Diagram} (h : 2 ≤ E.card) :
    ∃ x ∈ E, ∃ y ∈ E, x ≠ y := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < E.card)
  exact ⟨x, hx, y, hy, hxy⟩

/-- **The quotient native of a line is a line.**  If `E'' = γ ∘ V` (up to translation) with `γ` a
legal mark on a line `E_γ` of at least two cells and `E''` a line, then the outer `V` is a line. -/
theorem quotient_native_line {γ : MarkedInner} {E'' V : Diagram} {t : ℤ × ℤ}
    (hγ : γ.IsLegal) (hE2 : 2 ≤ γ.E.card) (hl : LineInner γ) (hE'' : IsRowDiagram E'' ∨ IsColumnDiagram E'')
    (hV : V.Nonempty) (hEq : E'' = translate t (γ.compose V)) : IsLine V := by
  have hord := not_mixed_of_line hγ hE2 hl
  have mem : ∀ {x d : ℤ × ℤ}, x ∈ γ.E → d ∈ V → x + γ.lat d + t ∈ E'' := by
    intro x d hx hd
    rw [hEq, mem_translate]
    have := cell_mem_compose hord hV hx hd
    simpa using this
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_two_cells hE2
  rcases line_mark_shape hγ hE2 hl with ⟨⟨r0, hr0⟩, hca, hv1⟩ | ⟨⟨c0, hc0⟩, hcb, hv2⟩ |
      ⟨⟨c0, hc0⟩, hca, hv2, hW⟩
  · -- row mark
    have hsg : γ.ordSign = 1 := by simp [ordSign, hca]
    rcases hE'' with ⟨r, hr⟩ | ⟨c, hc⟩
    · left
      refine ⟨r - r0 - t.1, fun d hd => ?_⟩
      have := hr _ (mem hx hd)
      simp only [Prod.fst_add, lat_fst, hsg, hv1, hr0 x hx] at this
      simp only [content] at this
      linarith
    · exfalso
      obtain ⟨d, hd⟩ := hV
      have h1 := hc _ (mem hx hd)
      have h2 := hc _ (mem hy hd)
      simp only [Prod.snd_add] at h1 h2
      have : x.2 = y.2 := by linarith
      exact hxy (Prod.ext (by rw [hr0 x hx, hr0 y hy]) this)
  · -- column mark of case (b)
    have hsg : γ.ordSign = -1 := by simp [ordSign, hcb]
    rcases hE'' with ⟨r, hr⟩ | ⟨c, hc⟩
    · exfalso
      obtain ⟨d, hd⟩ := hV
      have h1 := hr _ (mem hx hd)
      have h2 := hr _ (mem hy hd)
      simp only [Prod.fst_add] at h1 h2
      have : x.1 = y.1 := by linarith
      exact hxy (Prod.ext this (by rw [hc0 x hx, hc0 y hy]))
    · left
      refine ⟨-(c - c0 - t.2), fun d hd => ?_⟩
      have := hc _ (mem hx hd)
      simp only [Prod.snd_add, lat_snd, hsg, hv2, hc0 x hx] at this
      linarith
  · -- horizontal empty mark on a column
    have hsg : γ.ordSign = 1 := by simp [ordSign, hca]
    rcases hE'' with ⟨r, hr⟩ | ⟨c, hc⟩
    · exfalso
      obtain ⟨d, hd⟩ := hV
      have h1 := hr _ (mem hx hd)
      have h2 := hr _ (mem hy hd)
      simp only [Prod.fst_add] at h1 h2
      have : x.1 = y.1 := by linarith
      exact hxy (Prod.ext this (by rw [hc0 x hx, hc0 y hy]))
    · right
      refine ⟨c - c0 - t.2, fun d hd => ?_⟩
      have := hc _ (mem hx hd)
      simp only [Prod.snd_add, lat_snd, hsg, hv2, hc0 x hx, content] at this
      linarith

end SkewRibbonPeriod
