/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2UniqueEndW1
import SkewRestorationClock.Compensation.Comp2UnitMarkC
import SkewRestorationClock.Compensation.Comp2SpanningCorner

/-!
# `UniqueEndDiag D 0` at the legal `d = 0` chart `(markC, outer215)`, the source as its own mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:unique-end`, a single unit signature) at the chart `(markC, outer215)` (pitch `2`, width `1`),
whose thin heads `1` and `4` have both corners zero and unequal unit entries
(`markC_unit_disagree`).

For any profile `PF` of the source, the board data `D` of `lem:enter` at the window `2` (thin head
`j = 1`) with the source itself as the mate has `UniqueEndDiag D 0` (`markC_uniqueEndDiag`):
`SrcUnit` holds because the seats of the window that the corner needs are not selected
(`X_3 = 0`, `X_9 = 0`), and the row flag `1` of the plain window equals that of the initial window
(`X_3 = X_1 = 0`).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Grid SkewRestorationClock.Cell
  SkewRestorationClock.Strip SkewRestorationClock.Domino PowerSeries

/-- The chart `(outer215, markC)`. -/
def chartC : Chart := ⟨outer215, markC⟩

theorem chartC_proper : IsProperLegalOfPitch chartC 2 := by
  refine ⟨⟨outer215_connected, ?_, ?_, markC_legal.1⟩, ?_⟩
  · decide +kernel
  · decide +kernel
  · show markC.period = 2
    exact markC_legal.2.2

theorem chartC_width : chartC.ω.width = 1 := markC_legal.2.1

theorem chartC_span : span chartC.D = 4 + 1 := outer215_span

section Words

variable {n : ℕ}

/-- `0` is a column seat of the window of the turn exactly when `X_{span - s} = 1`. -/
theorem row_flag_rev_zero_iff_word (P : Profile n) {s w : ℕ} (hw : s + (w + 1) ≤ Prof.span P + 1)
    (hs0 : s ≠ Prof.span P) (hpos : 1 ≤ s) :
    (0 : Fin (w + 1)) ∈ winSel s w hw
        ((Finset.univ.image (Prof.properRow P)).map Fin.revPerm.toEmbedding) ↔
      wordX P.cells (Prof.span P - s) = 1 := by
  have hws : Prof.span P - s + (0 + 1) ≤ Prof.span P + 1 := by omega
  have hne : Prof.span P - s + ((0 : Fin (0 + 1)) : ℕ) ≠ Prof.span P := by
    simp only [Fin.val_zero]
    omega
  have key := word_iff_mem_properRow P hws 0 hne
  unfold winSel
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Finset.mem_map_equiv]
  have e : (Fin.revPerm : Equiv.Perm (Fin (Prof.span P + 1))).symm (winEmb s w hw 0) =
      winEmb (Prof.span P - s) 0 hws 0 := by
    apply Fin.ext
    simp [winEmb, Fin.revPerm, Fin.rev]
  rw [e, key]
  simp

/-- **`SrcUnit` at width one from the words**: the corner of the window vanishes in both readings
when `X_{s+1} ≠ 1` and `X_{span - s} ≠ 1`. -/
theorem srcUnit_of_words (P : Profile n) {s : ℕ} (hw : s + (1 + 1) ≤ Prof.span P + 1)
    (hpos : 1 ≤ s) (hs0 : s ≠ Prof.span P) (hs1 : s + 1 ≠ Prof.span P)
    (c1 : IsCut (Prof.properPaddedInverse P) s)
    (c2 : IsCut (Prof.properPaddedInverse P) (s + (1 + 1)))
    (k1 : IsCut (antiT (Prof.properPaddedInverse P)) s)
    (k2 : IsCut (antiT (Prof.properPaddedInverse P)) (s + (1 + 1)))
    (hX1 : wordX P.cells (s + 1) ≠ 1) (hX2 : wordX P.cells (Prof.span P - s) ≠ 1) :
    SrcUnit (Prof.properPaddedInverse P) s 1 := by
  have hL := Prof.isPaddedInverse_properPaddedInverse P
  have hL' := Windows.isPaddedInverse_antiT (H := jtSeries) hL
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · rw [eq_last_of_pos rfl y hy]
    by_contra hne
    obtain ⟨-, hI⟩ := mem_of_corner_ne_zero (isPaddedInverse_blk hL hw c1 c2) hne
    have := (word_iff_mem_properRow P hw (Fin.last 1) (by simpa using hs1)).mp (by
      simpa [winSel] using hI)
    exact hX1 (by simpa using this)
  · rw [eq_last_of_pos rfl y hy]
    by_contra hne
    obtain ⟨h0, -⟩ := mem_of_corner_ne_zero (isPaddedInverse_blk hL' hw k1 k2) hne
    exact hX2 ((row_flag_rev_zero_iff_word P hw hs0 hpos).mp h0)

end Words

/-- **The `0`-diagonal at the window `2` of a width-one source taken as its own mate**, from the
words: `X_3`, `X_9` and `X_1` are not `1`. -/
theorem uniqueEnd_source_gen {r w : ℕ} (hw : w = 1) (PF : Profile (r + 1))
    (D : EnterBoardData (Prof.span PF) w 2) (hLH : D.LH = Prof.properPaddedInverse PF)
    (hLF : D.LF = Prof.properPaddedInverse PF) (hspan : Prof.span PF = 11)
    (hX3 : wordX PF.cells 3 ≠ 1) (hX9 : wordX PF.cells 9 ≠ 1) (hX1 : wordX PF.cells 1 ≠ 1) :
    UniqueEndDiag D 0 := by
  subst hw
  have hw0 : 0 + (1 + 1) ≤ Prof.span PF + 1 := by omega
  have hSU : SrcUnit D.LF 2 1 := by
    rw [hLF]
    refine srcUnit_of_words PF D.hws (by norm_num) (by omega) (by omega) ?_ ?_ ?_ ?_ hX3 ?_
    · rw [← hLF]; exact D.cF1
    · rw [← hLF]; exact D.cF2
    · rw [← hLF]; exact D.cG1
    · rw [← hLF]; exact D.cG2
    · have : Prof.span PF - 2 = 9 := by omega
      rw [this]; exact hX9
  have hH' : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) D.CH
      D.IH := hLH ▸ D.hH
  obtain ⟨-, hIH⟩ := padded_sel_unique hH' (Prof.isPaddedInverse_properPaddedInverse PF)
  have hf1 := word_iff_mem_properRow PF D.hws 1 (by simp; omega)
  have hf0 := word_iff_mem_properRow PF hw0 1 (by simp; omega)
  refine uniqueEndDiag_zero_w1_flags D hw0 hSU ?_
  rw [hIH]
  have e1 : (1 : Fin (1 + 1)) ∈ winSel 2 1 D.hws
      (Finset.univ.image (Prof.properRow PF)) ↔ False := by
    unfold winSel
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hf1]
    simpa using hX3
  have e0 : (1 : Fin (1 + 1)) ∈ winSel 0 1 hw0 (Finset.univ.image (Prof.properRow PF)) ↔ False := by
    unfold winSel
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hf0]
    simpa using hX1
  rw [e1, e0]

/-- **`UniqueEndDiag D 0` at the legal `d = 0` chart `(markC, outer215)`, the source being its own
mate**, for every profile of the source.  This is the plain reading at the thin head `j = 1`
(window `2`). -/
theorem markC_uniqueEndDiag {F : Diagram} (hF : chartC.IsChartOf F) {r : ℕ} (PF : Profile (r + 1))
    (u : ℤ × ℤ) (hFeq : F = translate u PF.cells) :
    ∃ D : EnterBoardData (Prof.span PF) chartC.ω.width 2,
      D.LH = Prof.properPaddedInverse PF ∧ UniqueEndDiag D 0 := by
  have hth : ThinAt chartC.D 1 := by unfold ThinAt; decide +kernel
  obtain ⟨hm, D, hLH, hLF⟩ := exists_enterBoardData_thin chartC_proper hF PF PF u hFeq rfl
    chartC_span (j := 1) le_rfl (by norm_num) hth (s := 2) (Or.inl (by norm_num))
  obtain ⟨hspan, -⟩ := thin_heights chartC_proper hF PF u hFeq chartC_span (j := 1) le_rfl
    (by norm_num) hth
  have hspan11 : Prof.span PF = 11 := by rw [hspan, chartC_width]
  -- the words of `PF` are those of the composite
  have hω := markC_legal.1
  have hparC : IsConnectedSkew (markC.compose outer215) := hω.isConnectedSkew_compose
    outer215_connected
  obtain ⟨t, ht⟩ := hF
  have hspF : span F = Prof.span PF := span_cells_of_translate ⟨u, hFeq⟩
  have hspPar : span (markC.compose outer215) = Prof.span PF := by
    have : span F = span (markC.compose outer215) := by
      rw [ht]; exact SkewGluing.span_translate (D := markC.compose outer215) t
    omega
  have hwords : ∀ k, k ≤ Prof.span PF →
      wordX PF.cells k = wordX (markC.compose outer215) k := by
    intro k hk
    obtain ⟨a, -⟩ := word_cells_of_translate (PF := PF) (B := F) ⟨u, hFeq⟩ hk
    rw [ht] at a
    exact a.trans (wordX_translate hparC t (by omega))
  obtain ⟨⟨h3, h9, h1⟩, -⟩ := markC_flags_stationary
  refine ⟨D, hLH, uniqueEnd_source_gen chartC_width PF D hLH hLF hspan11 ?_ ?_ ?_⟩
  · rw [hwords 3 (by omega), h3]; decide
  · rw [hwords 9 (by omega), h9]; decide
  · rw [hwords 1 (by omega), h1]; decide

end SkewRestorationClock.Compensation
