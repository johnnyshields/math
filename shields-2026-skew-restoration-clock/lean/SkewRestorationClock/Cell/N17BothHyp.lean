/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.HeadsBothChart
import SkewRestorationClock.Windows.BordersWinThinCorner
import SkewRestorationClock.Cell.N17Unique
import SkewRestorationClock.Cell.PairN17Incl

/-!
# The hypotheses of `neighbors_both_blocks_chart` at the `N = 17` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`, third case, tex lines 423 to 427).

Source `PF = n17Mate`, mate `PH = n17Partner`, `p = 3`, `w = 2`, `M = 5`, `s = 3`: the end windows
are `3` and `12`, the head window `9`.  The heights at every head, the inclusions of the source,
`conjN`
of both profiles, the zero corners of the mate at both end windows in both reads (cuts at `4` and
`13`),
and the source corner at the head window (plain read nonzero by the one-element selection of the
window
`[9, 11]`, turned read zero by the cut of the board at `7`) are Lean theorems; the statement
`n17_both_blocks` is `neighbors_both_blocks_chart` at these data, so the hypotheses of the theorem
are
jointly satisfiable at this pair.  The conclusion holds because the end corners vanish in both reads
(`X_1 = X_k = 0` there).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
    SkewRestorationClock.Words
  PowerSeries SkewRestorationClock.Windows SkewRestorationClock.Grid SkewRestorationClock.Strip
  SkewRestorationClock.Domino

/-- A cut `d` of the board strictly inside the window kills the corner. -/
theorem corner_zero_of_cut_in {m a w d : ℕ} (hw : a + (w + 1) ≤ m + 1)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} (h : IsCut L d) (h1 : a < d)
    (h2 : d ≤ a + w) : Operators.blk L a a (w + 1) 0 (Fin.last w) = 0 := by
  rw [blk_apply_win L hw]
  have := h a (a + w) h1 h2
  unfold Operators.ext at this
  rw [dif_pos ⟨by omega, by omega⟩] at this
  simpa [winEmb] using this

private theorem n17x_cut {n : ℕ} (P : Profile n) (hsp : Prof.span P = 17) (d : ℕ) (hd1 : 1 ≤ d)
    (hd : d ≤ 17) (h : hAt (profRows P, profCols P) d = 0) :
    IsCut (Prof.properPaddedInverse P) d := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  refine isCut_properPadded_generic P hd1 (by omega) ?_
  have := hAt_eq_heightB P (fun h => by have := cols_pos _ h; omega) (profRows_zero_notMem _)
    (k := k) (by omega)
  show heightB P.cells k = 1
  omega

theorem n17x_cut4_13 : IsCut (Prof.properPaddedInverse n17Partner) 4 ∧
    IsCut (Prof.properPaddedInverse n17Partner) 13 :=
  ⟨n17x_cut n17Partner n17Partner_span 4 (by norm_num) (by norm_num) n17Partner_hAt.1,
    n17x_cut n17Partner n17Partner_span 13 (by norm_num) (by norm_num) n17Partner_hAt.2⟩

theorem n17x_conjN : ∃ s, conjN n17Mate = s + 1 := ⟨6, by decide +kernel⟩

theorem n17x_conjN' : ∃ s, conjN n17Partner = s + 1 := ⟨6, by decide +kernel⟩

theorem n17x_outer_span : span n17OuterM = 5 := by decide +kernel

theorem n17x_hsrcIncl {t : ℕ} (ht1 : 1 ≤ t) (ht4 : t ≤ 4)
    (hw : t * 3 + (2 + 1) ≤ Prof.span n17Mate + 1) :
    ∀ CF IF : Finset (Fin (Prof.span n17Mate + 1)),
      IsPaddedInverse (mulMat (Prof.span n17Mate) jtSeries) (Prof.properPaddedInverse n17Mate)
        CF IF →
      Incl 2 (t * 3) (by omega) hw CF IF ∧
      Incl 2 (Prof.span n17Mate + 1 - (t * 3 + (2 + 1))) (by omega) (by omega) CF IF ∧
      Incl 2 (t * 3) (by omega) hw (IF.map Fin.revPerm.toEmbedding)
        (CF.map Fin.revPerm.toEmbedding) ∧
      Incl 2 (Prof.span n17Mate + 1 - (t * 3 + (2 + 1))) (by omega) (by omega)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding) := by
  intro CF IF hsel
  have hb : ∀ j, 1 ≤ j → j ≤ 4 → ∀ hws : j * 3 + (2 + 1) ≤ Prof.span n17Mate + 1,
      Incl 2 (j * 3) (by omega) hws CF IF ∧
        Incl 2 (j * 3) (by omega) hws (IF.map Fin.revPerm.toEmbedding)
          (CF.map Fin.revPerm.toEmbedding) := fun j hj1 hj4 hws =>
    have h := n17Mate_incl CF IF hsel (j * 3) ⟨j, hj1, by rw [n17x_outer_span]; omega, rfl⟩ hws
    ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩
  have hrefl : Prof.span n17Mate + 1 - (t * 3 + (2 + 1)) = (5 - t) * 3 := by
    rw [n17Mate_span]; omega
  have h1 := hb t ht1 ht4 hw
  have h2 := hb (5 - t) (by omega) (by omega) (by rw [n17Mate_span]; omega)
  refine ⟨h1.1, ?_, h1.2, ?_⟩
  · have key : ∀ b, b = (5 - t) * 3 → ∀ (hb0 : 0 + (2 + 1) ≤ Prof.span n17Mate + 1)
        (hb1 : b + (2 + 1) ≤ Prof.span n17Mate + 1), Incl 2 b hb0 hb1 CF IF := by
      rintro b rfl hb0 hb1; exact (hb (5 - t) (by omega) (by omega) hb1).1
    exact key _ hrefl _ _
  · have key : ∀ b, b = (5 - t) * 3 → ∀ (hb0 : 0 + (2 + 1) ≤ Prof.span n17Mate + 1)
        (hb1 : b + (2 + 1) ≤ Prof.span n17Mate + 1),
        Incl 2 b hb0 hb1 (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding) := by
      rintro b rfl hb0 hb1; exact (hb (5 - t) (by omega) (by omega) hb1).2
    exact key _ hrefl _ _

theorem n17x_hm : Prof.span n17Partner = Prof.span n17Mate := n17Partner_span_eq

theorem corner_zero_cast {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hm : Prof.span PH = Prof.span PF) {a w d : ℕ} (hw : a + (w + 1) ≤ Prof.span PF + 1)
    (h : IsCut (Prof.properPaddedInverse PH) d) (h1 : a < d) (h2 : d ≤ a + w) :
    Operators.blk (hm ▸ Prof.properPaddedInverse PH) a a (w + 1) 0 (Fin.last w) = 0 := by
  have hc : IsCut (hm ▸ Prof.properPaddedInverse PH) d := by
    have : ∀ {m' : ℕ} (e : Prof.span PH = m'), IsCut (e ▸ Prof.properPaddedInverse PH) d := by
      intro m' e; subst e; exact h
    exact this hm
  exact corner_zero_of_cut_in hw hc h1 h2

theorem corner_zero_cast_turn {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hm : Prof.span PH = Prof.span PF) {a w d : ℕ} (hw : a + (w + 1) ≤ Prof.span PF + 1)
    (h : IsCut (antiT (Prof.properPaddedInverse PH)) d) (h1 : a < d) (h2 : d ≤ a + w) :
    Operators.blk (antiT (hm ▸ Prof.properPaddedInverse PH)) a a (w + 1) 0 (Fin.last w) = 0 := by
  have hc : IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) d := by
    have : ∀ {m' : ℕ} (e : Prof.span PH = m'),
        IsCut (antiT (e ▸ Prof.properPaddedInverse PH)) d := by
      intro m' e; subst e; exact h
    exact this hm
  exact corner_zero_of_cut_in hw hc h1 h2

private theorem n17x_win9 (hw : 9 + (2 + 1) ≤ Prof.span n17Mate + 1) :
    winSel 9 2 hw (Finset.univ.image (Prof.properCol n17Mate)) = {0} ∧
    winSel 9 2 hw (Finset.univ.image (Prof.properRow n17Mate)) = {Fin.last 2} := by
  have memC : ∀ k : Fin (Prof.span n17Mate + 1),
      k ∈ Finset.univ.image (Prof.properCol n17Mate) ↔ (k : ℕ) ∈ profCols n17Mate := fun k =>
    (mem_image_col n17Mate k).trans (mem_profCols_iff n17Mate k).symm
  have memR : ∀ k : Fin (Prof.span n17Mate + 1),
      k ∈ Finset.univ.image (Prof.properRow n17Mate) ↔ (k : ℕ) ∈ profRows n17Mate := fun k =>
    (mem_image_row n17Mate k).trans (mem_profRows_iff n17Mate k).symm
  have c9 : 9 ∈ profCols n17Mate := by rw [n17Mate_cols]; decide
  have c10 : 10 ∉ profCols n17Mate := by rw [n17Mate_cols]; decide
  have c11 : 11 ∉ profCols n17Mate := by rw [n17Mate_cols]; decide
  have r9 : 9 ∉ profRows n17Mate := by rw [n17Mate_rows]; decide
  have r10 : 10 ∉ profRows n17Mate := by rw [n17Mate_rows]; decide
  have r11 : 11 ∈ profRows n17Mate := by rw [n17Mate_rows]; decide
  constructor
  · ext x
    fin_cases x
    · simp [winSel, winEmb, memC, c9]
    · simp [winSel, winEmb, memC, c10]
    · simp [winSel, winEmb, memC, c11]
  · ext x
    fin_cases x
    · simp [winSel, winEmb, memR, r9]
    · simp [winSel, winEmb, memR, r10]
    · simp [winSel, winEmb, memR, r11]

/-- **The source at the head window `9`: the plain corner is nonzero, the turned corner is zero.**
-/
theorem n17x_hone :
    (Operators.blk (Prof.properPaddedInverse n17Mate) (3 * 3) (3 * 3) (2 + 1) 0 (Fin.last 2) = 0 ∧
        Operators.blk (antiT (Prof.properPaddedInverse n17Mate)) (3 * 3) (3 * 3) (2 + 1) 0
          (Fin.last 2) ≠ 0) ∨
      (Operators.blk (Prof.properPaddedInverse n17Mate) (3 * 3) (3 * 3) (2 + 1) 0 (Fin.last 2) ≠ 0 ∧
        Operators.blk (antiT (Prof.properPaddedInverse n17Mate)) (3 * 3) (3 * 3) (2 + 1) 0
          (Fin.last 2) = 0) := by
  right
  have hspan : Prof.span n17Mate = 17 := n17Mate_span
  have hw : 9 + (2 + 1) ≤ Prof.span n17Mate + 1 := by rw [hspan]; norm_num
  have h9 : hAt (profRows n17Mate, profCols n17Mate) 9 = 0 := by
    rw [n17Mate_rows, n17Mate_cols]; decide +kernel
  have h12 : hAt (profRows n17Mate, profCols n17Mate) 12 = 0 := by
    rw [n17Mate_rows, n17Mate_cols]; decide +kernel
  have h7 : hAt (profRows n17Mate, profCols n17Mate) 7 = 0 := by
    rw [n17Mate_rows, n17Mate_cols]; decide +kernel
  have c9 := n17x_cut n17Mate hspan 9 (by norm_num) (by norm_num) h9
  have c12 := n17x_cut n17Mate hspan 12 (by norm_num) (by norm_num) h12
  have c7 := n17x_cut n17Mate hspan 7 (by norm_num) (by norm_num) h7
  have e : Prof.span n17Mate + 1 = 18 := by rw [hspan]
  have a11 : IsCut (antiT (Prof.properPaddedInverse n17Mate)) 11 :=
    isCut_antiT_of (Prof.properPaddedInverse n17Mate) (d := 11) (by rw [e]; exact c7)
  obtain ⟨s1, s2⟩ := n17x_win9 hw
  refine ⟨?_, corner_zero_of_cut_in hw a11 (by norm_num) (by norm_num)⟩
  exact window_corner_ne_zero (Prof.isPaddedInverse_properPaddedInverse n17Mate) hw c9 c12 s1 s2

theorem n17x_heights : ∀ j, j < 5 → heightB n17Mate.cells (j * 3 + 2) = 1 := by decide +kernel

theorem n17x_heights' : ∀ j, j < 5 → heightB n17Mate.cells ((j + 1) * 3 - 1) = 1 := by
  decide +kernel

/-- **`neighbors_both_blocks_chart` at the `N = 17` pair**: every hypothesis is a Lean theorem. -/
theorem n17_both_blocks : BothBlocksConcl n17Mate n17Partner n17x_hm 3 2 3 := by
  obtain ⟨c4, c13⟩ := n17x_cut4_13
  have e : Prof.span n17Partner + 1 = 18 := by rw [n17Partner_span]
  have hw3 : 1 * 3 + (2 + 1) ≤ Prof.span n17Mate + 1 := by rw [n17Mate_span]; norm_num
  have hw12 : (3 + 1) * 3 + (2 + 1) ≤ Prof.span n17Mate + 1 := by rw [n17Mate_span]; norm_num
  have a5 : IsCut (antiT (Prof.properPaddedInverse n17Partner)) 5 :=
    isCut_antiT_of (Prof.properPaddedInverse n17Partner) (d := 5) (by rw [e]; exact c13)
  have a14 : IsCut (antiT (Prof.properPaddedInverse n17Partner)) 14 :=
    isCut_antiT_of (Prof.properPaddedInverse n17Partner) (d := 14) (by rw [e]; exact c4)
  have hwin : ∀ i, i < 5 → i * 3 + (2 + 1) ≤ Prof.span n17Mate + 1 := fun i hi => by
    rw [n17Mate_span]; omega
  have hspan : Prof.span n17Mate = 5 * 3 + 2 := by rw [n17Mate_span]
  have hsrc : ∀ i, 1 ≤ i → ∀ hi : i < 5, ∀ CF IF : Finset (Fin (Prof.span n17Mate + 1)),
      IsPaddedInverse (mulMat (Prof.span n17Mate) jtSeries) (Prof.properPaddedInverse n17Mate) CF IF
        →
      Incl 2 (i * 3) (by have := hwin i hi; omega) (hwin i hi) CF IF ∧
      Incl 2 (Prof.span n17Mate + 1 - (i * 3 + (2 + 1))) (by have := hwin i hi; omega)
        (by have := hwin i hi; omega) CF IF ∧
      Incl 2 (i * 3) (by have := hwin i hi; omega) (hwin i hi)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding) ∧
      Incl 2 (Prof.span n17Mate + 1 - (i * 3 + (2 + 1))) (by have := hwin i hi; omega)
        (by have := hwin i hi; omega)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding) :=
    fun i hi1 hi CF IF hF => n17x_hsrcIncl hi1 (by omega) (hwin i hi) CF IF hF
  exact neighbors_both_blocks_chart n17Mate n17Partner n17Schur (M := 5) (p := 3) (w := 2)
    (by norm_num) hspan n17x_heights n17x_heights' n17x_hm (by norm_num) hwin n17x_conjN
    n17x_conjN' hsrc (s := 3) (by norm_num) (by norm_num)
    (corner_zero_cast n17Mate n17Partner n17x_hm hw3 c4 (by norm_num) (by norm_num))
    (corner_zero_cast_turn n17Mate n17Partner n17x_hm hw3 a5 (by norm_num) (by norm_num))
    (corner_zero_cast n17Mate n17Partner n17x_hm hw12 c13 (by norm_num) (by norm_num))
    (corner_zero_cast_turn n17Mate n17Partner n17x_hm hw12 a14 (by norm_num) (by norm_num))
    n17x_hone

end SkewRestorationClock.Cell
