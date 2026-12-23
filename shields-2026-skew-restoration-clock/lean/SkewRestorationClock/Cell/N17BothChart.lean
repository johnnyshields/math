/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.N17BothHyp
import SkewRestorationClock.Operators.HeadsBothChartWrap
import SkewRestorationClock.Operators.HeadsBothDelta

/-!
# The chart-level hypotheses of `lem:neighbors`, third case, at the `N = 17` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`, third case).

The source `n17Mate` has span `17 = 5 * 3 + 2` and at most two varying labeled residues, so it has a
proper legal chart of pitch `3` and width `2` (`two_slots_chart`) whose outer is a ribbon of length
`5`.
`n17_both_blocks_of_chart` is `neighbors_both_blocks_of_chart_width` at this chart and the mate
`n17Partner`: every hypothesis, the chart included, is a Lean theorem.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Operators SkewRestorationClock.Windows SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Domino

theorem n17x_varies : (diagramVariesSet n17Mate.cells 3).card ≤ 2 := by decide +kernel

/-- **The chart of the `N = 17` source**: proper legal of pitch `3`, width `2`, ribbon outer of
length `5`. -/
theorem n17_chart : ∃ χ : Chart, IsProperLegalOfPitch χ 3 ∧ χ.IsChartOf n17Mate.cells ∧
    IsRibbon χ.D ∧ χ.ω.width = 2 ∧ span χ.D = 5 := by
  have hB := n17Mate.isConnectedSkew_cells
  have hN : span n17Mate.cells = 5 * 3 + 2 := by
    have h := n17Mate_span
    unfold Prof.span at h
    rw [Prof.span_cells]; omega
  obtain ⟨χ, h1, h2, h3, h4, h5, h6, -, -, h9⟩ :=
    two_slots_chart (p := 3) (M := 5) (w := 2) hB (by norm_num) (by norm_num) (by norm_num) hN
      n17x_varies
  refine ⟨χ, ⟨h1, h3⟩, h2, ⟨h1.1, fun k hk => ?_⟩, h4, h5⟩
  have hk' : k < 5 := by omega
  obtain ⟨e1, -, -⟩ := h9 k hk'
  rw [e1]
  exact n17x_heights k hk'

/-- **`neighbors_both_blocks_of_chart` at the `N = 17` pair**: every hypothesis, the proper legal
chart
included, is a Lean theorem. -/
theorem n17_both_blocks_of_chart : BothBlocksConcl n17Mate n17Partner n17x_hm 3 2 3 := by
  obtain ⟨χ, hχ, hF, hD, hw, hM⟩ := n17_chart
  obtain ⟨c4, c13⟩ := n17x_cut4_13
  have e : Prof.span n17Partner + 1 = 18 := by rw [n17Partner_span]
  have hw3 : 1 * 3 + (2 + 1) ≤ Prof.span n17Mate + 1 := by rw [n17Mate_span]; norm_num
  have hw12 : (3 + 1) * 3 + (2 + 1) ≤ Prof.span n17Mate + 1 := by rw [n17Mate_span]; norm_num
  have a5 : IsCut (antiT (Prof.properPaddedInverse n17Partner)) 5 :=
    isCut_antiT_of (Prof.properPaddedInverse n17Partner) (d := 5) (by rw [e]; exact c13)
  have a14 : IsCut (antiT (Prof.properPaddedInverse n17Partner)) 14 :=
    isCut_antiT_of (Prof.properPaddedInverse n17Partner) (d := 14) (by rw [e]; exact c4)
  exact neighbors_both_blocks_of_chart_width hχ hF hD n17Mate n17Partner 0
    SkewGluing.translate_zero.symm n17Schur n17x_hm hw (by norm_num) (s := 3) (by norm_num)
    (by rw [hM]; norm_num)
    (corner_zero_cast n17Mate n17Partner n17x_hm hw3 c4 (by norm_num) (by norm_num))
    (corner_zero_cast_turn n17Mate n17Partner n17x_hm hw3 a5 (by norm_num) (by norm_num))
    (corner_zero_cast n17Mate n17Partner n17x_hm hw12 c13 (by norm_num) (by norm_num))
    (corner_zero_cast_turn n17Mate n17Partner n17x_hm hw12 a14 (by norm_num) (by norm_num))
    n17x_hone

/-! ### The pair with the roles exchanged: the turned read of the source spans at the head window -/

private theorem n17y_cut {n : ℕ} (P : Profile n) (hsp : Prof.span P = 17) (d : ℕ) (hd1 : 1 ≤ d)
    (hd : d ≤ 17) (h : hAt (profRows P, profCols P) d = 0) :
    IsCut (Prof.properPaddedInverse P) d := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  refine isCut_properPadded_generic P hd1 (by omega) ?_
  have := hAt_eq_heightB P (fun h => by have := cols_pos _ h; omega) (profRows_zero_notMem _)
    (k := k) (by omega)
  show heightB P.cells k = 1
  omega

theorem n17y_varies : (diagramVariesSet n17Partner.cells 3).card ≤ 2 := by decide +kernel

theorem n17y_heights : ∀ j, j < 5 → heightB n17Partner.cells (j * 3 + 2) = 1 := by decide +kernel

/-- The chart of the `N = 17` partner viewed as the source. -/
theorem n17y_chart : ∃ χ : Chart, IsProperLegalOfPitch χ 3 ∧ χ.IsChartOf n17Partner.cells ∧
    IsRibbon χ.D ∧ χ.ω.width = 2 ∧ span χ.D = 5 := by
  have hB := n17Partner.isConnectedSkew_cells
  have hN : span n17Partner.cells = 5 * 3 + 2 := by
    have h := n17Partner_span
    unfold Prof.span at h
    rw [Prof.span_cells]; omega
  obtain ⟨χ, h1, h2, h3, h4, h5, h6, -, -, h9⟩ :=
    two_slots_chart (p := 3) (M := 5) (w := 2) hB (by norm_num) (by norm_num) (by norm_num) hN
      n17y_varies
  refine ⟨χ, ⟨h1, h3⟩, h2, ⟨h1.1, fun k hk => ?_⟩, h4, h5⟩
  have hk' : k < 5 := by omega
  obtain ⟨e1, -, -⟩ := h9 k hk'
  rw [e1]
  exact n17y_heights k hk'

private theorem n17y_win (hw : 9 + (2 + 1) ≤ Prof.span n17Partner + 1) :
    winSel 9 2 hw ((Finset.univ.image (Prof.properRow n17Partner)).map Fin.revPerm.toEmbedding) =
      {0} ∧
    winSel 9 2 hw ((Finset.univ.image (Prof.properCol n17Partner)).map Fin.revPerm.toEmbedding) =
      {Fin.last 2} := by
  have memC : ∀ k : Fin (Prof.span n17Partner + 1),
      k ∈ Finset.univ.image (Prof.properCol n17Partner) ↔ (k : ℕ) ∈ profCols n17Partner :=
    fun k => (mem_image_col n17Partner k).trans (mem_profCols_iff n17Partner k).symm
  have memR : ∀ k : Fin (Prof.span n17Partner + 1),
      k ∈ Finset.univ.image (Prof.properRow n17Partner) ↔ (k : ℕ) ∈ profRows n17Partner :=
    fun k => (mem_image_row n17Partner k).trans (mem_profRows_iff n17Partner k).symm
  have hs : Prof.span n17Partner = 17 := n17Partner_span
  have r8 : 8 ∈ profRows n17Partner := by rw [n17Partner_rows]; decide
  have r7 : 7 ∉ profRows n17Partner := by rw [n17Partner_rows]; decide
  have r6 : 6 ∉ profRows n17Partner := by rw [n17Partner_rows]; decide
  have c8 : 8 ∉ profCols n17Partner := by rw [n17Partner_cols]; decide
  have c7 : 7 ∉ profCols n17Partner := by rw [n17Partner_cols]; decide
  have c6 : 6 ∈ profCols n17Partner := by rw [n17Partner_cols]; decide
  constructor
  · ext x
    fin_cases x
    · simp [winSel, winEmb, Finset.mem_map_equiv, memR, r8, hs]
    · simp [winSel, winEmb, Finset.mem_map_equiv, memR, r7, hs]
    · simp [winSel, winEmb, Finset.mem_map_equiv, memR, r6, hs]
  · ext x
    fin_cases x
    · simp [winSel, winEmb, Finset.mem_map_equiv, memC, c8, hs]
    · simp [winSel, winEmb, Finset.mem_map_equiv, memC, c7, hs]
    · simp [winSel, winEmb, Finset.mem_map_equiv, memC, c6, hs]

/-- **The partner as source at the head window `9`: the plain corner is zero, the turned corner is
not.** -/
theorem n17y_corners :
    Operators.blk (Prof.properPaddedInverse n17Partner) (3 * 3) (3 * 3) (2 + 1) 0 (Fin.last 2) = 0 ∧
      Operators.blk (antiT (Prof.properPaddedInverse n17Partner)) (3 * 3) (3 * 3) (2 + 1) 0
        (Fin.last 2) ≠ 0 := by
  have hspan : Prof.span n17Partner = 17 := n17Partner_span
  have hw : 9 + (2 + 1) ≤ Prof.span n17Partner + 1 := by rw [hspan]; norm_num
  have hz : ∀ d, hAt (profRows n17Partner, profCols n17Partner) d = 0 → 1 ≤ d → d ≤ 17 →
      IsCut (Prof.properPaddedInverse n17Partner) d := fun d h h1 h2 =>
    n17y_cut n17Partner hspan d h1 h2 h
  have h10 : hAt (profRows n17Partner, profCols n17Partner) 10 = 0 := by
    rw [n17Partner_rows, n17Partner_cols]; decide +kernel
  have h9 : hAt (profRows n17Partner, profCols n17Partner) 9 = 0 := by
    rw [n17Partner_rows, n17Partner_cols]; decide +kernel
  have h6 : hAt (profRows n17Partner, profCols n17Partner) 6 = 0 := by
    rw [n17Partner_rows, n17Partner_cols]; decide +kernel
  have c10 := hz 10 h10 (by norm_num) (by norm_num)
  have c9 := hz 9 h9 (by norm_num) (by norm_num)
  have c6 := hz 6 h6 (by norm_num) (by norm_num)
  have e : Prof.span n17Partner + 1 = 18 := by rw [hspan]
  have a9 : IsCut (antiT (Prof.properPaddedInverse n17Partner)) 9 :=
    isCut_antiT_of (Prof.properPaddedInverse n17Partner) (d := 9) (by rw [e]; exact c9)
  have a12 : IsCut (antiT (Prof.properPaddedInverse n17Partner)) (9 + (2 + 1)) :=
    isCut_antiT_of (Prof.properPaddedInverse n17Partner) (d := 9 + (2 + 1)) (by rw [e]; exact c6)
  have hF := Prof.isPaddedInverse_properPaddedInverse n17Partner
  obtain ⟨hF2, -, -⟩ := board_antiT hF (Prof.properPadded_zero_notMem n17Partner)
    (Prof.properPadded_last_notMem n17Partner)
  obtain ⟨s1, s2⟩ := n17y_win hw
  refine ⟨corner_zero_of_cut_in hw c10 (by norm_num) (by norm_num), ?_⟩
  exact window_corner_ne_zero hF2 hw a9 a12 s1 s2

/-- **The partner as source at the head window `9`: the plain corner is zero, the turned corner is
not.** -/
theorem n17y_hone :
    (Operators.blk (Prof.properPaddedInverse n17Partner) (3 * 3) (3 * 3) (2 + 1) 0
          (Fin.last 2) = 0 ∧
        Operators.blk (antiT (Prof.properPaddedInverse n17Partner)) (3 * 3) (3 * 3) (2 + 1) 0
          (Fin.last 2) ≠ 0) ∨
      (Operators.blk (Prof.properPaddedInverse n17Partner) (3 * 3) (3 * 3) (2 + 1) 0
          (Fin.last 2) ≠ 0 ∧
        Operators.blk (antiT (Prof.properPaddedInverse n17Partner)) (3 * 3) (3 * 3) (2 + 1) 0
          (Fin.last 2) = 0) :=
  Or.inl n17y_corners

/-- **`neighbors_both_blocks_of_chart` at the `N = 17` pair with the roles exchanged**: the partner
is
the source, whose turned read spans at the head window `9`; every hypothesis is a Lean theorem. -/
theorem n17_both_blocks_of_chart_turned :
    BothBlocksConcl n17Partner n17Mate n17Partner_span_eq.symm 3 2 3 := by
  obtain ⟨χ, hχ, hF, hD, hw, hM⟩ := n17y_chart
  have e : Prof.span n17Mate + 1 = 18 := by rw [n17Mate_span]
  have c4 : IsCut (Prof.properPaddedInverse n17Mate) 4 :=
    n17y_cut n17Mate n17Mate_span 4 (by norm_num) (by norm_num) n17Mate_hAt.1
  have c13 : IsCut (Prof.properPaddedInverse n17Mate) 13 :=
    n17y_cut n17Mate n17Mate_span 13 (by norm_num) (by norm_num) n17Mate_hAt.2
  have hw3 : 1 * 3 + (2 + 1) ≤ Prof.span n17Partner + 1 := by rw [n17Partner_span]; norm_num
  have hw12 : (3 + 1) * 3 + (2 + 1) ≤ Prof.span n17Partner + 1 := by
    rw [n17Partner_span]; norm_num
  have a5 : IsCut (antiT (Prof.properPaddedInverse n17Mate)) 5 :=
    isCut_antiT_of (Prof.properPaddedInverse n17Mate) (d := 5) (by rw [e]; exact c13)
  have a14 : IsCut (antiT (Prof.properPaddedInverse n17Mate)) 14 :=
    isCut_antiT_of (Prof.properPaddedInverse n17Mate) (d := 14) (by rw [e]; exact c4)
  exact neighbors_both_blocks_of_chart_width hχ hF hD n17Partner n17Mate 0
    SkewGluing.translate_zero.symm n17Schur.symm n17Partner_span_eq.symm hw (by norm_num) (s := 3)
    (by norm_num) (by rw [hM]; norm_num)
    (corner_zero_cast n17Partner n17Mate n17Partner_span_eq.symm hw3 c4 (by norm_num)
      (by norm_num))
    (corner_zero_cast_turn n17Partner n17Mate n17Partner_span_eq.symm hw3 a5 (by norm_num)
      (by norm_num))
    (corner_zero_cast n17Partner n17Mate n17Partner_span_eq.symm hw12 c13 (by norm_num)
      (by norm_num))
    (corner_zero_cast_turn n17Partner n17Mate n17Partner_span_eq.symm hw12 a14 (by norm_num)
      (by norm_num))
    n17y_hone

/-! ### The hypothesis `δ_s ≠ 0` on the mate -/

theorem blk_cast_eq_zero {r r' : ℕ} (PH : Profile (r' + 1)) (PF : Profile (r + 1))
    (hm : Prof.span PH = Prof.span PF) {a w : ℕ}
    (h : Operators.blk (Prof.properPaddedInverse PH) a a (w + 1) 0 (Fin.last w) = 0) :
    Operators.blk (hm ▸ Prof.properPaddedInverse PH) a a (w + 1) 0 (Fin.last w) = 0 := by
  have : ∀ {m' : ℕ} (e : Prof.span PH = m'),
      Operators.blk (e ▸ Prof.properPaddedInverse PH) a a (w + 1) 0 (Fin.last w) = 0 := by
    intro m' e; subst e; exact h
  exact this hm

theorem blk_cast_ne_zero {r r' : ℕ} (PH : Profile (r' + 1)) (PF : Profile (r + 1))
    (hm : Prof.span PH = Prof.span PF) {a w : ℕ}
    (h : Operators.blk (Prof.properPaddedInverse PH) a a (w + 1) 0 (Fin.last w) ≠ 0) :
    Operators.blk (hm ▸ Prof.properPaddedInverse PH) a a (w + 1) 0 (Fin.last w) ≠ 0 := by
  have : ∀ {m' : ℕ} (e : Prof.span PH = m'),
      Operators.blk (e ▸ Prof.properPaddedInverse PH) a a (w + 1) 0 (Fin.last w) ≠ 0 := by
    intro m' e; subst e; exact h
  exact this hm

theorem blk_cast_turn_ne_zero {r r' : ℕ} (PH : Profile (r' + 1)) (PF : Profile (r + 1))
    (hm : Prof.span PH = Prof.span PF) {a w : ℕ}
    (h : Operators.blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1) 0 (Fin.last w) ≠ 0) :
    Operators.blk (antiT (hm ▸ Prof.properPaddedInverse PH)) a a (w + 1) 0 (Fin.last w) ≠ 0 := by
  have : ∀ {m' : ℕ} (e : Prof.span PH = m'),
      Operators.blk (antiT (e ▸ Prof.properPaddedInverse PH)) a a (w + 1) 0 (Fin.last w) ≠ 0 := by
    intro m' e; subst e; exact h
  exact this hm

/-- **`neighbors_both_blocks_of_chart_delta` at the `N = 17` pair**: `δ_s ≠ 0` on the mate (its
plain corner at the window `9` is zero and its turned corner is not) in place of the hypothesis on
the source. -/
theorem n17_both_blocks_of_chart_delta : BothBlocksConcl n17Mate n17Partner n17x_hm 3 2 3 := by
  obtain ⟨χ, hχ, hF, hD, hw, hM⟩ := n17_chart
  obtain ⟨c4, c13⟩ := n17x_cut4_13
  have e : Prof.span n17Partner + 1 = 18 := by rw [n17Partner_span]
  have hw3 : 1 * 3 + (2 + 1) ≤ Prof.span n17Mate + 1 := by rw [n17Mate_span]; norm_num
  have hw12 : (3 + 1) * 3 + (2 + 1) ≤ Prof.span n17Mate + 1 := by rw [n17Mate_span]; norm_num
  have a5 : IsCut (antiT (Prof.properPaddedInverse n17Partner)) 5 :=
    isCut_antiT_of (Prof.properPaddedInverse n17Partner) (d := 5) (by rw [e]; exact c13)
  have a14 : IsCut (antiT (Prof.properPaddedInverse n17Partner)) 14 :=
    isCut_antiT_of (Prof.properPaddedInverse n17Partner) (d := 14) (by rw [e]; exact c4)
  obtain ⟨hz, hnz⟩ := n17y_corners
  exact neighbors_both_blocks_of_chart_delta_width hχ hF hD n17Mate n17Partner 0
    SkewGluing.translate_zero.symm n17Schur n17x_hm hw (by norm_num) (s := 3) (by norm_num)
    (by rw [hM]; norm_num)
    (corner_zero_cast n17Mate n17Partner n17x_hm hw3 c4 (by norm_num) (by norm_num))
    (corner_zero_cast_turn n17Mate n17Partner n17x_hm hw3 a5 (by norm_num) (by norm_num))
    (corner_zero_cast n17Mate n17Partner n17x_hm hw12 c13 (by norm_num) (by norm_num))
    (corner_zero_cast_turn n17Mate n17Partner n17x_hm hw12 a14 (by norm_num) (by norm_num))
    (Or.inl ⟨blk_cast_eq_zero n17Partner n17Mate n17x_hm hz,
      blk_cast_turn_ne_zero n17Partner n17Mate n17x_hm hnz⟩)

end SkewRestorationClock.Cell
