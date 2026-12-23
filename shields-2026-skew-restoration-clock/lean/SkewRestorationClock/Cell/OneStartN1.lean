/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.FreeFirstAll
import SkewRestorationClock.Grid.UpperWitnessP4

/-!
# A one-start instance: `hFreeT_of_border_data_all` at the `p = 4`, `w = 1` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`) and «Admitting a mark on a single copy» (`prop:admission`, the
one-start case).

The source `p4Src` (chart `p4Chart` of pitch `4`, width `1`, outer of span `4` with heights
`1, 1, 2, 1`) and its Schur mate `p4Mate` have a single large component of the mate, the cell `[4, 9]`
(`p4_classify`).  The mate opens it at the head `1` in the plain read; the half-turn has no interval
at the head `1`.  This is the pattern of `hFreeT`: `p4_hFreeT` is `hFreeT_of_border_data_all` with
every hypothesis a theorem (the cell `K = compProfile p4Mate_comp`, the windows of the mate by
`windows_of_chart_source`, the cell setting `hcells`, `hKwin`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation SkewRestorationClock.Probes
  PowerSeries Matrix

/-- The cell of the mate. -/
noncomputable abbrev p4K : Profile ((compSet (profCols p4Mate) 4 9).card - 1) :=
  compProfile p4Mate_comp

theorem p4K_span : Prof.span p4K = 4 + 1 := by
  have := span_compProfile p4Mate_comp
  rw [this]

theorem p4Mate_cells_unique (A B : ℕ) (h : IsPosComp (profRows p4Mate, profCols p4Mate) A B)
    (hl : 4 ≤ B - A) : B = A + (4 + 1) := by
  obtain ⟨rfl, rfl⟩ := p4_classify h hl
  rfl

theorem p4K_Kwin : ∀ g, IsPosComp (profRows p4Mate, profCols p4Mate) g (g + (4 + 1)) →
    (∀ x, 1 ≤ x → x ≤ 4 + 1 → (g + x ∈ profCols p4Mate ↔ x ∈ profCols p4K)) ∧
      (∀ x, x < 4 + 1 → (g + x ∈ profRows p4Mate ↔ x ∈ profRows p4K)) := by
  intro g hg
  obtain ⟨rfl, -⟩ := p4_classify hg (by omega)
  obtain ⟨hR, hC⟩ := compProfile_flags_iff p4Mate p4Mate_comp
  refine ⟨fun x h1 h2 => ?_, fun x hx => ?_⟩
  · rcases lt_or_eq_of_le h2 with hlt | rfl
    · have := hC x (by omega)
      change _ ↔ x ∈ profCols (compProfile p4Mate_comp)
      rw [this]
      exact ⟨fun hh => ⟨by omega, hh⟩, fun hh => hh.2⟩
    · have h5 : 5 ∉ profCols p4K := fun hh => by
        have := cols_lt_span p4K hh
        rw [p4K_span] at this
        omega
      have h9 : 4 + (4 + 1) ∉ profCols p4Mate := by rw [p4Mate_cols]; decide
      exact ⟨fun hh => absurd hh h9, fun hh => absurd hh h5⟩
  · exact (hR x (by omega)).symm

theorem p4K_windowsAgree : WindowsAgree 4 p4K.cells p4Mate.cells := by
  obtain ⟨S, -⟩ := p4_setting
  have hχ := p4Chart_properLegal
  have hD : span p4Chart.D = 4 := p4_outerS_data.2.2.2.1
  have hN : SkewGluing.span p4Src.cells = 4 * 4 + 1 := by
    rw [Prof.span_cells (P := p4Src)]; exact p4Src_span
  have hLH := Domino.chart_largeHeights (χ := p4Chart) (p := 4) hχ (v := 0)
    (P := p4Src) (by rw [translate_zero]; exact p4Src_cells)
  have hr := S.O₂.r_pos
  have hWA := Probes.windows_of_chart_source S hχ.1 p4Chart_isChartOf hχ.2 p4Mark'_width
    (by norm_num) (by omega : 2 ≤ 4) (by norm_num) (by norm_num) hN hLH (t := 1) le_rfl
    (by show 9 - 4 = 1 * 4 + p4Mark'.width; rw [p4Mark'_width]) 1 hr
  have hcell : S.cellOf 1 = (compProfile (S.O₂.flags.comp 0 hr)).cells := by
    simp [Windows.Setting.cellOf, hr]
  rw [hcell] at hWA
  have h4 : S.O₂.a 1 = 4 := by
    have hc := S.O₂.flags.comp 0 hr
    rw [S.O₂.e_eq 0 hr] at hc
    exact (p4_classify hc (by omega)).1
  have key : ∀ (a e : ℕ) (h : Ribbon.IsPosComp (profRows p4Mate, profCols p4Mate) a e), a = 4 →
      e = 9 → WindowsAgree 4 (compProfile h).cells p4Mate.cells →
      WindowsAgree 4 p4K.cells p4Mate.cells := by
    intro a e h ha he hw
    subst ha; subst he
    exact hw
  have he9 : S.O₂.e 0 = 9 := by rw [S.O₂.e_eq 0 hr, h4]
  exact key _ _ (S.O₂.flags.comp 0 hr) h4 he9 hWA

theorem p4Mate_pattern_T :
    (∃ l, LargeComp p4Mate 4 1 1 l) ∧ ¬ ∃ a l, LargeComp p4Mate 4 1 a l ∧ a + l = (3 + 1) - 1 := by
  refine ⟨⟨1, 4, 9, p4Mate_comp, by norm_num, rfl, by norm_num⟩, ?_⟩
  rintro ⟨a, l, ⟨A, B, hc, hl, hA, hB⟩, hal⟩
  obtain ⟨rfl, rfl⟩ := p4_classify hc hl
  omega

/-- **`hFreeT_of_border_data_all` at the `p = 4`, `w = 1` pair**: the chart source `p4Src`, its Schur mate
`p4Mate` (single large component the cell `[4, 9]`, opened at the head `1` of the plain read, no interval
at the head `1` of the half-turn). -/
theorem p4_hFreeT :
    ∀ x, rhoRow 1 (boardW (Prof.span p4Mate) (Prof.properPaddedInverse p4Mate) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span p4Mate) (antiT (Prof.properPaddedInverse p4Mate)) jtSeries)
          4 4 (1 + 1) *ᵥ x =
        Operators.blk (projOp (Prof.span p4Mate) (antiT (Prof.properPaddedInverse p4Mate)) jtSeries)
          (Prof.span p4Mate - 1) (Prof.span p4Mate - 1) (1 + 1) *ᵥ x := by
  obtain ⟨hini, hterm⟩ := words_of_WA p4Mate p4K (p := 4) (w := 1) (by norm_num) p4K_span
    (by rw [p4Mate_span]; norm_num) p4K_windowsAgree
  exact hFreeT_of_border_data_all (M' := 3) p4K p4Schur p4Chart_properLegal.1 p4Chart_isChartOf
    p4Chart_properLegal.2 p4Mark'_width p4_outerS_data.2.2.2.1 p4K_span hini hterm
    p4Mate_cells_unique p4K_Kwin p4Mate_pattern_T

end SkewRestorationClock.Cell
