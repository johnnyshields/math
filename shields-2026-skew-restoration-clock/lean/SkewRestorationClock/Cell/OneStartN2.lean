/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.OneStartN1

/-!
# An adjacent one-start instance: `hFreeP_of_border_data_all` at `p4Src` as its own mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`).  The trivial mate `P₂ = P₁ = p4Src` is a Schur mate; its single
large component is the cell `[8, 13]` (`p4Src_classify`), which ends at `M p + w - p` (`M = 4`): the
half-turn opens a cell at the head `1`, the plain read is free there, and the outer has
`H_D(M' - 1) = H_D(2) = 2`, the adjacent case in which the last shape of `SourceHeadSums` fails.
`p4_hFreeP_self` is `hFreeP_of_border_data_all` at it with every hypothesis a theorem.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation SkewRestorationClock.Probes
  PowerSeries Matrix

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
/-- **The positive components of span at least `4` of the source reduce to `[8, 13]`.** -/
theorem p4Src_classify {A B : ℕ} (h : IsPosComp (profRows p4Src, profCols p4Src) A B)
    (hl : 4 ≤ B - A) : A = 8 ∧ B = 13 := by
  have hb := rows_lt_span p4Src (posComp_b h).1
  rw [p4Src_span] at hb
  rw [p4Src_flags, isPosComp_iff_bdd] at h
  have key : ∀ a < 17, ∀ b < 17, (a < b ∧ hAt p4SrcFlags a = 0 ∧
      (∀ j < b, a ≤ j → 0 < hAt p4SrcFlags (j + 1)) ∧ hAt p4SrcFlags (b + 1) = 0) →
      4 ≤ b - a → a = 8 ∧ b = 13 := by
    decide +kernel
  have hA : A < 17 := by omega
  exact key A hA B hb h hl

/-- The cell of the source. -/
noncomputable abbrev p4K' : Profile ((compSet (profCols p4Src) 8 13).card - 1) :=
  compProfile p4Src_comp

theorem p4K'_span : Prof.span p4K' = 4 + 1 := by
  have := span_compProfile p4Src_comp
  rw [this]

theorem p4Src_cells_unique (A B : ℕ) (h : IsPosComp (profRows p4Src, profCols p4Src) A B)
    (hl : 4 ≤ B - A) : B = A + (4 + 1) := by
  obtain ⟨rfl, rfl⟩ := p4Src_classify h hl
  rfl

theorem p4K'_Kwin : ∀ g, IsPosComp (profRows p4Src, profCols p4Src) g (g + (4 + 1)) →
    (∀ x, 1 ≤ x → x ≤ 4 + 1 → (g + x ∈ profCols p4Src ↔ x ∈ profCols p4K')) ∧
      (∀ x, x < 4 + 1 → (g + x ∈ profRows p4Src ↔ x ∈ profRows p4K')) := by
  intro g hg
  obtain ⟨rfl, -⟩ := p4Src_classify hg (by omega)
  obtain ⟨hR, hC⟩ := compProfile_flags_iff p4Src p4Src_comp
  refine ⟨fun x h1 h2 => ?_, fun x hx => ?_⟩
  · rcases lt_or_eq_of_le h2 with hlt | rfl
    · have := hC x (by omega)
      change _ ↔ x ∈ profCols (compProfile p4Src_comp)
      rw [this]
      exact ⟨fun hh => ⟨by omega, hh⟩, fun hh => hh.2⟩
    · have h5 : 5 ∉ profCols p4K' := fun hh => by
        have := cols_lt_span p4K' hh
        rw [p4K'_span] at this
        omega
      have h13 : 8 + (4 + 1) ∉ profCols p4Src := by rw [p4Src_cols]; decide
      exact ⟨fun hh => absurd hh h13, fun hh => absurd hh h5⟩
  · exact (hR x (by omega)).symm

theorem p4K'_windowsAgree : WindowsAgree 4 p4K'.cells p4Src.cells := by
  have hχ := p4Chart_properLegal
  have hN : SkewGluing.span p4Src.cells = 4 * 4 + 1 := by
    rw [Prof.span_cells (P := p4Src)]; exact p4Src_span
  have hLH := Domino.chart_largeHeights (χ := p4Chart) (p := 4) hχ (v := 0)
    (P := p4Src) (by rw [translate_zero]; exact p4Src_cells)
  obtain ⟨S, -, -⟩ := setting_of_component_of_chart (χ := p4Chart) (p := 4) (w := 1) hχ
    (P₁ := p4Src) (P₂ := p4Src) (v := 0) (by rw [translate_zero]; exact p4Src_cells)
    p4Mark'_width rfl rfl p4Src_comp (by norm_num)
  have hr := S.O₂.r_pos
  have hWA := Probes.windows_of_chart_source S hχ.1 p4Chart_isChartOf hχ.2 p4Mark'_width
    (by norm_num) (by omega : 2 ≤ 4) (by norm_num) (by norm_num) hN hLH (t := 1) le_rfl
    (by show 13 - 8 = 1 * 4 + p4Mark'.width; rw [p4Mark'_width]) 1 hr
  have hcell : S.cellOf 1 = (compProfile (S.O₂.flags.comp 0 hr)).cells := by
    simp [Windows.Setting.cellOf, hr]
  rw [hcell] at hWA
  have h8 : S.O₂.a 1 = 8 := by
    have hc := S.O₂.flags.comp 0 hr
    rw [S.O₂.e_eq 0 hr] at hc
    exact (p4Src_classify hc (by omega)).1
  have key : ∀ (a e : ℕ) (h : Ribbon.IsPosComp (profRows p4Src, profCols p4Src) a e), a = 8 →
      e = 13 → WindowsAgree 4 (compProfile h).cells p4Src.cells →
      WindowsAgree 4 p4K'.cells p4Src.cells := by
    intro a e h ha he hw
    subst ha; subst he
    exact hw
  have he13 : S.O₂.e 0 = 13 := by rw [S.O₂.e_eq 0 hr, h8]
  exact key _ _ (S.O₂.flags.comp 0 hr) h8 he13 hWA

theorem p4Src_pattern_P :
    (¬ ∃ l, LargeComp p4Src 4 1 1 l) ∧ ∃ a l, LargeComp p4Src 4 1 a l ∧ a + l = (3 + 1) - 1 := by
  refine ⟨?_, ⟨2, 1, ⟨8, 13, p4Src_comp, by norm_num, rfl, by norm_num⟩, rfl⟩⟩
  rintro ⟨l, A, B, hc, hl, hA, hB⟩
  obtain ⟨rfl, rfl⟩ := p4Src_classify hc hl
  omega

/-- **`hFreeP_of_border_data_all` at the `p = 4`, `w = 1` source as its own mate**: the adjacent case
`H_D(M' - 1) = 2`. -/
theorem p4_hFreeP_self :
    ∀ x, rhoRow 1 (boardW (Prof.span p4Src) (Prof.properPaddedInverse p4Src) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span p4Src) (Prof.properPaddedInverse p4Src) jtSeries) 4 4
          (1 + 1) *ᵥ x =
        Operators.blk (projOp (Prof.span p4Src) (Prof.properPaddedInverse p4Src) jtSeries)
          (Prof.span p4Src - 1) (Prof.span p4Src - 1) (1 + 1) *ᵥ x := by
  obtain ⟨hini, hterm⟩ := words_of_WA p4Src p4K' (p := 4) (w := 1) (by norm_num) p4K'_span
    (by rw [p4Src_span]; norm_num) p4K'_windowsAgree
  exact hFreeP_of_border_data_all (M' := 3) p4K' rfl p4Chart_properLegal.1 p4Chart_isChartOf
    p4Chart_properLegal.2 p4Mark'_width p4_outerS_data.2.2.2.1 p4K'_span hini hterm
    p4Src_cells_unique p4K'_Kwin p4Src_pattern_P

end SkewRestorationClock.Cell
