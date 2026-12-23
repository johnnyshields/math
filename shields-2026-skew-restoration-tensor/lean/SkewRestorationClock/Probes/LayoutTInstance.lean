/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/LayoutTInstance.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Probes.P4Final
import SkewRestorationClock.Grid.LayoutTBodyPrimed
import SkewRestorationClock.Grid.LayoutTNarrow

/-!
# `NonribbonLayoutTBody'` at the `p = 4`, `w = 1` chart

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid» (`lem:private-return`).

The chart is `⟨p4OuterS, p4Mark'⟩` of `p4Src`, the mate `H = p4Mate`; the outer `p4OuterS` is not a ribbon (its
heights are `1, 1, 2, 1`).

* `p4_body'` proves the body with `large := {(0, span D)}`: conjuncts 1 and 2 hold because `H` is a composite over the
  mark of the chart (every window carries the words of `ω.E`), and conjunct 3 is vacuous.  This does not use the
  private-return theorem, and it is the same for every composite mate over the mark.
* `p4_noThinRun`: with the trial layout `{(1, 1)}` of `p4_final` (windows `2`, `3` free and consecutive) conjunct 3
  has no thin run: a run through `i = 2` needs all four heights of the outer to be `1`, and the outer is not a ribbon.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Ribbon SkewRestorationClock.Domino SkewRestorationClock.Cell PowerSeries

/-- The chart of `p4Src`. -/
def p4Chart : Chart := ⟨p4OuterS, p4Mark'⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem p4_outerS_data :
    IsConnectedSkew p4OuterS ∧ 2 ≤ p4OuterS.card ∧ 2 ≤ p4Mark'.E.card ∧ span p4OuterS = 4 ∧
      heightB p4OuterS 0 = 1 ∧ heightB p4OuterS 1 = 1 ∧ heightB p4OuterS 2 = 2 ∧
      heightB p4OuterS 3 = 1 := by
  decide +kernel

theorem p4Chart_properLegal : IsProperLegalOfPitch p4Chart 4 := by
  obtain ⟨h1, h2, h3, -⟩ := p4_outerS_data
  exact ⟨⟨h1, h2, h3, p4Mark'_legal⟩, p4Mark'_period⟩

theorem p4Chart_isChartOf : p4Chart.IsChartOf p4Src.cells :=
  ⟨0, by rw [translate_zero]; exact p4Src_cells⟩

theorem p4Chart_not_ribbon : ¬ IsRibbon p4Chart.D := by
  rintro ⟨-, h⟩
  obtain ⟨-, -, -, hs, -, -, h2, -⟩ := p4_outerS_data
  have := h 2 (by show 2 < span p4OuterS; omega)
  have h' : heightB p4OuterS 2 = 1 := this
  omega

theorem p4_cellSchur : cellSchur p4Mate.cells = cellSchur p4Src.cells := by
  rw [cellSchur_cells, cellSchur_cells]; exact p4Schur.symm

/-- Every window of the mate carries the words of the inner of the mark. -/
theorem p4Mate_privateWindowWords {i : ℕ} (hi : i < 4) :
    Grid.PrivateWindowWords p4Mate.cells p4Mark'.E 4 p4Mark'.width i := by
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases p4Mark'_legal
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts p4Mark'_legal hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have key := privateWindowWords_compose p4Mark'_legal p4Mark'_period (by norm_num) hph
    p4OuterM_connected (j := i) (by have := p4_facts.2.1; omega)
  rw [p4Mate_cells]
  exact key

/-- **The body of `NonribbonLayoutT'` at the chart of `p4Src` and the mate `p4Mate`**, with `large` the single
interval `(0, span D)`. -/
theorem p4_body' : NonribbonLayoutTBody' p4Src.cells p4Chart 4 p4Mate.cells := by
  have hD : span p4Chart.D = 4 := p4_outerS_data.2.2.2.1
  refine ⟨p4Mark'.E, fun a l => a = 0 ∧ l = 4, ?_, ?_, ?_⟩
  · rintro a l ⟨rfl, rfl⟩ i _ hi
    exact p4Mate_privateWindowWords (by omega)
  · intro i hi _ _
    exact p4Mate_privateWindowWords (by omega)
  · intro m PH v _ i hi hfree _ _
    exact absurd ⟨by omega, by omega⟩ (hfree 0 4 ⟨rfl, rfl⟩)

/-- **No thin run at the trial layout of `p4_final`**: through `i = 2` (the free windows `2`, `3` of the layout
`{(1, 1)}`) a run `j₀ ≤ 2 < j₀ + M`, `j₀ + M + 1 ≤ 4` with thin outer diagonals does not exist. -/
theorem p4_noThinRun : ¬ ∃ j₀ M : ℕ, j₀ ≤ 2 ∧ 2 < j₀ + M ∧ j₀ + M + 1 ≤ span p4Chart.D ∧
    ∀ k, j₀ ≤ k → k ≤ j₀ + M →
      heightB p4Chart.D k = 1 ∧ heightB p4Chart.D (span p4Chart.D - k - 1) = 1 := by
  rintro ⟨j₀, M, h1, h2, h3, h4⟩
  obtain ⟨-, -, -, hs, -, -, h22, -⟩ := p4_outerS_data
  have hD : span p4Chart.D = 4 := hs
  have := (h4 2 h1 (by omega)).1
  have h' : heightB p4OuterS 2 = 1 := this
  omega

/-- The windows `2`, `3` are free and consecutive for the trial layout `{(1, 1)}`. -/
theorem p4_windows_free : (∀ a l, trialLarge 1 (fun _ => 1) (fun _ => cellD) a l → ¬ (a ≤ 2 ∧ 2 < a + l)) ∧
    (∀ a l, trialLarge 1 (fun _ => 1) (fun _ => cellD) a l → ¬ (a ≤ 3 ∧ 3 < a + l)) := by
  have hc : span cellD = 1 := cellD_span
  refine ⟨?_, ?_⟩ <;> rintro a l ⟨i, hi, rfl, rfl⟩ <;> simp [hc] <;> omega

/-- **The body of `NonribbonLayoutT'` at a chart of width `p - 1`** (conjunct 3 is guarded away). -/
theorem layoutTBody'_of_width_eq_pred (F H : Diagram) (χ : Chart) {p : ℕ} (hw : χ.ω.width + 1 = p) :
    NonribbonLayoutTBody' F χ p H := by
  refine ⟨H, fun _ _ => False, ?_, ?_, ?_⟩
  · intro a l hl
    exact hl.elim
  · intro i _ _ _
    exact Grid.privateWindowWords_of_width_eq_pred hw i
  · intro m PH v _ i _ _ _ h2
    omega

end SkewRestorationClock.Probes
