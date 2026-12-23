/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeHeadsBetweenN20.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.FreeHeadsBetweenChart
import SkewRestorationClock.Grid.ChartSourceWitness20
import SkewRestorationClock.Cell.Pair20Hfree

/-!
# `FirstHeadBetween` at the free first head of the `N = 20` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, the proof of `thm:pitch` (free heads) at the chart source
`pairMark' ∘ srcOuter` of `pairSrc` and its mate `pairMate` (`p = 3`, `w = 2`, `M = 6`; large components
`[6, 11]`, `[12, 17]`, so the heads `2, 3, 4, 5` are covered and the head `1` is free).  The cuts come from
`firstHeadBetween_free_chart_source`; the initial inclusion `Incl 2 3` is a finite check and `eq:free-first` is
`Cell.pair_hfree`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Cell PowerSeries

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000

theorem pairMate_no_comp_at3 : ∀ B < 19, B - 3 = 5 → ¬ (3 < B ∧ hAt mateFlags 3 = 0 ∧
    (∀ j < B, 3 ≤ j → 0 < hAt mateFlags (j + 1)) ∧ hAt mateFlags (B + 1) = 0) := by
  decide +kernel

/-- **The initial inclusion at the first internal head of `pairMate`.** -/
theorem pairMate_incl_first :
    Incl 2 3 (by rw [pairMate_span]; norm_num) (by rw [pairMate_span]; norm_num)
      (Finset.univ.image (Prof.properCol pairMate)) (Finset.univ.image (Prof.properRow pairMate)) := by
  unfold Incl winSel
  decide +kernel

/-- **`FirstHeadBetween` at the free first head of the `N = 20` pair, from the calibration.** -/
theorem n20_firstHeadBetween (hw0 : 0 + (2 + 1) ≤ Prof.span pairMate + 1)
    (hws : 1 * 3 + (2 + 1) ≤ Prof.span pairMate + 1) (hbm : 6 * 3 + 2 = Prof.span pairMate) :
    FirstHeadBetween (Finset.univ.image (Prof.properCol pairMate))
      (Finset.univ.image (Prof.properRow pairMate)) (1 * 3) (6 * 3) 2 hbm hw0 hws := by
  refine firstHeadBetween_free_chart_source (r := 8) (P₁ := pairSrc) (P₂ := pairMate) pairSchur
    pairChart_proper pairChart_chartOf pairChart_facts.1 pairChart_facts.2.1 pairChart_facts.2.2
    ⟨6, 11, pairMate_comp1, by norm_num⟩ pair_hIH pairMark'_legal pairMark'_period pairMark'_span_E
    pair_hKwin (by norm_num) ?_ hbm hw0 hws ?_ ?_
  · rintro ⟨a, l, ⟨A, B, h0, hl, hA, hB⟩, h1, h2⟩
    obtain ⟨hA19, hB19, hh⟩ := pairMate_posComp_lt h0
    have h5 : B - A = 5 := by
      rcases pairMate_comp_spans A hA19 B hB19 hh with h | h <;> omega
    have hpos : 0 < a := by
      have := isPosComp_start_pos pairMate h0
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp at hA; omega
      · exact ha
    have ha1 : a = 1 := by omega
    subst ha1
    exact pairMate_no_comp_at3 B hB19 (by omega) ⟨by omega, by simpa [hA] using hh.2.1,
      by simpa [hA] using hh.2.2.1, hh.2.2.2⟩
  · simpa using pairMate_incl_first
  · intro x hx
    have := pair_hfree x hx
    simpa using this

end SkewRestorationClock.Grid
