/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/ChartSourceWitnessCuts.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.FreeCutsCalibrated
import SkewRestorationClock.Grid.ChartSourceWitness20
import SkewRestorationClock.Grid.ChartSourceWitnessT2

/-!
# The cuts of the free heads for a chart source: two held pairs

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, first sentence) at the `N = 20` pair and at the pair with `t = 2`.  At the latter
the head `4` is free in the forward read and strictly covered in the turned read (the interval
`[3, 11]` reflects to `[6, 14]`), so its start cut `12` and its end cut `15` are the case that
`start_cut_of_chart` does not reach: `freeHeadCuts_chart_source` proves them from the calibration of
the covering interval.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Cell

theorem n20_freeHeadCuts :
    FreeHeadCuts (Prof.properPaddedInverse pairMate) 3 2 6
      (fun i => ∃ a l, LargeComp pairMate 3 2 a l ∧ a ≤ i ∧ i ≤ a + l) :=
  freeHeadCuts_chart_source (r := 8) (p := 3) (w := 2) (M := 6) (P₁ := pairSrc) (P₂ := pairMate)
    pairSchur pairChart_proper pairChart_chartOf pairChart_facts.1 pairChart_facts.2.1
    pairChart_facts.2.2 ⟨6, 11, pairMate_comp1, by norm_num⟩ pair_hIH pairMark'_legal
    pairMark'_period pairMark'_span_E pair_hKwin

theorem t2_freeHeadCuts :
    FreeHeadCuts (Prof.properPaddedInverse t2Mate) 3 2 5
      (fun i => ∃ a l, LargeComp t2Mate 3 2 a l ∧ a ≤ i ∧ i ≤ a + l) :=
  freeHeadCuts_chart_source (r := 7) (p := 3) (w := 2) (M := 5) (P₁ := t2Src) (P₂ := t2Mate)
    t2Schur.symm t2Chart_proper t2Chart_chartOf t2Chart_facts.1 t2Chart_facts.2.1
    t2Chart_facts.2.2 ⟨3, 11, t2Mate_comp, by norm_num⟩ t2_hIH pairMark_legal pairMark_period
    pairMark_span_E t2_hKwin

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem t2_large_comp_unique : ∀ A < 16, ∀ B < 16, (A < B ∧ hAt t2MateFlags A = 0 ∧
    (∀ j < B, A ≤ j → 0 < hAt t2MateFlags (j + 1)) ∧ hAt t2MateFlags (B + 1) = 0) →
    3 ≤ B - A → A = 3 ∧ B = 11 := by decide +kernel

/-- **Head `4` of the pair with `t = 2`** (free forward, strictly covered in the turned read): both cuts
`12` and `15`, from the calibration of the covering interval. -/
theorem t2_head_four_cuts :
    IsCut (Prof.properPaddedInverse t2Mate) (4 * 3) ∧
      IsCut (Prof.properPaddedInverse t2Mate) (4 * 3 + (2 + 1)) := by
  refine t2_freeHeadCuts 4 (by norm_num) ?_
  rintro ⟨a, l, ⟨A, B, hc, hl, hA, hB⟩, h1, h2⟩
  obtain ⟨hA', hB', hh⟩ := t2Mate_posComp_lt hc
  obtain ⟨e1, e2⟩ := t2_large_comp_unique A hA' B hB' hh hl
  omega

end SkewRestorationClock.Grid
