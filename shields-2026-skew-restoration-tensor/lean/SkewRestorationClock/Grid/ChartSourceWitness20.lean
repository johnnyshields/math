/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/ChartSourceWitness20.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.CalibrationFull
import SkewRestorationClock.Grid.ExtensionFull
import SkewRestorationClock.Cell.Pair20Grid
import SkewRestorationClock.Cell.Pair20Schur
import SkewRestorationClock.Probes.N20Setting

/-!
# `lem:extension` and `lem:calibration` for a chart source: the `N = 20` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:extension`, `lem:calibration`) at the pair `pairSrc`, `pairMate` (`p = 3`, `w = 2`, `M = 6`):
the source is the chart `pairMark' ∘ srcOuter`, the mate has the two large components `[6, 11]`,
`[12, 17]`, both of coarse span one.  Every hypothesis of `lem_extension_chart_source` and of
`lem_calibration_chart_source` holds here: the induction hypothesis `hIH` because every large
positive component has span `5 = p + w` (so no cell has span above `p + w`), the legal mark of `K` is
`pairMark'`, and `NoSmallCrossing` by evaluation on the flags of the mate.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Cell

theorem pairMate_comp_spans : ∀ A < 19, ∀ B < 19, (A < B ∧ hAt mateFlags A = 0 ∧
    (∀ j < B, A ≤ j → 0 < hAt mateFlags (j + 1)) ∧ hAt mateFlags (B + 1) = 0) →
    (B - A < 3 ∨ B - A = 5) := by decide +kernel

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem pairMate_small_heads : ∀ A < 19, ∀ B < 19, ∀ i < 8, (A < B ∧ hAt mateFlags A = 0 ∧
    (∀ j < B, A ≤ j → 0 < hAt mateFlags (j + 1)) ∧ hAt mateFlags (B + 1) = 0) →
    B - A < 3 → (¬ (A < i * 3 ∧ i * 3 ≤ B) ∧ ¬ (A < i * 3 + 2 + 1 ∧ i * 3 + 2 + 1 ≤ B)) := by
  decide +kernel

theorem pairMate_posComp_lt {A B : ℕ} (h : IsPosComp (profRows pairMate, profCols pairMate) A B) :
    A < 19 ∧ B < 19 ∧ (A < B ∧ hAt mateFlags A = 0 ∧
      (∀ j < B, A ≤ j → 0 < hAt mateFlags (j + 1)) ∧ hAt mateFlags (B + 1) = 0) := by
  rw [pairMate_flags] at h
  have hb := (posComp_b h).1
  have hB : B < 19 := by
    have : ∀ b ∈ mateFlags.1, b < 19 := by decide +kernel
    exact this B hb
  rw [isPosComp_iff_bdd] at h
  exact ⟨by omega, hB, h⟩

/-- The chart of the source of the pair. -/
def pairChart : Chart := ⟨srcOuter, pairMark'⟩

theorem pairChart_proper : pairChart.IsProperLegal := by
  refine ⟨srcOuter_connected, ?_, ?_, pairMark'_legal⟩
  · have h : span srcOuter ≤ srcOuter.card := Finset.card_image_le
    have := srcOuter_span
    change 2 ≤ srcOuter.card
    omega
  · have hspE : (span pairMark'.E : ℤ) = pairMark'.period + pairMark'.width :=
      pairMark'_legal.1.span_eq
    rw [pairMark'_period, pairMark'_width] at hspE
    have h : span pairMark'.E ≤ pairMark'.E.card := Finset.card_image_le
    have : span pairMark'.E = 5 := by exact_mod_cast hspE
    change 2 ≤ pairMark'.E.card
    omega

theorem pairChart_chartOf : pairChart.IsChartOf pairSrc.cells :=
  ⟨0, by rw [translate_zero]; exact pairSrc_cells⟩

theorem pairMark'_span_E : span pairMark'.E = 3 + 2 := by
  have hspE : (span pairMark'.E : ℤ) = pairMark'.period + pairMark'.width :=
    pairMark'_legal.1.span_eq
  rw [pairMark'_period, pairMark'_width] at hspE
  exact_mod_cast hspE

/-- The induction hypothesis of the paper holds at the pair: every large positive component of the
mate has span `p + w`. -/
theorem pair_hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows pairMate, profCols pairMate) A B),
    3 ≤ B - A → ∀ (S : Setting 3 2 (B - A) (compProfile h0).schur pairSrc pairMate) (k : ℕ),
    1 ≤ k → k ≤ S.O₂.r → 3 + 2 < span (S.cellOf k) →
    ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = 3 ∧ χ'.ω.width = 2 ∧
      χ'.IsChartOf (S.cellOf k) := by
  intro A B h0 hl S k hk1 hk hbig
  exfalso
  obtain ⟨hA, hB, hh⟩ := pairMate_posComp_lt h0
  have h5 : B - A = 5 := by
    rcases pairMate_comp_spans A hA B hB hh with h | h <;> omega
  rw [S.span_cellOf k hk, if_neg (by omega)] at hbig
  omega

theorem pair_noSmallCrossing : NoSmallCrossing pairMate 3 2 := by
  intro A B h0 hl i
  obtain ⟨hA, hB, hh⟩ := pairMate_posComp_lt h0
  by_cases hi : i < 8
  · exact pairMate_small_heads A hA B hB i hi hh hl
  · constructor <;> omega

theorem pair_hKwin : WindowsAgree 3 pairMark'.E pairMate.cells :=
  ⟨⟨(-3, 6), by decide +kernel⟩, ⟨(4, -2), by decide +kernel⟩⟩

theorem pairChart_facts : pairChart.period = ((3 : ℕ) : ℤ) ∧ pairChart.ω.width = 2 ∧
    span pairChart.D = 6 :=
  ⟨pairMark'_period, pairMark'_width, srcOuter_span⟩

/-- **`lem:extension` at the `N = 20` pair**, for the chart source `pairMark' ∘ srcOuter` and the
mate `pairMate`. -/
theorem n20_extension_chart_source :
    ∃ (r' : ℕ) (a : ℕ → ℕ) (Dk : ℕ → Diagram), Probes.TrialLayout r' 6 a Dk ∧
      ExtendsThrough 3 2 (LargeComp pairMate 3 2)
        (ratioP pairMate (pairMark'.compose (Probes.trialOuter r' 6 a Dk))) ∧
      ExtendsThrough 3 2 (LargeComp pairMate.rotate 3 2)
        (ratioM pairMate (pairMark'.compose (Probes.trialOuter r' 6 a Dk))) :=
  lem_extension_chart_source (r := 8) (p := 3) (w := 2) (M := 6) (P₁ := pairSrc) (P₂ := pairMate)
    pairSchur pairChart_proper pairChart_chartOf pairChart_facts.1 pairChart_facts.2.1
    pairChart_facts.2.2 pair_hIH pairMark'_legal pairMark'_period pairMark'_span_E pair_hKwin

/-- **`lem:calibration` at the `N = 20` pair**: every hypothesis of `lem_calibration_chart_source`
holds, and the conclusion is the gridding of both ratios of a trial through `t p` with `t = 1`. -/
theorem n20_calibration_chart_source :
    ∃ t : ℕ, 1 ≤ t ∧ (∃ a, LargeComp pairMate 3 2 a t) ∧
      (∀ a l, LargeComp pairMate 3 2 a l → l ≤ t) ∧
      ∃ (r' : ℕ) (a : ℕ → ℕ) (Dk : ℕ → Diagram), Probes.TrialLayout r' 6 a Dk ∧
        GriddedBelow 3 (t * 3 + 1)
          (ratioP pairMate (pairMark'.compose (Probes.trialOuter r' 6 a Dk))) ∧
        GriddedBelow 3 (t * 3 + 1)
          (ratioM pairMate (pairMark'.compose (Probes.trialOuter r' 6 a Dk))) :=
  lem_calibration_chart_source (r := 8) (p := 3) (w := 2) (M := 6) (P₁ := pairSrc)
    (P₂ := pairMate) pairSchur pairChart_proper pairChart_chartOf pairChart_facts.1
    pairChart_facts.2.1 pairChart_facts.2.2 ⟨6, 11, pairMate_comp1, by norm_num⟩ pair_hIH
    pairMark'_legal pairMark'_period pairMark'_span_E pair_hKwin pair_noSmallCrossing

end SkewRestorationClock.Grid
