/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/ChartSourceWitnessT2.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.CalibrationFull
import SkewRestorationClock.Grid.ExtensionFull
import SkewRestorationClock.Grid.ChartMark
import SkewRestorationClock.Grid.T2Pair

/-!
# `lem:extension` and `lem:calibration` for a chart source: the pair with `t = 2`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:extension`, `lem:calibration`) at the pair `t2Src`, `t2Mate` (`p = 3`, `w = 2`, `M = 5`, span
`17`): the source is the chart `pairMark ∘ t2OuterS`, the mate is the composite
`pairMark ∘ t2OuterM` and has the single large component `[3, 11]` of coarse span `2`, a noncell
component, so the induction hypothesis `hIH` is not vacuous.  It holds because the mate is itself a
composite over `pairMark` with `LargeHeights` (`exists_composite_occ`).  Every hypothesis of the
chart-source theorems holds, and the conclusion has `t = 2`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Cell

/-- The proper flags of the mate `t2Mate`. -/
def t2MateFlags : Finset ℕ × Finset ℕ := ({2, 5, 6, 8, 9, 11, 14, 15}, {1, 3, 4, 6, 7, 9, 12, 15})

theorem t2Mate_flags : (profRows t2Mate, profCols t2Mate) = t2MateFlags := by
  rw [t2Mate_rows, t2Mate_cols]; rfl

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem t2Mate_small_heads : ∀ A < 16, ∀ B < 16, ∀ i < 7, (A < B ∧ hAt t2MateFlags A = 0 ∧
    (∀ j < B, A ≤ j → 0 < hAt t2MateFlags (j + 1)) ∧ hAt t2MateFlags (B + 1) = 0) →
    B - A < 3 → (¬ (A < i * 3 ∧ i * 3 ≤ B) ∧ ¬ (A < i * 3 + 2 + 1 ∧ i * 3 + 2 + 1 ≤ B)) := by
  decide +kernel

theorem t2Mate_posComp_lt {A B : ℕ} (h : IsPosComp (profRows t2Mate, profCols t2Mate) A B) :
    A < 16 ∧ B < 16 ∧ (A < B ∧ hAt t2MateFlags A = 0 ∧
      (∀ j < B, A ≤ j → 0 < hAt t2MateFlags (j + 1)) ∧ hAt t2MateFlags (B + 1) = 0) := by
  rw [t2Mate_flags] at h
  have hb := (posComp_b h).1
  have hB : B < 16 := by
    have : ∀ b ∈ t2MateFlags.1, b < 16 := by decide +kernel
    exact this B hb
  rw [isPosComp_iff_bdd] at h
  exact ⟨by omega, hB, h⟩

theorem t2_noSmallCrossing : NoSmallCrossing t2Mate 3 2 := by
  intro A B h0 hl i
  obtain ⟨hA, hB, hh⟩ := t2Mate_posComp_lt h0
  by_cases hi : i < 7
  · exact t2Mate_small_heads A hA B hB i hi hh hl
  · constructor <;> omega

/-- The chart of the source of the pair. -/
def t2Chart : Chart := ⟨t2OuterS, pairMark⟩

theorem pairMark_span_E : span pairMark.E = 3 + 2 := by
  have hspE : (span pairMark.E : ℤ) = pairMark.period + pairMark.width :=
    pairMark_legal.1.span_eq
  rw [pairMark_period, pairMark_width] at hspE
  exact_mod_cast hspE

theorem t2Chart_proper : t2Chart.IsProperLegal := by
  refine ⟨t2OuterS_connected, ?_, ?_, pairMark_legal⟩
  · have h : span t2OuterS ≤ t2OuterS.card := Finset.card_image_le
    have := t2OuterS_span
    change 2 ≤ t2OuterS.card
    omega
  · have h : span pairMark.E ≤ pairMark.E.card := Finset.card_image_le
    have := pairMark_span_E
    change 2 ≤ pairMark.E.card
    omega

theorem t2Chart_chartOf : t2Chart.IsChartOf t2Src.cells := by
  obtain ⟨v, hv⟩ := t2Src_hv
  exact ⟨-v, eq_translate_symm hv⟩

theorem t2_hKwin : WindowsAgree 3 pairMark.E t2Mate.cells :=
  ⟨⟨(-6, -8), by decide +kernel⟩, ⟨(0, -14), by decide +kernel⟩⟩

/-- The induction hypothesis of the paper at the pair: the mate is a composite over `pairMark` with
`LargeHeights`, so every component of a prime of span above `p + w` is a composite over `pairMark`. -/
theorem t2_hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows t2Mate, profCols t2Mate) A B), 3 ≤ B - A →
    ∀ (S : Setting 3 2 (B - A) (compProfile h0).schur t2Src t2Mate) (k : ℕ), 1 ≤ k →
    k ≤ S.O₂.r → 3 + 2 < span (S.cellOf k) →
    ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = 3 ∧ χ'.ω.width = 2 ∧
      χ'.IsChartOf (S.cellOf k) := by
  intro A B h0 hl S k hk1 hk hbig
  obtain ⟨t, hst⟩ := exists_t_of_setting S hl (by norm_num : 2 < 3)
  have hcsp : span (S.cellOf k) = B - A := by
    rw [S.span_cellOf k hk, if_neg (by omega)]
  have ht2 : 2 ≤ t := by
    by_contra h
    have : t ≤ 1 := by omega
    have : t * 3 ≤ 1 * 3 := Nat.mul_le_mul_right 3 this
    omega
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have hi : i < S.O₂.r := by omega
  obtain ⟨v, hv⟩ := t2Mate_hv
  obtain ⟨D, hD, hsD, u, hu⟩ := exists_composite_occ t2Mate S.O₂ pairMark_legal pairMark_period
    (by norm_num) t2OuterM_connected (eq_translate_symm hv)
    (by rw [t2Mate_span]; exact t2_largeHeights_mate) (t := t) (by omega)
    (by rw [pairMark_width]; exact hst) hi
  refine ⟨⟨D, pairMark⟩, ⟨hD, ?_, ?_, pairMark_legal⟩, pairMark_period, pairMark_width, u, ?_⟩
  · have h : span D ≤ D.card := Finset.card_image_le
    change 2 ≤ D.card
    omega
  · have h : span pairMark.E ≤ pairMark.E.card := Finset.card_image_le
    have := pairMark_span_E
    change 2 ≤ pairMark.E.card
    omega
  · have : S.cellOf (i + 1) = (compProfile (S.O₂.flags.comp i hi)).cells := by
      simp only [Setting.cellOf, hi, dite_true]
    rw [this]
    exact hu

theorem t2Chart_facts : t2Chart.period = ((3 : ℕ) : ℤ) ∧ t2Chart.ω.width = 2 ∧
    span t2Chart.D = 5 :=
  ⟨pairMark_period, pairMark_width, t2OuterS_span⟩

/-- **`lem:extension` at the pair with `t = 2`.** -/
theorem t2_extension_chart_source :
    ∃ (r' : ℕ) (a : ℕ → ℕ) (Dk : ℕ → Diagram), TrialLayout r' 5 a Dk ∧
      ExtendsThrough 3 2 (LargeComp t2Mate 3 2)
        (ratioP t2Mate (pairMark.compose (trialOuter r' 5 a Dk))) ∧
      ExtendsThrough 3 2 (LargeComp t2Mate.rotate 3 2)
        (ratioM t2Mate (pairMark.compose (trialOuter r' 5 a Dk))) :=
  lem_extension_chart_source (r := 7) (p := 3) (w := 2) (M := 5) (P₁ := t2Src) (P₂ := t2Mate)
    t2Schur.symm t2Chart_proper t2Chart_chartOf t2Chart_facts.1 t2Chart_facts.2.1
    t2Chart_facts.2.2 t2_hIH pairMark_legal pairMark_period pairMark_span_E t2_hKwin

/-- **`lem:calibration` at the pair with `t = 2`**: every hypothesis of
`lem_calibration_chart_source` holds, and both ratios of the trial are gridded through `t p` with
the maximum coarse span `t`. -/
theorem t2_calibration_chart_source :
    ∃ t : ℕ, 1 ≤ t ∧ (∃ a, LargeComp t2Mate 3 2 a t) ∧
      (∀ a l, LargeComp t2Mate 3 2 a l → l ≤ t) ∧
      ∃ (r' : ℕ) (a : ℕ → ℕ) (Dk : ℕ → Diagram), TrialLayout r' 5 a Dk ∧
        GriddedBelow 3 (t * 3 + 1) (ratioP t2Mate (pairMark.compose (trialOuter r' 5 a Dk))) ∧
        GriddedBelow 3 (t * 3 + 1) (ratioM t2Mate (pairMark.compose (trialOuter r' 5 a Dk))) :=
  lem_calibration_chart_source (r := 7) (p := 3) (w := 2) (M := 5) (P₁ := t2Src) (P₂ := t2Mate)
    t2Schur.symm t2Chart_proper t2Chart_chartOf t2Chart_facts.1 t2Chart_facts.2.1
    t2Chart_facts.2.2 ⟨3, 11, t2Mate_comp, by norm_num⟩ t2_hIH pairMark_legal pairMark_period
    pairMark_span_E t2_hKwin t2_noSmallCrossing

/-- At the pair with `t = 2` the maximum coarse span is `2`, so the calibration is not the
trivial range `t = 1`. -/
theorem t2_calibration_t_eq_two :
    ∀ t : ℕ, (∃ a, LargeComp t2Mate 3 2 a t) → t = 2 := by
  rintro t ⟨a, A, B, hc, hl, hA, hB⟩
  obtain ⟨hA', hB', hh⟩ := t2Mate_posComp_lt hc
  have key : ∀ A < 16, ∀ B < 16, (A < B ∧ hAt t2MateFlags A = 0 ∧
      (∀ j < B, A ≤ j → 0 < hAt t2MateFlags (j + 1)) ∧ hAt t2MateFlags (B + 1) = 0) →
      3 ≤ B - A → B - A = 8 := by decide +kernel
  have := key A hA' B hB' hh (by omega)
  omega

end SkewRestorationClock.Grid
