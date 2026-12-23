/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Probes.CoveredWindowSizes
import SkewRestorationClock.Probes.CoveredCross
import SkewRestorationClock.Probes.CompositeDataChart
import SkewRestorationClock.Probes.N6Final

/-!
# `covered_window_trace_sizes` at the `p = 4`, `w = 2`, `N = 26` pair: mate and trial differ

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`).

The mate `n6B = markP4W2 ∘ m6MateOuter` has the large components `[4, 10]` and `[12, 18]`
(`a = 1, 3`, `l = 1`); the trial `n6T = markP4W2 ∘ trialOuter 2 6 n6A cellD` is a different board of
the same span with the same words there.  Every hypothesis of `covered_window_trace_sizes` holds:

* the cuts of both proper boards at `4 a` and `4 a + 7` are the heights `1` at `4 a - 1`, `4 a + 6`;
* `hL` is `blk_eq_of_winSel_eq_sizes`, the window selections being read off the words, which agree
  on the component (`decide`);
* the gauge ratio `trialRatio n6Mate n6T` agrees with `1` below `4` (`n6_calibration`), so it is
  gridded below `D = 4` with constant term `1`; the ratio is not asserted to be `1` beyond;
* `hcross` is the row bound of the trial strip (`hcross_of_stripRows`, `composite_data_of_chart`);
* `hstp` is the stationarity of the trial strip at the window `a`.

`n6_covered_trace`: the traces of the greatest-displacement shifts of the mate's block at the covered
window `3 + 4 a` equal those of the trial's block at the window `0`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid SkewRestorationClock.Cell PowerSeries Matrix

-- kernel evaluation of the heights and words of two boards of span 26
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem n6_cov_data :
    (heightB n6B 3 = 1 ∧ heightB n6B 10 = 1 ∧ heightB n6T 3 = 1 ∧ heightB n6T 10 = 1 ∧
      ∀ k < 11, 4 ≤ k → wordX n6B k = wordX n6T k ∧ wordY n6B k = wordY n6T k) ∧
    (heightB n6B 11 = 1 ∧ heightB n6B 18 = 1 ∧ heightB n6T 11 = 1 ∧ heightB n6T 18 = 1 ∧
      ∀ k < 19, 12 ≤ k → wordX n6B k = wordX n6T k ∧ wordY n6B k = wordY n6T k) := by
  decide +kernel

-- elaboration unfolds the profiles of two boards of span 26
set_option maxHeartbeats 3200000 in
/-- The core for the component starting at the coarse position `a`: all hypotheses of
`covered_window_trace_sizes` at the mate `n6B` and the trial `n6T`. -/
theorem n6_covered_core (a : ℕ) (ha : a ≤ 3) (ha1 : 1 ≤ a)
    (g1 : heightB n6B (a * 4 - 1) = 1) (g2 : heightB n6B (a * 4 + 6) = 1)
    (g3 : heightB n6T (a * 4 - 1) = 1) (g4 : heightB n6T (a * 4 + 6) = 1)
    (hwd : ∀ k, a * 4 ≤ k → k ≤ a * 4 + 6 →
      wordX n6B k = wordX n6T k ∧ wordY n6B k = wordY n6T k) (v : ℕ) :
    Matrix.trace (shiftMat (4 - 2 - 2 + 1) v *
        blk (projOp (Prof.span n6Mate) (Prof.properPaddedInverse n6Mate) jtSeries)
          ((2 + 1) + (a + 0) * 4) ((2 + 1) + (a + 0) * 4) (4 - 2 - 2 + 1)) =
      Matrix.trace (shiftMat (4 - 2 - 2 + 1) v *
        blk (projOp (Prof.span (cellProfile n6T).2) (bdL n6T) jtSeries) (2 + 1) (2 + 1)
          (4 - 2 - 2 + 1)) := by
  have hT := trialOuter_connected n6_layout
  have hTs := trialOuter_span n6_layout
  have hTc : IsConnectedSkew n6T := markP4W2_legal.isConnectedSkew_compose hT
  have hsT : span n6T = 26 := by
    have := span_compose_nat markP4W2_legal markP4W2_period hT
    rw [hTs, markP4W2_width] at this; simpa using this
  have hspT : Prof.span (cellProfile n6T).2 = 26 := by
    rw [Domino.span_cellProfile hTc]; exact hsT
  obtain ⟨SFp, -, stp, -, -⟩ := composite_data_of_chart (p := 4) (M := 6) (w := 2)
    (A := trialOuter 2 6 n6A (fun _ => cellD)) markP4W2_legal markP4W2_period (by norm_num)
    markP4W2_width (by norm_num) hT hTs (by norm_num)
  -- heights of the profile cells
  obtain ⟨vM, hvM⟩ := n6_B_connected.exists_translate_cells
  rw [n6_cellProfile_mate] at hvM
  obtain ⟨vT, hvT⟩ := hTc.exists_translate_cells
  have hcM : span n6Mate.cells = 26 := by rw [Prof.span_cells]; exact n6Mate_span
  have hcT : span (cellProfile n6T).2.cells = 26 := by rw [Prof.span_cells]; exact hspT
  have hHM : ∀ k, k ≤ 26 → heightB n6Mate.cells k = heightB n6B k := by
    intro k hk
    have h1 := heightB_translate n6Mate.isConnectedSkew_cells vM (k := k) (by omega)
    rw [← hvM] at h1
    exact h1.symm
  have hHT : ∀ k, k ≤ 26 → heightB (cellProfile n6T).2.cells k = heightB n6T k := by
    intro k hk
    have h1 := heightB_translate (cellProfile n6T).2.isConnectedSkew_cells vT (k := k) (by omega)
    rw [← hvT] at h1
    exact h1.symm
  have c1 : IsCut (Prof.properPaddedInverse n6Mate) (a * 4) :=
    isCut_properPadded_generic n6Mate (by omega) (by rw [n6Mate_span]; omega)
      (by rw [hHM _ (by omega)]; exact g1)
  have c2 : IsCut (Prof.properPaddedInverse n6Mate) (a * 4 + (6 + 1)) :=
    isCut_properPadded_generic n6Mate (by omega) (by rw [n6Mate_span]; omega)
      (by rw [show a * 4 + (6 + 1) - 1 = a * 4 + 6 by omega, hHM _ (by omega)]; exact g2)
  have d1 : IsCut (Prof.properPaddedInverse (cellProfile n6T).2) (a * 4) :=
    isCut_properPadded_generic (cellProfile n6T).2 (by omega) (by rw [hspT]; omega)
      (by rw [hHT _ (by omega)]; exact g3)
  have d2 : IsCut (Prof.properPaddedInverse (cellProfile n6T).2) (a * 4 + (6 + 1)) :=
    isCut_properPadded_generic (cellProfile n6T).2 (by omega) (by rw [hspT]; omega)
      (by rw [show a * 4 + (6 + 1) - 1 = a * 4 + 6 by omega, hHT _ (by omega)]; exact g4)
  have hw : a * 4 + (6 + 1) ≤ Prof.span n6Mate + 1 := by rw [n6Mate_span]; omega
  have hw' : a * 4 + (6 + 1) ≤ Prof.span (cellProfile n6T).2 + 1 := by rw [hspT]; omega
  have hwm : ∀ k, wordX n6Mate.cells k = wordX n6B k ∧ wordY n6Mate.cells k = wordY n6B k :=
    fun k => words_of_cellProfile n6_B_connected n6_cellProfile_mate k
  have hwt : ∀ k, wordX (cellProfile n6T).2.cells k = wordX n6T k ∧
      wordY (cellProfile n6T).2.cells k = wordY n6T k :=
    fun k => words_of_cellProfile hTc (n := (cellProfile n6T).1) (P := (cellProfile n6T).2) (Sigma.eta (cellProfile n6T)).symm k
  have hL : blk (Prof.properPaddedInverse n6Mate) (a * 4) (a * 4) (6 + 1) =
      blk (Prof.properPaddedInverse (cellProfile n6T).2) (a * 4) (a * 4) (6 + 1) := by
    refine blk_eq_of_winSel_eq_sizes (Prof.isPaddedInverse_properPaddedInverse n6Mate)
      (Prof.isPaddedInverse_properPaddedInverse (cellProfile n6T).2) hw hw' c1 c2 d1 d2 ?_ ?_
    · ext x
      have hx := x.2
      rw [Ribbon.mem_winSel_cols, Ribbon.mem_winSel_cols, (hwm _).2, (hwt _).2,
        (hwd (a * 4 + x) (by omega) (by omega)).2]
    · ext x
      have hx := x.2
      rw [Ribbon.mem_winSel_rows, Ribbon.mem_winSel_rows, (hwm _).1, (hwt _).1,
        (hwd (a * 4 + x) (by omega) (by omega)).1, n6Mate_span, hspT]
  have hUT : constantCoeff (unitU (Prof.span (cellProfile n6T).2)
      (Prof.properPaddedInverse (cellProfile n6T).2) jtSeries) ≠ 0 := by
    have := constantCoeff_diagU n6T
    unfold diagU at this
    rw [this]; exact one_ne_zero
  obtain ⟨-, -, -, -, -, -, -, -, hA, -⟩ := n6_calibration
  have hR : ∀ k < 4, coeff k (unitU (Prof.span n6Mate) (Prof.properPaddedInverse n6Mate) jtSeries *
      (unitU (Prof.span (cellProfile n6T).2) (Prof.properPaddedInverse (cellProfile n6T).2)
        jtSeries)⁻¹) = coeff k (1 : LambdaField⟦X⟧) := hA
  have hSR : StripRows (projOpOf (Prof.properPaddedInverse (cellProfile n6T).2) jtSeries
      (unitU (Prof.span (cellProfile n6T).2) (Prof.properPaddedInverse (cellProfile n6T).2)
        jtSeries)) 4 6 := SFp.rows
  have hst := stp a (by omega)
  unfold projOp at hst
  have key := covered_window_trace_sizes (Prof.properPaddedInverse n6Mate)
    (Prof.properPaddedInverse (cellProfile n6T).2) jtSeries
    (unitU (Prof.span n6Mate) (Prof.properPaddedInverse n6Mate) jtSeries)
    (unitU (Prof.span (cellProfile n6T).2) (Prof.properPaddedInverse (cellProfile n6T).2) jtSeries)
    (a := a) (i := 0) (p := 4) (w := 2) (Wd := 6) (D := 4) (by norm_num) hw hw' c1 c2 d1 d2 hL
    hUT (by norm_num)
    (by rw [hR 0 (by norm_num)]; simp)
    (fun k hk hnd => by
      rw [hR k hk]
      have : k ≠ 0 := fun h0 => hnd (by rw [h0]; exact dvd_zero _)
      simp [coeff_one, this])
    (by norm_num) (by norm_num)
    (hcross_of_stripRows _ (by norm_num) (by norm_num) (by omega) hSR)
    (by simpa using hst) v
  exact key

/-- **The covered window of the component `[4, 10]` of the mate of the `N = 26` pair**: the traces of
the greatest-displacement shifts of the mate's block at the window `3 + 4` equal those of the trial's
block at the window `0`. -/
theorem n6_covered_trace_1 (v : ℕ) :
    Matrix.trace (shiftMat (4 - 2 - 2 + 1) v *
        blk (projOp (Prof.span n6Mate) (Prof.properPaddedInverse n6Mate) jtSeries)
          ((2 + 1) + (1 + 0) * 4) ((2 + 1) + (1 + 0) * 4) (4 - 2 - 2 + 1)) =
      Matrix.trace (shiftMat (4 - 2 - 2 + 1) v *
        blk (projOp (Prof.span (cellProfile n6T).2) (bdL n6T) jtSeries) (2 + 1) (2 + 1)
          (4 - 2 - 2 + 1)) := by
  obtain ⟨⟨g1, g2, g3, g4, hw⟩, -⟩ := n6_cov_data
  exact n6_covered_core 1 (by norm_num) (by norm_num) (by simpa using g1) (by simpa using g2)
    (by simpa using g3) (by simpa using g4) (fun k h1 h2 => hw k (by omega) (by omega)) v

/-- **The covered window of the component `[12, 18]`.** -/
theorem n6_covered_trace_3 (v : ℕ) :
    Matrix.trace (shiftMat (4 - 2 - 2 + 1) v *
        blk (projOp (Prof.span n6Mate) (Prof.properPaddedInverse n6Mate) jtSeries)
          ((2 + 1) + (3 + 0) * 4) ((2 + 1) + (3 + 0) * 4) (4 - 2 - 2 + 1)) =
      Matrix.trace (shiftMat (4 - 2 - 2 + 1) v *
        blk (projOp (Prof.span (cellProfile n6T).2) (bdL n6T) jtSeries) (2 + 1) (2 + 1)
          (4 - 2 - 2 + 1)) := by
  obtain ⟨-, ⟨g1, g2, g3, g4, hw⟩⟩ := n6_cov_data
  exact n6_covered_core 3 (by norm_num) (by norm_num) (by simpa using g1) (by simpa using g2)
    (by simpa using g3) (by simpa using g4) (fun k h1 h2 => hw k (by omega) (by omega)) v

end SkewRestorationClock.Probes
