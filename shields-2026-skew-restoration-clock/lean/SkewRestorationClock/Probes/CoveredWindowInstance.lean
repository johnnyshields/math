/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Probes.CoveredCross
import SkewRestorationClock.Probes.CompositeDataChart
import SkewRestorationClock.Strip.WordsPairsNew

/-!
# `covered_window_trace` at the composite `markP4W1 ∘ srcP4`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`).

The composite `B = markP4W1 ∘ srcP4` (`p = 4`, `w = 1`, span `17`) has heights `1` on `[0, 7]`, `2` on
`[8, 12]`, `1` on `[13, 16]`: the large component `[8, 13]` (`a = 2`, `l = 1`).  Its proper padded
inverse has the cuts at `8` and `14`, the private window `[10, 11]` lies inside, the trial is the
board itself (the ratio is `1`), the cross-window zeros of its projection are the row bound of
`composite_data_of_chart` (`hcross_of_stripRows`), and the stationarity `hstp` is its `stp`.  Every
hypothesis of `covered_window_trace` holds there: `p4w1_covered_trace`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Ribbon PowerSeries Matrix

-- kernel evaluation of the heights of the composite of span 17
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem p4w1_src_cuts : heightB (markP4W1.compose srcP4) 7 = 1 ∧
    heightB (markP4W1.compose srcP4) 13 = 1 := by decide +kernel

-- the elaboration unfolds the profile of the board of span 17
set_option maxHeartbeats 1600000 in
/-- The core of the instance for any board `B` of span `17` with the heights `1` at `7` and `13` and
the strip data of `composite_data_of_chart` at `p = 4`, `w = 1`, `M = 4`. -/
theorem covered_trace_core (B : Diagram) (hBc : IsConnectedSkew B) (hspB : span B = 17)
    (g7 : heightB B 7 = 1) (g13 : heightB B 13 = 1)
    (SFp : StripRows (projOp (Prof.span (cellProfile B).2) (bdL B) jtSeries) 4 4)
    (stp : ∀ i ≤ 4 - 1, blk (projOp (Prof.span (cellProfile B).2) (bdL B) jtSeries)
        ((1 + 1) + i * 4) ((1 + 1) + i * 4) (4 - 1 - 2 + 1) =
      blk (projOp (Prof.span (cellProfile B).2) (bdL B) jtSeries) (1 + 1) (1 + 1)
        (4 - 1 - 2 + 1)) (v : ℕ) :
    Matrix.trace (shiftMat (4 - 1 - 2 + 1) v *
        blk (projOp (Prof.span (cellProfile B).2) (bdL B) jtSeries)
          ((1 + 1) + (2 + 0) * 4) ((1 + 1) + (2 + 0) * 4) (4 - 1 - 2 + 1)) =
      Matrix.trace (shiftMat (4 - 1 - 2 + 1) v *
        blk (projOp (Prof.span (cellProfile B).2) (bdL B) jtSeries) (1 + 1) (1 + 1)
          (4 - 1 - 2 + 1)) := by
  have hsp : Prof.span (cellProfile B).2 = 17 := by rw [Domino.span_cellProfile hBc]; exact hspB
  obtain ⟨vt, hvt⟩ := hBc.exists_translate_cells
  have hH : ∀ k, k ≤ 17 → heightB (cellProfile B).2.cells k = heightB B k := by
    intro k hk
    have hc : span (cellProfile B).2.cells = Prof.span (cellProfile B).2 := Prof.span_cells
    have h1 := heightB_translate (cellProfile B).2.isConnectedSkew_cells vt
      (k := k) (by omega)
    rw [← hvt] at h1
    exact h1.symm
  have c8 : IsCut (Prof.properPaddedInverse (cellProfile B).2) 8 :=
    isCut_properPadded_generic (cellProfile B).2 (by omega) (by omega)
      (by rw [show 8 - 1 = 7 by rfl, hH 7 (by omega)]; exact g7)
  have c14 : IsCut (Prof.properPaddedInverse (cellProfile B).2) 14 :=
    isCut_properPadded_generic (cellProfile B).2 (by omega) (by omega)
      (by rw [show 14 - 1 = 13 by rfl, hH 13 (by omega)]; exact g13)
  have hUT : constantCoeff (unitU (Prof.span (cellProfile B).2)
      (Prof.properPaddedInverse (cellProfile B).2) jtSeries) ≠ 0 := by
    have := constantCoeff_diagU B
    unfold diagU at this
    rw [this]; exact one_ne_zero
  have hmul := PowerSeries.mul_inv_cancel _ hUT
  have hst := stp 2 (by norm_num)
  have key := covered_window_trace (Prof.properPaddedInverse (cellProfile B).2)
    (Prof.properPaddedInverse (cellProfile B).2) jtSeries
    (unitU (Prof.span (cellProfile B).2) (Prof.properPaddedInverse (cellProfile B).2) jtSeries)
    (unitU (Prof.span (cellProfile B).2) (Prof.properPaddedInverse (cellProfile B).2) jtSeries)
    (a := 2) (i := 0) (p := 4) (w := 1) (Wd := 5) (D := 4) (by norm_num) (by omega)
    (by simpa using c8) (by simpa using c14) (by simpa using c8) (by simpa using c14) rfl hUT
    (by norm_num) (by rw [hmul]; simp) (by rw [hmul]; simp) (by norm_num) (by norm_num)
    (fun d hd hnd => by
      rw [hmul]
      have : d ≠ 0 := fun h0 => hnd (by rw [h0]; exact dvd_zero _)
      simp [coeff_one, this])
    (fun d hd hnd => by
      rw [hmul]
      have : d ≠ 0 := fun h0 => hnd (by rw [h0]; exact dvd_zero _)
      simp [coeff_one, this])
    (hcross_of_stripRows _ (by norm_num) (by norm_num) (by norm_num) SFp) (by unfold projOp at hst; simpa using hst) v
  exact key

theorem p4w1_covered_trace (v : ℕ) :
    Matrix.trace (shiftMat (4 - 1 - 2 + 1) v *
        blk (projOp (Prof.span (cellProfile (markP4W1.compose srcP4)).2)
          (bdL (markP4W1.compose srcP4)) jtSeries)
          ((1 + 1) + (2 + 0) * 4) ((1 + 1) + (2 + 0) * 4) (4 - 1 - 2 + 1)) =
      Matrix.trace (shiftMat (4 - 1 - 2 + 1) v *
        blk (projOp (Prof.span (cellProfile (markP4W1.compose srcP4)).2)
          (bdL (markP4W1.compose srcP4)) jtSeries) (1 + 1) (1 + 1) (4 - 1 - 2 + 1)) := by
  obtain ⟨SFp, -, stp, -, -⟩ := composite_data_of_chart (p := 4) (M := 4) (w := 1) markP4W1_legal
    markP4W1_period (by norm_num) markP4W1_width (by norm_num) outers_connected.1 outers_span.1
    (by norm_num)
  obtain ⟨g7, g13⟩ := p4w1_src_cuts
  exact covered_trace_core _ (markP4W1_legal.isConnectedSkew_compose outers_connected.1)
    (p4w1_src_words).1 g7 g13 SFp.rows stp v

end SkewRestorationClock.Probes
