/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Probes.CalibrationRows
import SkewRestorationClock.Probes.PackOfTrial

/-!
# A forward reading with ratio different from one

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`),
forward reading, at a mate that differs from its trial.

The mate is `rowInnerFour ∘ Ap5` (`witnessB5`).  Its outer `Ap5` has a neutral `(1,1)` site at the
coarse position `3`, between the two children at the coarse positions `1` and `4`; the trial replaces
that site by the cell `(0,0)`.  Both composites lie over the single-row strip `rowInnerFour ∘ (6)`, so
the coframe input holds for both (`w5_coframe`), the strip identities give the calibration
(`calibration_of_rowStrips`), and the trial board of `trialBoardFull_of_mate` supplies the covered
packs.  `w5_reading` is the `ReadingLayout` of the forward reading of the mate for the two large
intervals of the trial, including the boundary rows `hbdry` of both intervals (`edge_of_packLate`).

This is a consistency test in a setting that is not the paper's: the source is the mate itself and
the trial differs from it, so the ratios of the units of the mate and of the trial are not forced to
be `1`.  The hypotheses of the covered packs are discharged without `lem_calibration_of_charts`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid PowerSeries

theorem w5_trialOuter_connected : IsConnectedSkew w5Outer := trialOuter_connected witnessLayout5

theorem w5_trialOuter_span : span w5Outer = 6 := trialOuter_span witnessLayout5

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The mate is not its trial**: their words differ at the neutral site. -/
theorem w5_mate_ne_trial :
    ∃ k, k < 20 ∧ (wordX witnessB5 k ≠ wordX (rowInnerFour.compose w5Outer) k ∨
      wordY witnessB5 k ≠ wordY (rowInnerFour.compose w5Outer) k) := by
  decide +kernel

/-- **The forward reading of the mate at the two large intervals of the trial.** -/
theorem w5_reading :
    ReadingLayout (projOp (Prof.span (cellProfile witnessB5).2) (bdL witnessB5) jtSeries)
      (compN (bdL witnessB5)) 3 1 6 (trialLarge 2 witnessCoarseA5 (fun _ => cellD)) := by
  have hRr := w5_rowB_words
  have hRconn := hRr.2.2.2.2.1
  have hspR : span (skewOf [6] []) = 6 := hRr.2.2.2.2.2.1
  have hRrow : ∀ i, 1 ≤ i → i ≤ 6 → wordY (skewOf [6] []) i = 0 := hRr.2.2.2.2.2.2
  have hcA := w5_coframe Ap5
  have hcB := w5_coframe w5Outer
  obtain ⟨s0, t0, s1, t1, Hc, Hc', hph, hph', -⟩ := hcA
  obtain ⟨l1, l1', h10, h10', h1, h1'⟩ := outer_strips_of_coframe (p := 3) (M := 6) (N := 6)
    w4_legal w4_period (by norm_num) Ap5_connected Ap5_span hRconn hspR le_rfl hRrow (w5_coframe Ap5)
  obtain ⟨l2, l2', h20, h20', h2, h2'⟩ := outer_strips_of_coframe (p := 3) (M := 6) (N := 6)
    w4_legal w4_period (by norm_num) w5_trialOuter_connected w5_trialOuter_span hRconn hspR le_rfl
    hRrow (w5_coframe w5Outer)
  obtain ⟨R, R', hR, hR', hR0, hR0', gR, gRi, gR', gR'i, -, -⟩ :=
    calibration_of_rowStrips (p := 3) (M := 6) (N := 6) w4_legal w4_period (by norm_num)
      Ap5_connected w5_trialOuter_connected Ap5_span w5_trialOuter_span hRconn hspR le_rfl hRrow
      (by norm_num) (w5_coframe Ap5) (w5_coframe w5Outer)
  -- the mate's own strips
  have h1r : ∀ k, k < 6 * 3 →
      coeff k (diagU (rowInnerFour.rotate.compose (rotate Ap5))) =
        coeff k (diagU (rowInnerFour.rotate.compose (rotate (skewOf [6] []))) * gridExpand 3 l1') := by
    intro k hk
    rw [diagU_rotate_compose_gen w4_legal Ap5_connected, diagU_rotate_compose_gen w4_legal hRconn]
    exact h1' k hk
  have hmateStrip := compositeStrip_full (ω := rowInnerFour) (p := 3) w4_legal w4_period
    (by norm_num) hph hph' Ap5_connected hRconn Ap5_span hspR le_rfl hRrow h10 h10' h1 h1r
  obtain ⟨⟨r1, p1⟩, ⟨r2, p2⟩⟩ := hmateStrip
  have hH := Prof.isPaddedInverse_properPaddedInverse (P := (cellProfile witnessB5).2)
  have h0H := Prof.properPadded_zero_notMem (P := (cellProfile witnessB5).2)
  have hlastH := Prof.properPadded_last_notMem (P := (cellProfile witnessB5).2)
  have SH := (stripHyp_of_mateStrip hH h0H hlastH (p := 3) (w := 1) (M := 6) (by norm_num)
    (by norm_num) (by rw [w5_span]) ⟨r1, r2, p1.mono (by norm_num), p2.mono (by norm_num)⟩).1
  -- the trial's board on the index set of the mate
  obtain ⟨LT, CT, IT, hT, h0T, hlastT, hU, hU', hUe, hUe', hcutT, hselT, hS, hRw, hPer, hKc⟩ :=
    trialBoardFull_of_mate (p := 3) (r := 2) (M := 6) (a := witnessCoarseA5) (D := fun _ => cellD)
      (Rrow := skewOf [6] []) (l := l2) (l' := l2') (hph := hph) (hph' := hph')
      ((cellProfile witnessB5).2) w4_legal w4_period (by norm_num) witnessLayout5
      (by rw [w5_span, w4_width]) w5_hmate hRconn hspR le_rfl hRrow h20 h20' h2 h2'
  have hw1 : rowInnerFour.width = 1 := w4_width
  have hcutH : ∀ i, i < 2 →
      IsCut (bdL witnessB5) (witnessCoarseA5 i * 3) ∧
        IsCut (bdL witnessB5) (witnessCoarseA5 i * 3 + (span cellD * 3 + rowInnerFour.width + 1)) := by
    intro i hi
    rw [cellD_span, hw1]
    interval_cases i
    · exact ⟨w5_isCut 3 (by omega), w5_isCut 8 (by omega)⟩
    · exact ⟨w5_isCut 12 (by omega), w5_isCut 17 (by omega)⟩
  have hpackL : ∀ a' l', trialLarge 2 witnessCoarseA5 (fun _ => cellD) a' l' →
      CoveredPackLate (projOp (Prof.span (cellProfile witnessB5).2) (bdL witnessB5) jtSeries)
        (compN (bdL witnessB5)) 3 a' l' 1 := by
    rintro a' l' ⟨i, hi, rfl, rfl⟩
    have hfin : witnessCoarseA5 i + span cellD + 1 ≤ 6 := by
      rw [cellD_span]; interval_cases i <;> simp [witnessCoarseA5]
    have hmm : Prof.span (cellProfile witnessB5).2 = 6 * 3 + rowInnerFour.width := by
      rw [w5_span, hw1]
    have key := coveredPackLate_of_trial (m := Prof.span (cellProfile witnessB5).2) (p := 3)
      (w := rowInnerFour.width) (Mt := 6) (a := witnessCoarseA5 i) (l := span cellD)
      (LH := bdL witnessB5) (LT := LT) (CH := Finset.univ.image (Prof.properCol (cellProfile witnessB5).2))
      (IH := Finset.univ.image (Prof.properRow (cellProfile witnessB5).2)) (CT := CT) (IT := IT)
      hH hT h0H h0T hlastH hlastT (R := R) (R' := R') (by norm_num) (by rw [hw1]; norm_num) hmm hfin
      (hcutH i hi).1 (hcutH i hi).2 (hcutT i hi).1 (hcutT i hi).2 (hselT i hi)
      (by rw [hUe]; exact hR) (by rw [hUe']; exact hR')
      hR0 hR0'
      (gR.mono (by nlinarith)) (gRi.mono (by rw [cellD_span, hw1]; norm_num))
      (gR'i.mono (by rw [cellD_span, hw1]; norm_num)) hRw hPer hKc
    rw [hw1] at key
    exact key
  have hcut : ∀ j, j + 1 ≤ 6 → (∀ a' l', trialLarge 2 witnessCoarseA5 (fun _ => cellD) a' l' →
      ¬ (a' ≤ j ∧ j < a' + l')) → WinCut (projOp (Prof.span (cellProfile witnessB5).2)
        (bdL witnessB5) jtSeries) 3 1 j := by
    intro j hj hnl
    have hj1 : j ≠ 1 := fun h => hnl _ _ ⟨0, by norm_num, rfl, rfl⟩
      (by subst h; simp [witnessCoarseA5, cellD_span])
    have hj4 : j ≠ 4 := fun h => hnl _ _ ⟨1, by norm_num, rfl, rfl⟩
      (by subst h; simp [witnessCoarseA5, cellD_span])
    have key : ∀ d, (d = 2 ∨ d = 3 ∨ d = 8 ∨ d = 11 ∨ d = 12 ∨ d = 17 ∨ d = 18) →
        ∀ k l, k < d → d ≤ l →
          Operators.ext (projOp (Prof.span (cellProfile witnessB5).2) (bdL witnessB5) jtSeries) k l = 0 :=
      fun d hd k l hk hl => ext_cut_proj _ jtSeries (w5_isCut d hd) k l hk hl
    intro k l hk hl
    have : j = 0 ∨ j = 2 ∨ j = 3 ∨ j = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact key 2 (by omega) k l (by omega) (by omega)
    · exact key 8 (by omega) k l (by omega) (by omega)
    · exact key 11 (by omega) k l (by omega) (by omega)
    · exact key 17 (by omega) k l (by omega) (by omega)
  exact readingLayout_of_packLate _ (by norm_num) (by norm_num) (by norm_num) (by rw [w5_span]) SH hcut hpackL

end SkewRestorationClock.Probes
