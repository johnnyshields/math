/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.N20Instance
import SkewRestorationClock.Probes.TrialBoardFull

/-!
# The `N = 20` pair with both ratios different from `1`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`) at the pair `pairSrc`, `pairMate`: the mate outer has the neutral bits `(1, 1)` at the
free coarse site `1`, the trial has `(0, 0)` there.  `n20_ratioP_ne_one` shows the forward ratio differs
from `1`; `n20_ratioM_ne_one` shows the turned ratio differs from `1` as well: the turned units are the
units of the half-turned composites (`diagU_rotate_compose_gen`), and the support of the signal of the
half-turned mark at the position `5 p + 2 = 17` is the bit `1 - X_5` of the half-turned outer, `0` for
the mate and `1` for the trial.  `n20_calibration_trial_both` is `n20_calibration_trial` with both
ratios different from `1`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Cell PowerSeries

theorem n20_ratioM_ne_one : ratioM pairMate prT ≠ 1 := by
  intro h
  have hcp := pr_cellProfile_mate
  have hA : IsConnectedSkew matOuter := pr_facts.1
  have hTc := trialOuter_connected pr_layout
  have hωr : pairMark'.rotate.IsLegal := MarkedInner.isLegal_rotate pairMark'_legal
  have hpr : pairMark'.rotate.period = ((3 : ℕ) : ℤ) := by
    rw [MarkedInner.period_rotate]; exact pairMark'_period
  have hrotA : IsConnectedSkew (rotate matOuter) := isConnectedSkew_rotate hA
  have hrotT : IsConnectedSkew (rotate (trialOuter 2 6 prA (fun _ => cellD))) :=
    isConnectedSkew_rotate hTc
  have eM : unitU (Prof.span pairMate) (antiT (Prof.properPaddedInverse pairMate)) jtSeries =
      diagU (pairMark'.rotate.compose (rotate matOuter)) := by
    rw [Strip.diagU_rotate_compose_gen pairMark'_legal hA]
    exact (congrArg (fun c : (Σ n, Profile n) => unitU (Prof.span c.2)
      (antiT (Prof.properPaddedInverse c.2)) jtSeries) hcp).symm
  have eT : unitU (Prof.span (cellProfile prT).2) (antiT (bdL prT)) jtSeries =
      diagU (pairMark'.rotate.compose (rotate (trialOuter 2 6 prA (fun _ => cellD)))) :=
    (Strip.diagU_rotate_compose_gen pairMark'_legal hTc).symm
  have hD : constantCoeff (diagU (pairMark'.rotate.compose
      (rotate (trialOuter 2 6 prA (fun _ => cellD))))) ≠ 0 := by
    rw [constantCoeff_diagU]; exact one_ne_zero
  have hU : diagU (pairMark'.rotate.compose (rotate matOuter)) =
      diagU (pairMark'.rotate.compose (rotate (trialOuter 2 6 prA (fun _ => cellD)))) := by
    unfold ratioM at h
    rw [eM, eT] at h
    calc _ = (diagU (pairMark'.rotate.compose (rotate matOuter)) *
          (diagU (pairMark'.rotate.compose (rotate (trialOuter 2 6 prA (fun _ => cellD)))))⁻¹) *
          diagU (pairMark'.rotate.compose (rotate (trialOuter 2 6 prA (fun _ => cellD)))) := by
            rw [mul_assoc, PowerSeries.inv_mul_cancel _ hD, mul_one]
      _ = _ := by rw [h, one_mul]
  have hCB := hωr.isConnectedSkew_compose hrotA
  have hCT := hωr.isConnectedSkew_compose hrotT
  have hspB : span (pairMark'.rotate.compose (rotate matOuter)) = 20 := by
    rw [span_compose_nat hωr hpr hrotA, span_rotate, pr_facts.2.1, MarkedInner.width_rotate,
      pairMark'_width]
  have hspT : span (pairMark'.rotate.compose (rotate (trialOuter 2 6 prA (fun _ => cellD)))) = 20 := by
    rw [span_compose_nat hωr hpr hrotT, span_rotate, trialOuter_span pr_layout,
      MarkedInner.width_rotate, pairMark'_width]
  have hcase : xPortLabel pairMark'.rotate.case = Label.Y := by decide +kernel
  have hz : coeff 17 (diagU (pairMark'.rotate.compose (rotate matOuter))) = 0 := by
    have := diagSignal_eq_zero hCB Label.Y (k := 17) (by norm_num) (by omega) (by
      simp only [support]; decide +kernel)
    simpa [diagSignal] using this
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hωr
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hωr hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hs2 : s' = 2 := pair_phase' s' t' hph
  subst hs2
  have hsig := (compose_signals hωr hpr hph hrotT (j := 5)
    (by rw [span_rotate, trialOuter_span pr_layout]; norm_num)).2
  rw [hcase] at hsig
  have hx : wordX (rotate (trialOuter 2 6 prA (fun _ => cellD))) 5 = 0 := by
    rw [wordX_rotate hTc (by rw [trialOuter_span pr_layout]; norm_num), trialOuter_span pr_layout,
      (trialOuter_words pr_layout (by norm_num)).2]
    simp [trialY, prA, cellD_span, Finset.sum_range_succ]
  have hsig' : wordY (pairMark'.rotate.compose (rotate (trialOuter 2 6 prA (fun _ => cellD)))) 17 =
      1 - wordX (rotate (trialOuter 2 6 prA (fun _ => cellD))) 5 := by
    simpa [support] using hsig
  have hnz := diagSignal_ne_zero hCT Label.Y (k := 17) (by norm_num) (by omega) (by
    simp only [support]; rw [hsig', hx]; norm_num)
  simp only [diagSignal] at hnz
  rw [← hU] at hnz
  exact hnz hz

theorem n20_calibration_trial_both :
    ∃ S : Windows.Setting 3 2 (11 - 6) (compProfile pairMate_comp1).schur pairSrc pairMate,
      ratioP pairMate prT ≠ 1 ∧ ratioM pairMate prT ≠ 1 ∧
        GriddedBelow 3 (1 * 3 + 1) (ratioP pairMate prT) ∧
        GriddedBelow 3 (1 * 3 + 1) (ratioM pairMate prT) := by
  obtain ⟨S, hP, hg1, hg2⟩ := n20_calibration_trial
  exact ⟨S, hP, n20_ratioM_ne_one, hg1, hg2⟩

end SkewRestorationClock.Grid
