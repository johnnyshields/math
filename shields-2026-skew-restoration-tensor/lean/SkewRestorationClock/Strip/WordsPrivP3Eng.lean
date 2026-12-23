/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsPrivP3Eng.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Strip.WordsPrivP3Base
import SkewRestorationClock.Strip.WordsPrivP3Child
import SkewRestorationClock.Strip.WordsPairP3StripEnds
import SkewRestorationClock.Probes.Q4Setting
import SkewRestorationClock.Probes.CalibrationRows
import SkewRestorationClock.Probes.Witness5Strips

/-!
# The mate's strip data and the calibration of the trial at the `p = 3`, `w = 1`, `N = 22` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`).

All inputs come from the coframe `p3w1_coframe` at the width-one mark `markP3W1`:
`composite_data_of_coframe` gives the strip hypotheses and the stationarity of the mate's board
(`p3e_stripHyp`, `p3e_stp`, `p3e_stm`, `p3e_hDelta`), `outer_strips_of_coframe` the strip identities
of the trial (`p3e_strips`), `calibration_of_rowStrips` the ratios of the units of the trial and
of the mate (`p3e_ratios`), and `privateWindowWords_compose` the private windows (`p3e_hstart`).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Grid
  SkewRestorationClock.Probes PowerSeries

theorem p3_row_facts : IsConnectedSkew (skewOf [8] []) ∧ span (skewOf [8] []) = 8 ∧
    ∀ i, 1 ≤ i → i ≤ 8 → wordY (skewOf [8] []) i = 0 :=
  ⟨p3w1_row_words.1, by decide +kernel, by decide +kernel⟩

/-- The strip data of the composite `markP3W1 ∘ matP3A` from the coframe. -/
theorem p3e_data :
    StripHyp (projOp (Prof.span (cellProfile (markP3W1.compose matP3A)).2)
        (bdL (markP3W1.compose matP3A)) jtSeries) (compN (bdL (markP3W1.compose matP3A))) 3 1 7 ∧
    StripHyp (projOp (Prof.span (cellProfile (markP3W1.compose matP3A)).2)
        (antiT (bdL (markP3W1.compose matP3A))) jtSeries)
      (compN (antiT (bdL (markP3W1.compose matP3A)))) 3 1 7 ∧
    (∀ i ≤ 7 - 1, blk (projOp (Prof.span (cellProfile (markP3W1.compose matP3A)).2)
        (bdL (markP3W1.compose matP3A)) jtSeries) ((1 + 1) + i * 3) ((1 + 1) + i * 3)
          (3 - 1 - 2 + 1) =
      blk (projOp (Prof.span (cellProfile (markP3W1.compose matP3A)).2)
        (bdL (markP3W1.compose matP3A)) jtSeries) (1 + 1) (1 + 1) (3 - 1 - 2 + 1)) ∧
    (∀ i ≤ 7 - 1, blk (projOp (Prof.span (cellProfile (markP3W1.compose matP3A)).2)
        (antiT (bdL (markP3W1.compose matP3A))) jtSeries) ((1 + 1) + i * 3) ((1 + 1) + i * 3)
          (3 - 1 - 2 + 1) =
      blk (projOp (Prof.span (cellProfile (markP3W1.compose matP3A)).2)
        (antiT (bdL (markP3W1.compose matP3A))) jtSeries) (1 + 1) (1 + 1) (3 - 1 - 2 + 1)) ∧
    ∀ i ≤ 7, SourceCrossZero
      (projOp (Prof.span (cellProfile (markP3W1.compose matP3A)).2)
        (bdL (markP3W1.compose matP3A)) jtSeries)
      (projOp (Prof.span (cellProfile (markP3W1.compose matP3A)).2)
        (antiT (bdL (markP3W1.compose matP3A))) jtSeries) (i * 3) 3 :=
  composite_data_of_coframe (ω := markP3W1) (p := 3) (M := 7) (N := 8) (w := 1)
    (A := matP3A) (Rrow := skewOf [8] []) markP3W1_legal markP3W1_period (by norm_num)
    markP3W1_width (by norm_num) outers_connected.2.2.2.1 outers_span.2.2.2.1 (by norm_num)
    p3_row_facts.1 p3_row_facts.2.1 (by norm_num) p3_row_facts.2.2
    (p3w1_coframe outers_connected.2.2.2.1 (by rw [outers_span.2.2.2.1]))

/-- **`StripHyp` of both readings of the mate.** -/
theorem p3e_stripHyp :
    StripHyp (projOp (Prof.span p3Mate) (Prof.properPaddedInverse p3Mate) jtSeries)
      (compN (Prof.properPaddedInverse p3Mate)) 3 1 7 ∧
    StripHyp (projOp (Prof.span p3Mate) (antiT (Prof.properPaddedInverse p3Mate)) jtSeries)
      (compN (antiT (Prof.properPaddedInverse p3Mate))) 3 1 7 :=
  ⟨q_of_cellProfile (fun m (X : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) =>
      StripHyp (projOp m X jtSeries) (compN X) 3 1 7) p3Mate_cellProfile p3e_data.1,
    q_of_cellProfile (fun m (X : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) =>
      StripHyp (projOp m (antiT X) jtSeries) (compN (antiT X)) 3 1 7) p3Mate_cellProfile
      p3e_data.2.1⟩

theorem p3e_stp : ∀ i ≤ 7 - 1, blk (projOp (Prof.span p3Mate) (Prof.properPaddedInverse p3Mate)
      jtSeries) ((1 + 1) + i * 3) ((1 + 1) + i * 3) (3 - 1 - 2 + 1) =
    blk (projOp (Prof.span p3Mate) (Prof.properPaddedInverse p3Mate) jtSeries) (1 + 1) (1 + 1)
      (3 - 1 - 2 + 1) :=
  q_of_cellProfile (fun m (X : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) =>
    ∀ i ≤ 7 - 1, blk (projOp m X jtSeries) ((1 + 1) + i * 3) ((1 + 1) + i * 3) (3 - 1 - 2 + 1) =
      blk (projOp m X jtSeries) (1 + 1) (1 + 1) (3 - 1 - 2 + 1)) p3Mate_cellProfile
    p3e_data.2.2.1

theorem p3e_stm : ∀ i ≤ 7 - 1, blk (projOp (Prof.span p3Mate)
      (antiT (Prof.properPaddedInverse p3Mate)) jtSeries) ((1 + 1) + i * 3) ((1 + 1) + i * 3)
      (3 - 1 - 2 + 1) =
    blk (projOp (Prof.span p3Mate) (antiT (Prof.properPaddedInverse p3Mate)) jtSeries) (1 + 1)
      (1 + 1) (3 - 1 - 2 + 1) :=
  q_of_cellProfile (fun m (X : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) =>
    ∀ i ≤ 7 - 1, blk (projOp m (antiT X) jtSeries) ((1 + 1) + i * 3) ((1 + 1) + i * 3)
        (3 - 1 - 2 + 1) =
      blk (projOp m (antiT X) jtSeries) (1 + 1) (1 + 1) (3 - 1 - 2 + 1)) p3Mate_cellProfile
    p3e_data.2.2.2.1

/-- **`hΔ`**: the first and last principal blocks of the mate agree. -/
theorem p3e_hDelta : ∀ v, v < 3 - 1 - 2 + 1 →
    Matrix.trace (shiftMat (3 - 1 - 2 + 1) v *
        blk (projOp (Prof.span p3Mate) (Prof.properPaddedInverse p3Mate) jtSeries)
          ((1 + 1) + (7 - 1) * 3) ((1 + 1) + (7 - 1) * 3) (3 - 1 - 2 + 1)) =
      Matrix.trace (shiftMat (3 - 1 - 2 + 1) v *
        blk (projOp (Prof.span p3Mate) (Prof.properPaddedInverse p3Mate) jtSeries)
          ((1 + 1) + 0 * 3) ((1 + 1) + 0 * 3) (3 - 1 - 2 + 1)) := by
  intro v _
  have e := p3e_stp (7 - 1) le_rfl
  simp only [zero_mul, add_zero]
  rw [e]

/-- **`hstart`**: every private window of the mate carries the words of the inner. -/
theorem p3e_hstart : ∀ i < 7, ¬ (∃ a' l', trialLarge 1 p3A (fun _ => cellD) a' l' ∧ a' ≤ i ∧
      i < a' + l') →
    (i = 0 ∨ ¬ ¬ (∃ a' l', trialLarge 1 p3A (fun _ => cellD) a' l' ∧ a' ≤ i - 1 ∧
      i - 1 < a' + l')) →
    PrivateWindowWords p3Mate.cells markP3W1.E 3 1 i := by
  intro i hi _ _
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases markP3W1_legal
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts markP3W1_legal hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have key := privateWindowWords_compose markP3W1_legal markP3W1_period (by norm_num) hph
    outers_connected.2.2.2.1 (j := i) (by rw [outers_span.2.2.2.1]; exact hi)
  rw [markP3W1_width] at key
  intro r hr1 hr2
  obtain ⟨k1, k2⟩ := key r hr1 hr2
  obtain ⟨d1, d2⟩ := words_of_cellProfile (markP3W1_legal.isConnectedSkew_compose
    outers_connected.2.2.2.1) p3Mate_cellProfile (i * 3 + r)
  exact ⟨d1.trans k1, d2.trans k2⟩

/-- **The strip identities of the trial** against the row composite. -/
theorem p3e_strips : ∃ l l' : LambdaField⟦X⟧, coeff 0 l = 1 ∧ coeff 0 l' = 1 ∧
    (∀ k, k < 7 * 3 → coeff k (diagU (markP3W1.compose p3TrialOuter)) =
      coeff k (diagU (markP3W1.compose (skewOf [8] [])) * gridExpand 3 l)) ∧
    (∀ k, k < 7 * 3 →
      coeff k (unitU (Prof.span (cellProfile (markP3W1.compose p3TrialOuter)).2)
          (antiT (bdL (markP3W1.compose p3TrialOuter))) jtSeries) =
        coeff k (unitU (Prof.span (cellProfile (markP3W1.compose (skewOf [8] []))).2)
          (antiT (bdL (markP3W1.compose (skewOf [8] [])))) jtSeries * gridExpand 3 l')) :=
  outer_strips_of_coframe (ω := markP3W1) (p := 3) (M := 7) (N := 8) markP3W1_legal
    markP3W1_period (by norm_num) (trialOuter_connected p3Layout) (trialOuter_span p3Layout)
    p3_row_facts.1 p3_row_facts.2.1 (by norm_num) p3_row_facts.2.2
    (p3w1_coframe (trialOuter_connected p3Layout) (by rw [trialOuter_span p3Layout]))

set_option maxHeartbeats 1600000 in
/-- **The ratios of the units of the trial against the mate**: gridded and `1` below `p`. -/
theorem p3e_ratios :
    GriddedBelow 3 (1 * 3) (trialRatio p3Mate (markP3W1.compose p3TrialOuter)) ∧
    GriddedBelow 3 (1 * 3) (trialRatio' p3Mate (markP3W1.compose p3TrialOuter)) ∧
    AgreeBelow 3 (trialRatio p3Mate (markP3W1.compose p3TrialOuter)) 1 ∧
    AgreeBelow 3 (trialRatio' p3Mate (markP3W1.compose p3TrialOuter)) 1 := by
  have hA := outers_connected.2.2.2.1
  have hT := trialOuter_connected p3Layout
  have hTs := trialOuter_span p3Layout
  obtain ⟨R, R', hR, hR', -, -, gR, -, gR', -, a1, a1'⟩ :=
    calibration_of_rowStrips (p := 3) (M := 7) (N := 8) (ω := markP3W1) markP3W1_legal
      markP3W1_period (by norm_num) hA hT outers_span.2.2.2.1 hTs p3_row_facts.1
      p3_row_facts.2.1 (by norm_num) p3_row_facts.2.2 (by norm_num)
      (p3w1_coframe hA (by rw [outers_span.2.2.2.1]))
      (p3w1_coframe hT (by rw [hTs]))
  have hCT := markP3W1_legal.isConnectedSkew_compose hT
  have eF : diagU (markP3W1.compose matP3A) =
      unitU (Prof.span p3Mate) (Prof.properPaddedInverse p3Mate) jtSeries :=
    congrArg (fun c : (Σ n, Profile n) => unitU (Prof.span c.2) (Prof.properPaddedInverse c.2)
      jtSeries) p3Mate_cellProfile
  have eG : unitU (Prof.span (cellProfile (markP3W1.compose matP3A)).2)
      (antiT (bdL (markP3W1.compose matP3A))) jtSeries =
      unitU (Prof.span p3Mate) (antiT (Prof.properPaddedInverse p3Mate)) jtSeries :=
    congrArg (fun c : (Σ n, Profile n) => unitU (Prof.span c.2)
      (antiT (Prof.properPaddedInverse c.2)) jtSeries) p3Mate_cellProfile
  have r1 : trialRatio p3Mate (markP3W1.compose p3TrialOuter) = R := by
    unfold trialRatio
    rw [← eF]
    show diagU (markP3W1.compose matP3A) * (diagU _)⁻¹ = R
    rw [hR, mul_assoc,
      PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_diagU]; exact one_ne_zero), mul_one]
  have r2 : trialRatio' p3Mate (markP3W1.compose p3TrialOuter) = R' := by
    unfold trialRatio'
    rw [← eG]
    show unitU (Prof.span (cellProfile (markP3W1.compose matP3A)).2)
      (antiT (bdL (markP3W1.compose matP3A))) jtSeries *
      (unitU (Prof.span (cellProfile (markP3W1.compose p3TrialOuter)).2)
        (antiT (bdL (markP3W1.compose p3TrialOuter))) jtSeries)⁻¹ = R'
    rw [hR', mul_assoc, PowerSeries.mul_inv_cancel _ (by
      rw [← diagU_rotate hCT, constantCoeff_diagU]; exact one_ne_zero), mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [r1]; exact gR.mono (by norm_num)
  · rw [r2]; exact gR'.mono (by norm_num)
  · rw [r1]; exact a1
  · rw [r2]; exact a1'

end SkewRestorationClock.Strip
