/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Strip.WordsPrivM6Base
import SkewRestorationClock.Strip.WordsPrivM6Child
import SkewRestorationClock.Strip.WordsPairStripEnds
import SkewRestorationClock.Strip.WordsPairCoframe
import SkewRestorationClock.Probes.Q4Setting
import SkewRestorationClock.Probes.CalibrationRows
import SkewRestorationClock.Probes.Witness5Strips

/-!
# The mate's strip data and the calibration of the trial at the `p = 4`, `w = 1`, `N = 25` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`).

All inputs come from the coframe `p4w1_coframe` at the width-one mark `markP4W1`:
`composite_data_of_coframe` gives the strip hypotheses and the stationarity of the mate's board
(`m6e_stripHyp`, `m6e_stp`, `m6e_stm`, `m6e_hDelta`), `outer_strips_of_coframe` the strip identities
of the trial (`m6e_strips`), `calibration_of_rowStrips` the ratios of the units of the trial and
of the mate (`m6e_ratios`), and `privateWindowWords_compose` the private windows (`m6e_hstart`).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Grid
  SkewRestorationClock.Probes PowerSeries

/-- The strip data of the composite `markP4W1 ∘ m6MateOuter` from the coframe. -/
theorem m6e_data :
    StripHyp (projOp (Prof.span (cellProfile (markP4W1.compose m6MateOuter)).2)
        (bdL (markP4W1.compose m6MateOuter)) jtSeries)
      (compN (bdL (markP4W1.compose m6MateOuter))) 4 1 6 ∧
    StripHyp (projOp (Prof.span (cellProfile (markP4W1.compose m6MateOuter)).2)
        (antiT (bdL (markP4W1.compose m6MateOuter))) jtSeries)
      (compN (antiT (bdL (markP4W1.compose m6MateOuter)))) 4 1 6 ∧
    (∀ i ≤ 6 - 1, blk (projOp (Prof.span (cellProfile (markP4W1.compose m6MateOuter)).2)
        (bdL (markP4W1.compose m6MateOuter)) jtSeries) ((1 + 1) + i * 4) ((1 + 1) + i * 4)
          (4 - 1 - 2 + 1) =
      blk (projOp (Prof.span (cellProfile (markP4W1.compose m6MateOuter)).2)
        (bdL (markP4W1.compose m6MateOuter)) jtSeries) (1 + 1) (1 + 1) (4 - 1 - 2 + 1)) ∧
    (∀ i ≤ 6 - 1, blk (projOp (Prof.span (cellProfile (markP4W1.compose m6MateOuter)).2)
        (antiT (bdL (markP4W1.compose m6MateOuter))) jtSeries) ((1 + 1) + i * 4) ((1 + 1) + i * 4)
          (4 - 1 - 2 + 1) =
      blk (projOp (Prof.span (cellProfile (markP4W1.compose m6MateOuter)).2)
        (antiT (bdL (markP4W1.compose m6MateOuter))) jtSeries) (1 + 1) (1 + 1) (4 - 1 - 2 + 1)) ∧
    ∀ i ≤ 6, SourceCrossZero
      (projOp (Prof.span (cellProfile (markP4W1.compose m6MateOuter)).2)
        (bdL (markP4W1.compose m6MateOuter)) jtSeries)
      (projOp (Prof.span (cellProfile (markP4W1.compose m6MateOuter)).2)
        (antiT (bdL (markP4W1.compose m6MateOuter))) jtSeries) (i * 4) 4 :=
  composite_data_of_coframe (ω := markP4W1) (p := 4) (M := 6) (N := 7) (w := 1)
    (A := m6MateOuter) (Rrow := skewOf [7] []) markP4W1_legal markP4W1_period (by norm_num)
    markP4W1_width (by norm_num) m6_outers.2.1 m6_outers.2.2.2 (by norm_num)
    row7_facts.1 row7_facts.2.1 (by norm_num) row7_facts.2.2
    (p4w1_coframe m6_outers.2.1 (by rw [m6_outers.2.2.2]))

/-- **`StripHyp` of both readings of the mate.** -/
theorem m6e_stripHyp :
    StripHyp (projOp (Prof.span m6Mate) (Prof.properPaddedInverse m6Mate) jtSeries)
      (compN (Prof.properPaddedInverse m6Mate)) 4 1 6 ∧
    StripHyp (projOp (Prof.span m6Mate) (antiT (Prof.properPaddedInverse m6Mate)) jtSeries)
      (compN (antiT (Prof.properPaddedInverse m6Mate))) 4 1 6 :=
  ⟨q_of_cellProfile (fun m (X : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) =>
      StripHyp (projOp m X jtSeries) (compN X) 4 1 6) m6Mate_cellProfile m6e_data.1,
    q_of_cellProfile (fun m (X : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) =>
      StripHyp (projOp m (antiT X) jtSeries) (compN (antiT X)) 4 1 6) m6Mate_cellProfile
      m6e_data.2.1⟩

theorem m6e_stp : ∀ i ≤ 6 - 1, blk (projOp (Prof.span m6Mate) (Prof.properPaddedInverse m6Mate)
      jtSeries) ((1 + 1) + i * 4) ((1 + 1) + i * 4) (4 - 1 - 2 + 1) =
    blk (projOp (Prof.span m6Mate) (Prof.properPaddedInverse m6Mate) jtSeries) (1 + 1) (1 + 1)
      (4 - 1 - 2 + 1) :=
  q_of_cellProfile (fun m (X : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) =>
    ∀ i ≤ 6 - 1, blk (projOp m X jtSeries) ((1 + 1) + i * 4) ((1 + 1) + i * 4) (4 - 1 - 2 + 1) =
      blk (projOp m X jtSeries) (1 + 1) (1 + 1) (4 - 1 - 2 + 1)) m6Mate_cellProfile
    m6e_data.2.2.1

theorem m6e_stm : ∀ i ≤ 6 - 1, blk (projOp (Prof.span m6Mate)
      (antiT (Prof.properPaddedInverse m6Mate)) jtSeries) ((1 + 1) + i * 4) ((1 + 1) + i * 4)
      (4 - 1 - 2 + 1) =
    blk (projOp (Prof.span m6Mate) (antiT (Prof.properPaddedInverse m6Mate)) jtSeries) (1 + 1)
      (1 + 1) (4 - 1 - 2 + 1) :=
  q_of_cellProfile (fun m (X : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) =>
    ∀ i ≤ 6 - 1, blk (projOp m (antiT X) jtSeries) ((1 + 1) + i * 4) ((1 + 1) + i * 4)
        (4 - 1 - 2 + 1) =
      blk (projOp m (antiT X) jtSeries) (1 + 1) (1 + 1) (4 - 1 - 2 + 1)) m6Mate_cellProfile
    m6e_data.2.2.2.1

/-- **`hΔ`**: the first and last principal blocks of the mate agree. -/
theorem m6e_hDelta : ∀ v, v < 4 - 1 - 2 + 1 →
    Matrix.trace (shiftMat (4 - 1 - 2 + 1) v *
        blk (projOp (Prof.span m6Mate) (Prof.properPaddedInverse m6Mate) jtSeries)
          ((1 + 1) + (6 - 1) * 4) ((1 + 1) + (6 - 1) * 4) (4 - 1 - 2 + 1)) =
      Matrix.trace (shiftMat (4 - 1 - 2 + 1) v *
        blk (projOp (Prof.span m6Mate) (Prof.properPaddedInverse m6Mate) jtSeries)
          ((1 + 1) + 0 * 4) ((1 + 1) + 0 * 4) (4 - 1 - 2 + 1)) := by
  intro v _
  have e := m6e_stp (6 - 1) le_rfl
  simp only [zero_mul, add_zero]
  rw [e]

/-- **`hstart`**: every private window of the mate carries the words of the inner. -/
theorem m6e_hstart : ∀ i < 6, ¬ (∃ a' l', trialLarge 2 m6A (fun _ => cellD) a' l' ∧ a' ≤ i ∧
      i < a' + l') →
    (i = 0 ∨ ¬ ¬ (∃ a' l', trialLarge 2 m6A (fun _ => cellD) a' l' ∧ a' ≤ i - 1 ∧
      i - 1 < a' + l')) →
    PrivateWindowWords m6Mate.cells markP4W1.E 4 1 i := by
  intro i hi _ _
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases markP4W1_legal
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts markP4W1_legal hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have key := privateWindowWords_compose markP4W1_legal markP4W1_period (by norm_num) hph
    m6_outers.2.1 (j := i) (by rw [m6_outers.2.2.2]; exact hi)
  rw [markP4W1_width] at key
  intro r hr1 hr2
  obtain ⟨k1, k2⟩ := key r hr1 hr2
  obtain ⟨d1, d2⟩ := words_of_cellProfile (markP4W1_legal.isConnectedSkew_compose
    m6_outers.2.1) m6Mate_cellProfile (i * 4 + r)
  exact ⟨d1.trans k1, d2.trans k2⟩

/-- **The strip identities of the trial** against the row composite. -/
theorem m6e_strips : ∃ l l' : LambdaField⟦X⟧, coeff 0 l = 1 ∧ coeff 0 l' = 1 ∧
    (∀ k, k < 6 * 4 → coeff k (diagU (markP4W1.compose m6TrialOuter)) =
      coeff k (diagU (markP4W1.compose (skewOf [7] [])) * gridExpand 4 l)) ∧
    (∀ k, k < 6 * 4 →
      coeff k (unitU (Prof.span (cellProfile (markP4W1.compose m6TrialOuter)).2)
          (antiT (bdL (markP4W1.compose m6TrialOuter))) jtSeries) =
        coeff k (unitU (Prof.span (cellProfile (markP4W1.compose (skewOf [7] []))).2)
          (antiT (bdL (markP4W1.compose (skewOf [7] [])))) jtSeries * gridExpand 4 l')) :=
  outer_strips_of_coframe (ω := markP4W1) (p := 4) (M := 6) (N := 7) markP4W1_legal
    markP4W1_period (by norm_num) (trialOuter_connected m6Layout) (trialOuter_span m6Layout)
    row7_facts.1 row7_facts.2.1 (by norm_num) row7_facts.2.2
    (p4w1_coframe (trialOuter_connected m6Layout) (by rw [trialOuter_span m6Layout]))

set_option maxHeartbeats 1600000 in
/-- **The ratios of the units of the trial against the mate**: gridded and `1` below `p`. -/
theorem m6e_ratios :
    GriddedBelow 4 (1 * 4) (trialRatio m6Mate (markP4W1.compose m6TrialOuter)) ∧
    GriddedBelow 4 (1 * 4) (trialRatio' m6Mate (markP4W1.compose m6TrialOuter)) ∧
    AgreeBelow 4 (trialRatio m6Mate (markP4W1.compose m6TrialOuter)) 1 ∧
    AgreeBelow 4 (trialRatio' m6Mate (markP4W1.compose m6TrialOuter)) 1 := by
  have hA := m6_outers.2.1
  have hT := trialOuter_connected m6Layout
  have hTs := trialOuter_span m6Layout
  obtain ⟨R, R', hR, hR', -, -, gR, -, gR', -, a1, a1'⟩ :=
    calibration_of_rowStrips (p := 4) (M := 6) (N := 7) (ω := markP4W1) markP4W1_legal
      markP4W1_period (by norm_num) hA hT m6_outers.2.2.2 hTs row7_facts.1
      row7_facts.2.1 (by norm_num) row7_facts.2.2 (by norm_num)
      (p4w1_coframe hA (by rw [m6_outers.2.2.2]))
      (p4w1_coframe hT (by rw [hTs]))
  have hCT := markP4W1_legal.isConnectedSkew_compose hT
  have eF : diagU (markP4W1.compose m6MateOuter) =
      unitU (Prof.span m6Mate) (Prof.properPaddedInverse m6Mate) jtSeries :=
    congrArg (fun c : (Σ n, Profile n) => unitU (Prof.span c.2) (Prof.properPaddedInverse c.2)
      jtSeries) m6Mate_cellProfile
  have eG : unitU (Prof.span (cellProfile (markP4W1.compose m6MateOuter)).2)
      (antiT (bdL (markP4W1.compose m6MateOuter))) jtSeries =
      unitU (Prof.span m6Mate) (antiT (Prof.properPaddedInverse m6Mate)) jtSeries :=
    congrArg (fun c : (Σ n, Profile n) => unitU (Prof.span c.2)
      (antiT (Prof.properPaddedInverse c.2)) jtSeries) m6Mate_cellProfile
  have r1 : trialRatio m6Mate (markP4W1.compose m6TrialOuter) = R := by
    unfold trialRatio
    rw [← eF]
    show diagU (markP4W1.compose m6MateOuter) * (diagU _)⁻¹ = R
    rw [hR, mul_assoc,
      PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_diagU]; exact one_ne_zero), mul_one]
  have r2 : trialRatio' m6Mate (markP4W1.compose m6TrialOuter) = R' := by
    unfold trialRatio'
    rw [← eG]
    show unitU (Prof.span (cellProfile (markP4W1.compose m6MateOuter)).2)
      (antiT (bdL (markP4W1.compose m6MateOuter))) jtSeries *
      (unitU (Prof.span (cellProfile (markP4W1.compose m6TrialOuter)).2)
        (antiT (bdL (markP4W1.compose m6TrialOuter))) jtSeries)⁻¹ = R'
    rw [hR', mul_assoc, PowerSeries.mul_inv_cancel _ (by
      rw [← diagU_rotate hCT, constantCoeff_diagU]; exact one_ne_zero), mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [r1]; exact gR.mono (by norm_num)
  · rw [r2]; exact gR'.mono (by norm_num)
  · rw [r1]; exact a1
  · rw [r2]; exact a1'

end SkewRestorationClock.Strip
