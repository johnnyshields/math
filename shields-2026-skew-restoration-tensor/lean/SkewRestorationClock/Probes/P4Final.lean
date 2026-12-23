/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/P4Final.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Probes.P4Setting
import SkewRestorationClock.Probes.TrialRefl

/-!
# `lem:private-return` at the `p = 4`, `w = 1` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`).

The source `p4Src = p4Mark' ∘ p4OuterS` and the mate `p4Mate = p4Mark' ∘ p4OuterM` have the same Schur function
and the half-turn outers `p4OuterS`, `p4OuterM`.  The trial is `p4Mark' ∘ trialOuter 1 4 (1) (cell)`, with the one
child of the large interval `[4, 9]` of the mate.  `p4_final` is the conclusion of
`lemPrivateReturn_final_of_trial_refl` at this pair; the `Setting` is `p4_setting` and every other hypothesis is
produced in `Probes/` from the coframe input at `p4Mark'` (`p4'_coframe`).

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid SkewRestorationClock.Cell PowerSeries

theorem p4_large_refl :
    trialLargeRefl 1 4 (fun _ => 1) (fun _ => cellD) =
      trialLarge 1 (fun _ => 2) (fun _ => cellD) := by
  funext a l
  apply propext
  unfold trialLargeRefl trialLarge
  have hc : span cellD = 1 := cellD_span
  constructor
  · rintro ⟨h, i, hi, h1, h2⟩
    simp only [hc] at h1 h2 ⊢
    exact ⟨0, by omega, by omega, h2⟩
  · rintro ⟨i, hi, h1, h2⟩
    simp only [hc] at h1 h2 ⊢
    exact ⟨by omega, 0, by omega, by omega, h2⟩

/-- **The mate's forward reading** at the profile `p4Mate`. -/
theorem p4_Lp_mate :
    ReadingLayout (projOp (Prof.span p4Mate) (Prof.properPaddedInverse p4Mate) jtSeries)
      (compN (Prof.properPaddedInverse p4Mate)) 4 1 4 (trialLarge 1 (fun _ => 1) (fun _ => cellD)) :=
  q_of_cellProfile (fun m X => ReadingLayout (projOp m X jtSeries) (compN X) 4 1 4
    (trialLarge 1 (fun _ => 1) (fun _ => cellD))) p4_cellProfile_mate p4_Lp

/-- **The mate's turned reading** at the profile `p4Mate`, for the reflected layout. -/
theorem p4_Lm_mate :
    ReadingLayout (projOp (Prof.span p4Mate) (antiT (Prof.properPaddedInverse p4Mate)) jtSeries)
      (compN (antiT (Prof.properPaddedInverse p4Mate))) 4 1 4
      (trialLargeRefl 1 4 (fun _ => 1) (fun _ => cellD)) := by
  rw [p4_large_refl]
  exact q_of_cellProfile (fun m X => ReadingLayout (projOp m (antiT X) jtSeries)
    (compN (antiT X)) 4 1 4 (trialLarge 1 (fun _ => 2) (fun _ => cellD)))
    p4_cellProfile_mate p4_Lm

/-- **`hΔ`**: the first and last principal blocks of the mate agree (stationarity of the mate). -/
theorem p4_hDelta : ∀ v, v < 4 - 1 - 2 + 1 →
    Matrix.trace (shiftMat (4 - 1 - 2 + 1) v *
        blk (projOp (Prof.span p4Mate) (Prof.properPaddedInverse p4Mate) jtSeries)
          ((1 + 1) + (4 - 1) * 4) ((1 + 1) + (4 - 1) * 4) (4 - 1 - 2 + 1)) =
      Matrix.trace (shiftMat (4 - 1 - 2 + 1) v *
        blk (projOp (Prof.span p4Mate) (Prof.properPaddedInverse p4Mate) jtSeries)
          ((1 + 1) + 0 * 4) ((1 + 1) + 0 * 4) (4 - 1 - 2 + 1)) := by
  obtain ⟨hA, hsA, -⟩ := p4_facts
  have hcR : IsConnectedSkew (skewOf [5] []) := p4'_row_words.1
  have base : (fun m (X : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) =>
      ∀ i ≤ 4 - 1, blk (projOp m X jtSeries) ((1 + 1) + i * 4) ((1 + 1) + i * 4) (4 - 1 - 2 + 1) =
        blk (projOp m X jtSeries) (1 + 1) (1 + 1) (4 - 1 - 2 + 1))
      (Prof.span (cellProfile p4B).2) (bdL p4B) :=
    (composite_data_of_coframe (ω := p4Mark') (p := 4) (M := 4) (N := 5) (A := p4OuterM)
      (Rrow := skewOf [5] []) (w := 1) p4Mark'_legal p4Mark'_period (by norm_num) p4Mark'_width
      (by norm_num) hA hsA (by omega) hcR (by decide) (by omega) (by decide)
      (p4'_coframe hA (by omega))).2.2.1
  have e := q_of_cellProfile (fun m (X : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) =>
      ∀ i ≤ 4 - 1, blk (projOp m X jtSeries) ((1 + 1) + i * 4) ((1 + 1) + i * 4) (4 - 1 - 2 + 1) =
        blk (projOp m X jtSeries) (1 + 1) (1 + 1) (4 - 1 - 2 + 1)) p4_cellProfile_mate base
    (4 - 1) le_rfl
  intro v _
  simp only [zero_mul, add_zero]
  rw [e]

/-- The trial of the pair. -/
noncomputable abbrev p4T : Diagram :=
  p4Mark'.compose (trialOuter 1 4 (fun _ => 1) (fun _ => cellD))

/-- **`hstart`**: every private window of the mate carries the words of the inner. -/
theorem p4_hstart : ∀ i < 4, ¬ (∃ a' l', trialLarge 1 (fun _ => 1) (fun _ => cellD) a' l' ∧
        a' ≤ i ∧ i < a' + l') →
      (i = 0 ∨ ¬ ¬ (∃ a' l', trialLarge 1 (fun _ => 1) (fun _ => cellD) a' l' ∧ a' ≤ i - 1 ∧
        i - 1 < a' + l')) →
        PrivateWindowWords p4Mate.cells p4Mark'.E 4 1 i := by
  intro i hi _ _
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases p4Mark'_legal
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts p4Mark'_legal hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hsA := p4_facts.2.1
  have key := privateWindowWords_compose p4Mark'_legal p4Mark'_period (by norm_num) hph
    p4OuterM_connected (j := i) (by omega)
  rw [p4Mark'_width] at key
  rw [p4Mate_cells]
  exact key

/-- **`hsrcE`**: the source crossing entries at the ends of the free heads. -/
theorem p4_hsrcE : ∀ i ≤ 4, ¬ ((∃ a' l', trialLarge 1 (fun _ => 1) (fun _ => cellD) a' l' ∧
        a' ≤ i ∧ i ≤ a' + l') ∨
      (∃ a' l', trialLargeRefl 1 4 (fun _ => 1) (fun _ => cellD) a' l' ∧ a' ≤ i ∧ i ≤ a' + l')) →
    SourceCrossZero (projOp (Prof.span p4Mate) p4LF jtSeries)
      (projOp (Prof.span p4Mate) (antiT p4LF) jtSeries) (i * 4 + (1 + 1)) 4 := by
  intro i hi hnc
  have hc : span cellD = 1 := cellD_span
  interval_cases i
  · obtain ⟨hS, hs, h0, h3⟩ := p4_outer_facts
    have base := sourceCrossZero_headEnd_of_heights (ω := p4Mark') (p := 4) p4Mark'_legal
      p4Mark'_period (by norm_num) hS (M := 4) (i := 0) hs (by omega) h0 (by simpa using h3)
    rw [p4Mark'_width] at base
    have e := q_of_cellProfile (fun m (X : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) =>
        SourceCrossZero (projOp m X jtSeries) (projOp m (antiT X) jtSeries) (0 * 4 + 1 + 1) 4)
      p4_cellProfile_src base
    exact cast_family p4_hm (Prof.properPaddedInverse p4Src) (fun m (X : Matrix (Fin (m + 1))
      (Fin (m + 1)) LambdaField) => SourceCrossZero (projOp m X jtSeries)
        (projOp m (antiT X) jtSeries) (0 * 4 + (1 + 1)) 4) e
  · exact absurd (Or.inl ⟨1, 1, ⟨0, by omega, rfl, by rw [hc]⟩, by omega, by omega⟩) hnc
  · exact absurd (Or.inl ⟨1, 1, ⟨0, by omega, rfl, by rw [hc]⟩, by omega, by omega⟩) hnc
  · exact absurd (Or.inr ⟨2, 1, ⟨by omega, 0, by omega, by simp, by rw [hc]⟩, by omega, by omega⟩) hnc
  · intro a b ha hb hd
    have hbm := b.2
    have hs := p4Mate_span
    omega

set_option maxHeartbeats 1600000 in
/-- **The strip identities of the trial and the calibration against the mate.** -/
theorem p4_calibration : ∃ l l' : LambdaField⟦X⟧, coeff 0 l = 1 ∧ coeff 0 l' = 1 ∧
    (∀ k, k < 4 * 4 → coeff k (diagU p4T) =
      coeff k (diagU (p4Mark'.compose (skewOf [5] [])) * gridExpand 4 l)) ∧
    (∀ k, k < 4 * 4 → coeff k (unitU (Prof.span (cellProfile p4T).2) (antiT (bdL p4T)) jtSeries) =
      coeff k (unitU (Prof.span (cellProfile (p4Mark'.compose (skewOf [5] []))).2)
        (antiT (bdL (p4Mark'.compose (skewOf [5] [])))) jtSeries * gridExpand 4 l')) ∧
    GriddedBelow 4 (1 * 4) (trialRatio p4Mate p4T) ∧
    GriddedBelow 4 (1 * 4) (trialRatio' p4Mate p4T) ∧
    AgreeBelow 4 (trialRatio p4Mate p4T) 1 ∧ AgreeBelow 4 (trialRatio' p4Mate p4T) 1 := by
  obtain ⟨hA, hsA, -⟩ := p4_facts
  have hT := trialOuter_connected p4_layout
  have hTs := trialOuter_span p4_layout
  have hcR : IsConnectedSkew (skewOf [5] []) := p4'_row_words.1
  have hrow : ∀ i, 1 ≤ i → i ≤ 5 → wordY (skewOf [5] []) i = 0 := by decide +kernel
  have hspR : span (skewOf [5] []) = 5 := by decide +kernel
  obtain ⟨l2, l2', h20, h20', h2, h2'⟩ := outer_strips_of_coframe (p := 4) (M := 4) (N := 5)
    (ω := p4Mark') p4Mark'_legal p4Mark'_period (by norm_num) hT hTs hcR hspR (by omega) hrow
    (p4'_coframe hT (by omega))
  obtain ⟨R, R', hR, hR', hR0, hR0', gR, gRi, gR', gR'i, a1, a1'⟩ :=
    calibration_of_rowStrips (p := 4) (M := 4) (N := 5) (ω := p4Mark') p4Mark'_legal
      p4Mark'_period (by norm_num) hA hT hsA hTs hcR hspR (by omega) hrow (by omega)
      (p4'_coframe hA (by omega)) (p4'_coframe hT (by omega))
  have hCT := p4Mark'_legal.isConnectedSkew_compose hT
  have eF : diagU p4B = unitU (Prof.span p4Mate) (Prof.properPaddedInverse p4Mate) jtSeries :=
    congrArg (fun c : (Σ n, Profile n) => unitU (Prof.span c.2) (Prof.properPaddedInverse c.2)
      jtSeries) p4_cellProfile_mate
  have eG : unitU (Prof.span (cellProfile p4B).2) (antiT (bdL p4B)) jtSeries =
      unitU (Prof.span p4Mate) (antiT (Prof.properPaddedInverse p4Mate)) jtSeries :=
    congrArg (fun c : (Σ n, Profile n) => unitU (Prof.span c.2)
      (antiT (Prof.properPaddedInverse c.2)) jtSeries) p4_cellProfile_mate
  have r1 : trialRatio p4Mate p4T = R := by
    unfold trialRatio
    rw [← eF]
    show diagU (p4Mark'.compose p4OuterM) * (diagU _)⁻¹ = R
    rw [hR, mul_assoc, PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_diagU]; exact one_ne_zero),
      mul_one]
  have r2 : trialRatio' p4Mate p4T = R' := by
    unfold trialRatio'
    rw [← eG]
    show unitU (Prof.span (cellProfile p4B).2) (antiT (bdL p4B)) jtSeries *
      (unitU (Prof.span (cellProfile p4T).2) (antiT (bdL p4T)) jtSeries)⁻¹ = R'
    rw [hR', mul_assoc, PowerSeries.mul_inv_cancel _ (by
      rw [← diagU_rotate hCT, constantCoeff_diagU]; exact one_ne_zero), mul_one]
  refine ⟨l2, l2', h20, h20', h2, h2', ?_, ?_, ?_, ?_⟩
  · rw [r1]; exact gR.mono (by norm_num)
  · rw [r2]; exact gR'.mono (by norm_num)
  · rw [r1]; exact a1
  · rw [r2]; exact a1'

set_option maxHeartbeats 3200000 in
/-- **`lem:private-return` at the `p = 4`, `w = 1` pair** (`lemPrivateReturn_final_of_trial_refl` with the
`Setting` of `p4_setting`, the trial `p4T`, and every other hypothesis produced). -/
theorem p4_final : ∃ LT : Matrix (Fin (Prof.span p4Mate + 1)) (Fin (Prof.span p4Mate + 1))
    LambdaField, PrivateReturnFinal p4Mate p4Mark'.E LT (trialRatio p4Mate p4T)
      (trialRatio' p4Mate p4T) 4 1 4 (trialLarge 1 (fun _ => 1) (fun _ => cellD)) := by
  obtain ⟨S, hS0, -⟩ := p4_setting
  obtain ⟨hr, h1⟩ := p4_setting_facts S hS0
  obtain ⟨CF, IF, hF, h0F, hlastF, hχ⟩ := p4_board
  obtain ⟨SFp, SFm, stp, stm, hsrcS⟩ := p4_source_data
  obtain ⟨l, l', hl0, hl0', hstrip, hstrip', g1, g2, a1, a1'⟩ := p4_calibration
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases p4Mark'_legal
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts p4Mark'_legal hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hcR : IsConnectedSkew (skewOf [5] []) := p4'_row_words.1
  have hrow : ∀ i, 1 ≤ i → i ≤ 5 → wordY (skewOf [5] []) i = 0 := by decide +kernel
  have hspR : span (skewOf [5] []) = 5 := by decide +kernel
  exact lemPrivateReturn_final_of_trial_refl (S := S) (ω := p4Mark') (p := 4) (r := 1) (M := 4)
    (a := fun _ => 1) (D := fun _ => cellD) (w := 1) (sO := 9 - 4) (t := 1)
    p4Mark'_legal p4Mark'_period (by norm_num) hph p4Mark'_width p4_layout hr (p4_chart S hr h1)
    (fun i hi => by obtain rfl : i = 0 := by omega
                    simpa using h1)
    (fun i hi => by simp [cellD_span]) (by norm_num) (by norm_num) (by rw [p4Mate_span])
    hF h0F hlastF hχ SFp SFm p4_Lp_mate p4_Lm_mate stp stm p4_hDelta (p4_hocc S hr h1) hsrcS
    p4_hsrcE p4_hstart (fun i hi => by simp [cellD_span]) hcR hspR (by omega) hrow hl0 hl0' hstrip
    hstrip' g1 g2 a1 a1'

end SkewRestorationClock.Probes
