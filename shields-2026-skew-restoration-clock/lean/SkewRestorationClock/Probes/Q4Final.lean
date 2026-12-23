/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Probes.Q4Setting
import SkewRestorationClock.Probes.P4Final

/-!
# `lem:private-return` at the `p = 4`, `w = 2` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`).

The source `q4Src` and the mate `q4Mate` are the composites of `markP4W2` with the half-turn outers `srcP4` and
`matP4` (span `18`).  The trial is `markP4W2 ∘ trialOuter 1 4 (1) (cell)`.  `q4_final` is the conclusion of
`lemPrivateReturn_final_of_trial_refl` at this pair; the `Setting` is `q4_setting` and every other hypothesis is
produced from the coframe input at `markP4W2` (`p4w2_coframe`, a rational signal).

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid SkewRestorationClock.Cell PowerSeries

/-- The mate's forward reading at the profile `q4Mate`. -/
theorem q4_Lp_mate :
    ReadingLayout (projOp (Prof.span q4Mate) (Prof.properPaddedInverse q4Mate) jtSeries)
      (compN (Prof.properPaddedInverse q4Mate)) 4 2 4 (trialLarge 1 (fun _ => 1) (fun _ => cellD)) :=
  q_of_cellProfile (fun m X => ReadingLayout (projOp m X jtSeries) (compN X) 4 2 4
    (trialLarge 1 (fun _ => 1) (fun _ => cellD))) q4_cellProfile_mate q4_Lp

/-- The mate's turned reading at the profile `q4Mate`, for the reflected layout. -/
theorem q4_Lm_mate :
    ReadingLayout (projOp (Prof.span q4Mate) (antiT (Prof.properPaddedInverse q4Mate)) jtSeries)
      (compN (antiT (Prof.properPaddedInverse q4Mate))) 4 2 4
      (trialLargeRefl 1 4 (fun _ => 1) (fun _ => cellD)) := by
  rw [p4_large_refl]
  exact q_of_cellProfile (fun m X => ReadingLayout (projOp m (antiT X) jtSeries)
    (compN (antiT X)) 4 2 4 (trialLarge 1 (fun _ => 2) (fun _ => cellD)))
    q4_cellProfile_mate q4_Lm

/-- **`hΔ`**: the first and last principal blocks of the mate agree. -/
theorem q4_hDelta : ∀ v, v < 4 - 2 - 2 + 1 →
    Matrix.trace (shiftMat (4 - 2 - 2 + 1) v *
        blk (projOp (Prof.span q4Mate) (Prof.properPaddedInverse q4Mate) jtSeries)
          ((2 + 1) + (4 - 1) * 4) ((2 + 1) + (4 - 1) * 4) (4 - 2 - 2 + 1)) =
      Matrix.trace (shiftMat (4 - 2 - 2 + 1) v *
        blk (projOp (Prof.span q4Mate) (Prof.properPaddedInverse q4Mate) jtSeries)
          ((2 + 1) + 0 * 4) ((2 + 1) + 0 * 4) (4 - 2 - 2 + 1)) := by
  obtain ⟨hA, hsA, -⟩ := q4_facts
  have hcR : IsConnectedSkew (skewOf [5] []) := p4w2_row_words.1
  have base : (fun m (X : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) =>
      ∀ i ≤ 4 - 1, blk (projOp m X jtSeries) ((2 + 1) + i * 4) ((2 + 1) + i * 4) (4 - 2 - 2 + 1) =
        blk (projOp m X jtSeries) (2 + 1) (2 + 1) (4 - 2 - 2 + 1))
      (Prof.span (cellProfile q4B).2) (bdL q4B) :=
    (composite_data_of_coframe (ω := markP4W2) (p := 4) (M := 4) (N := 5) (A := matP4)
      (Rrow := skewOf [5] []) (w := 2) markP4W2_legal markP4W2_period (by norm_num)
      markP4W2_width (by norm_num) hA hsA (by omega) hcR (by decide +kernel) (by omega)
      (by decide +kernel) (p4w2_coframe hA (by omega))).2.2.1
  have e := q_of_cellProfile (fun m (X : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) =>
      ∀ i ≤ 4 - 1, blk (projOp m X jtSeries) ((2 + 1) + i * 4) ((2 + 1) + i * 4) (4 - 2 - 2 + 1) =
        blk (projOp m X jtSeries) (2 + 1) (2 + 1) (4 - 2 - 2 + 1)) q4_cellProfile_mate base
    (4 - 1) le_rfl
  intro v _
  simp only [zero_mul, add_zero]
  rw [e]

/-- The trial of the pair. -/
noncomputable abbrev q4T : Diagram :=
  markP4W2.compose (trialOuter 1 4 (fun _ => 1) (fun _ => cellD))

/-- **`hstart`**: every private window of the mate carries the words of the inner. -/
theorem q4_hstart : ∀ i < 4, ¬ (∃ a' l', trialLarge 1 (fun _ => 1) (fun _ => cellD) a' l' ∧
        a' ≤ i ∧ i < a' + l') →
      (i = 0 ∨ ¬ ¬ (∃ a' l', trialLarge 1 (fun _ => 1) (fun _ => cellD) a' l' ∧ a' ≤ i - 1 ∧
        i - 1 < a' + l')) →
        PrivateWindowWords q4Mate.cells markP4W2.E 4 2 i := by
  intro i hi _ _
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases markP4W2_legal
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts markP4W2_legal hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hsA := q4_facts.2.1
  have key := privateWindowWords_compose markP4W2_legal markP4W2_period (by norm_num) hph
    outers_connected.2.1 (j := i) (by omega)
  rw [markP4W2_width] at key
  intro r hr1 hr2
  obtain ⟨k1, k2⟩ := key r hr1 hr2
  obtain ⟨d1, d2⟩ := words_of_cellProfile q4_B_connected q4_cellProfile_mate (i * 4 + r)
  exact ⟨d1.trans k1, d2.trans k2⟩

/-- **`hsrcE`**: the source crossing entries at the ends of the free heads. -/
theorem q4_hsrcE : ∀ i ≤ 4, ¬ ((∃ a' l', trialLarge 1 (fun _ => 1) (fun _ => cellD) a' l' ∧
        a' ≤ i ∧ i ≤ a' + l') ∨
      (∃ a' l', trialLargeRefl 1 4 (fun _ => 1) (fun _ => cellD) a' l' ∧ a' ≤ i ∧ i ≤ a' + l')) →
    SourceCrossZero (projOp (Prof.span q4Mate) q4LF jtSeries)
      (projOp (Prof.span q4Mate) (antiT q4LF) jtSeries) (i * 4 + (2 + 1)) 4 := by
  intro i hi hnc
  have hc : span cellD = 1 := cellD_span
  interval_cases i
  · obtain ⟨hS, hs, h0, h3⟩ := q4_outer_facts
    have base := sourceCrossZero_headEnd_of_heights (ω := markP4W2) (p := 4) markP4W2_legal
      markP4W2_period (by norm_num) hS (M := 4) (i := 0) hs (by omega) h0 (by simpa using h3)
    rw [markP4W2_width] at base
    have e := q_of_cellProfile (fun m (X : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) =>
        SourceCrossZero (projOp m X jtSeries) (projOp m (antiT X) jtSeries) (0 * 4 + 2 + 1) 4)
      q4_cellProfile_src base
    exact cast_family q4_hm (Prof.properPaddedInverse q4Src) (fun m (X : Matrix (Fin (m + 1))
      (Fin (m + 1)) LambdaField) => SourceCrossZero (projOp m X jtSeries)
        (projOp m (antiT X) jtSeries) (0 * 4 + (2 + 1)) 4) e
  · exact absurd (Or.inl ⟨1, 1, ⟨0, by omega, rfl, by rw [hc]⟩, by omega, by omega⟩) hnc
  · exact absurd (Or.inl ⟨1, 1, ⟨0, by omega, rfl, by rw [hc]⟩, by omega, by omega⟩) hnc
  · exact absurd (Or.inr ⟨2, 1, ⟨by omega, 0, by omega, by simp, by rw [hc]⟩, by omega, by omega⟩) hnc
  · intro a b ha hb hd
    have hbm := b.2
    have hs := q4Mate_span
    omega

set_option maxHeartbeats 1600000 in
/-- **The strip identities of the trial and the calibration against the mate.** -/
theorem q4_calibration : ∃ l l' : LambdaField⟦X⟧, coeff 0 l = 1 ∧ coeff 0 l' = 1 ∧
    (∀ k, k < 4 * 4 → coeff k (diagU q4T) =
      coeff k (diagU (markP4W2.compose (skewOf [5] [])) * gridExpand 4 l)) ∧
    (∀ k, k < 4 * 4 → coeff k (unitU (Prof.span (cellProfile q4T).2) (antiT (bdL q4T)) jtSeries) =
      coeff k (unitU (Prof.span (cellProfile (markP4W2.compose (skewOf [5] []))).2)
        (antiT (bdL (markP4W2.compose (skewOf [5] [])))) jtSeries * gridExpand 4 l')) ∧
    GriddedBelow 4 (1 * 4) (trialRatio q4Mate q4T) ∧
    GriddedBelow 4 (1 * 4) (trialRatio' q4Mate q4T) ∧
    AgreeBelow 4 (trialRatio q4Mate q4T) 1 ∧ AgreeBelow 4 (trialRatio' q4Mate q4T) 1 := by
  obtain ⟨hA, hsA, -⟩ := q4_facts
  have hT := trialOuter_connected p4_layout
  have hTs := trialOuter_span p4_layout
  have hcR : IsConnectedSkew (skewOf [5] []) := p4w2_row_words.1
  have hrow : ∀ i, 1 ≤ i → i ≤ 5 → wordY (skewOf [5] []) i = 0 := by decide +kernel
  have hspR : span (skewOf [5] []) = 5 := by decide +kernel
  obtain ⟨l2, l2', h20, h20', h2, h2'⟩ := outer_strips_of_coframe (p := 4) (M := 4) (N := 5)
    (ω := markP4W2) markP4W2_legal markP4W2_period (by norm_num) hT hTs hcR hspR (by omega) hrow
    (p4w2_coframe hT (by omega))
  obtain ⟨R, R', hR, hR', hR0, hR0', gR, gRi, gR', gR'i, a1, a1'⟩ :=
    calibration_of_rowStrips (p := 4) (M := 4) (N := 5) (ω := markP4W2) markP4W2_legal
      markP4W2_period (by norm_num) hA hT hsA hTs hcR hspR (by omega) hrow (by omega)
      (p4w2_coframe hA (by omega)) (p4w2_coframe hT (by omega))
  have hCT := markP4W2_legal.isConnectedSkew_compose hT
  have eF : diagU q4B = unitU (Prof.span q4Mate) (Prof.properPaddedInverse q4Mate) jtSeries :=
    congrArg (fun c : (Σ n, Profile n) => unitU (Prof.span c.2) (Prof.properPaddedInverse c.2)
      jtSeries) q4_cellProfile_mate
  have eG : unitU (Prof.span (cellProfile q4B).2) (antiT (bdL q4B)) jtSeries =
      unitU (Prof.span q4Mate) (antiT (Prof.properPaddedInverse q4Mate)) jtSeries :=
    congrArg (fun c : (Σ n, Profile n) => unitU (Prof.span c.2)
      (antiT (Prof.properPaddedInverse c.2)) jtSeries) q4_cellProfile_mate
  have r1 : trialRatio q4Mate q4T = R := by
    unfold trialRatio
    rw [← eF]
    show diagU (markP4W2.compose matP4) * (diagU _)⁻¹ = R
    rw [hR, mul_assoc, PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_diagU]; exact one_ne_zero),
      mul_one]
  have r2 : trialRatio' q4Mate q4T = R' := by
    unfold trialRatio'
    rw [← eG]
    show unitU (Prof.span (cellProfile q4B).2) (antiT (bdL q4B)) jtSeries *
      (unitU (Prof.span (cellProfile q4T).2) (antiT (bdL q4T)) jtSeries)⁻¹ = R'
    rw [hR', mul_assoc, PowerSeries.mul_inv_cancel _ (by
      rw [← diagU_rotate hCT, constantCoeff_diagU]; exact one_ne_zero), mul_one]
  refine ⟨l2, l2', h20, h20', h2, h2', ?_, ?_, ?_, ?_⟩
  · rw [r1]; exact gR.mono (by norm_num)
  · rw [r2]; exact gR'.mono (by norm_num)
  · rw [r1]; exact a1
  · rw [r2]; exact a1'

set_option maxHeartbeats 3200000 in
/-- **`lem:private-return` at the `p = 4`, `w = 2` pair**. -/
theorem q4_final : ∃ LT : Matrix (Fin (Prof.span q4Mate + 1)) (Fin (Prof.span q4Mate + 1))
    LambdaField, PrivateReturnFinal q4Mate markP4W2.E LT (trialRatio q4Mate q4T)
      (trialRatio' q4Mate q4T) 4 2 4 (trialLarge 1 (fun _ => 1) (fun _ => cellD)) := by
  obtain ⟨S, hS0, -⟩ := q4_setting
  obtain ⟨hr, h1⟩ := q4_setting_facts S hS0
  obtain ⟨CF, IF, hF, h0F, hlastF, hχ⟩ := q4_board
  obtain ⟨SFp, SFm, stp, stm, hsrcS⟩ := q4_source_data
  obtain ⟨l, l', hl0, hl0', hstrip, hstrip', g1, g2, a1, a1'⟩ := q4_calibration
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases markP4W2_legal
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts markP4W2_legal hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hcR : IsConnectedSkew (skewOf [5] []) := p4w2_row_words.1
  have hrow : ∀ i, 1 ≤ i → i ≤ 5 → wordY (skewOf [5] []) i = 0 := by decide +kernel
  have hspR : span (skewOf [5] []) = 5 := by decide +kernel
  exact lemPrivateReturn_final_of_trial_refl (S := S) (ω := markP4W2) (p := 4) (r := 1) (M := 4)
    (a := fun _ => 1) (D := fun _ => cellD) (w := 2) (sO := 6) (t := 1)
    markP4W2_legal markP4W2_period (by norm_num) hph markP4W2_width p4_layout hr (q4_chart S hr h1)
    (fun i hi => by obtain rfl : i = 0 := by omega
                    simpa using h1)
    (fun i hi => by simp [cellD_span]) (by norm_num) (by norm_num) (by rw [q4Mate_span])
    hF h0F hlastF hχ SFp SFm q4_Lp_mate q4_Lm_mate stp stm q4_hDelta (q4_hocc S hr h1) hsrcS
    q4_hsrcE q4_hstart (fun i hi => by simp [cellD_span]) hcR hspR (by omega) hrow hl0 hl0' hstrip
    hstrip' g1 g2 a1 a1'

end SkewRestorationClock.Probes
