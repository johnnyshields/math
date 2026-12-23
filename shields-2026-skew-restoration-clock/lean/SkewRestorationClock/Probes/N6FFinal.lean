/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Probes.N6FSetting
import SkewRestorationClock.Probes.P4Final
import SkewRestorationClock.Grid.TrialMixed

/-!
# `lem:private-return` at the `p = 4`, `w = 2`, `N = 26` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`).

The source `n6Mate` and the mate `n6Src` are the composites of `markP4W2` with `m6MateOuter` and `m6SrcOuter`
(span `26`, `M = 6`).  The mate has two large components of the same prime, `[4, 10]` and `[12, 18]`; the trial is
`markP4W2 ∘ trialOuter 2 6 fA (cell)`.  `nf_final` is the conclusion of
`lemPrivateReturn_final_of_trial_mixed_refl` at this pair, with the source of the pair; every other hypothesis
is produced from the coframe input at `markP4W2` (`n6_coframe`).

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid SkewRestorationClock.Cell PowerSeries

theorem nf_large_refl :
    trialLargeRefl 2 6 fA (fun _ => cellD) = trialLarge 2 fA' (fun _ => cellD) := by
  funext a l
  apply propext
  unfold trialLargeRefl trialLarge
  have hc : span cellD = 1 := cellD_span
  have e0 : fA 0 = 2 := rfl
  have e1 : fA 1 = 4 := rfl
  have f0 : fA' 0 = 1 := rfl
  have f1 : fA' 1 = 3 := rfl
  constructor
  · rintro ⟨h, i, hi, h1, h2⟩
    rw [hc] at h2
    subst h2
    interval_cases i
    · rw [e0] at h1
      exact ⟨1, by omega, by rw [f1]; omega, rfl⟩
    · rw [e1] at h1
      exact ⟨0, by omega, by rw [f0]; omega, rfl⟩
  · rintro ⟨i, hi, h1, h2⟩
    rw [hc] at h2
    subst h2
    interval_cases i
    · rw [f0] at h1
      subst h1
      exact ⟨by omega, 1, by omega, by rw [e1], hc.symm⟩
    · rw [f1] at h1
      subst h1
      exact ⟨by omega, 0, by omega, by rw [e0], hc.symm⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem nf_outer_facts :
    IsConnectedSkew m6MateOuter ∧ span m6MateOuter = 6 ∧ heightB m6MateOuter 0 = 1 ∧
      heightB m6MateOuter 5 = 1 := by
  decide +kernel

/-- The mate's forward reading at the profile `n6Src`. -/
theorem nf_Lp_mate :
    ReadingLayout (projOp (Prof.span n6Src) (Prof.properPaddedInverse n6Src) jtSeries)
      (compN (Prof.properPaddedInverse n6Src)) 4 2 6 (trialLarge 2 fA (fun _ => cellD)) :=
  q_of_cellProfile (fun m X => ReadingLayout (projOp m X jtSeries) (compN X) 4 2 6
    (trialLarge 2 fA (fun _ => cellD))) n6_cellProfile_src nf_Lp

/-- The mate's turned reading at the profile `n6Src`, for the reflected layout. -/
theorem nf_Lm_mate :
    ReadingLayout (projOp (Prof.span n6Src) (antiT (Prof.properPaddedInverse n6Src)) jtSeries)
      (compN (antiT (Prof.properPaddedInverse n6Src))) 4 2 6
      (trialLargeRefl 2 6 fA (fun _ => cellD)) := by
  rw [nf_large_refl]
  exact q_of_cellProfile (fun m X => ReadingLayout (projOp m (antiT X) jtSeries)
    (compN (antiT X)) 4 2 6 (trialLarge 2 fA' (fun _ => cellD)))
    n6_cellProfile_src nf_Lm

/-- **`hΔ`**: the first and last principal blocks of the mate agree. -/
theorem nf_hDelta : ∀ v, v < 4 - 2 - 2 + 1 →
    Matrix.trace (shiftMat (4 - 2 - 2 + 1) v *
        blk (projOp (Prof.span n6Src) (Prof.properPaddedInverse n6Src) jtSeries)
          ((2 + 1) + (6 - 1) * 4) ((2 + 1) + (6 - 1) * 4) (4 - 2 - 2 + 1)) =
      Matrix.trace (shiftMat (4 - 2 - 2 + 1) v *
        blk (projOp (Prof.span n6Src) (Prof.properPaddedInverse n6Src) jtSeries)
          ((2 + 1) + 0 * 4) ((2 + 1) + 0 * 4) (4 - 2 - 2 + 1)) := by
  obtain ⟨hA, hsA, -⟩ := nf_facts
  have hcR : IsConnectedSkew (skewOf [7] []) := (n6_row_words).1
  have base : (fun m (X : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) =>
      ∀ i ≤ 6 - 1, blk (projOp m X jtSeries) ((2 + 1) + i * 4) ((2 + 1) + i * 4) (4 - 2 - 2 + 1) =
        blk (projOp m X jtSeries) (2 + 1) (2 + 1) (4 - 2 - 2 + 1))
      (Prof.span (cellProfile fB).2) (bdL fB) :=
    (composite_data_of_coframe (ω := markP4W2) (p := 4) (M := 6) (N := 7) (A := m6SrcOuter)
      (Rrow := skewOf [7] []) (w := 2) markP4W2_legal markP4W2_period (by norm_num)
      markP4W2_width (by norm_num) hA hsA (by omega) hcR (by decide +kernel) (by omega)
      (by decide +kernel) (n6_coframe hA (by omega))).2.2.1
  have e := q_of_cellProfile (fun m (X : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) =>
      ∀ i ≤ 6 - 1, blk (projOp m X jtSeries) ((2 + 1) + i * 4) ((2 + 1) + i * 4) (4 - 2 - 2 + 1) =
        blk (projOp m X jtSeries) (2 + 1) (2 + 1) (4 - 2 - 2 + 1)) n6_cellProfile_src base
    (6 - 1) le_rfl
  intro v _
  simp only [zero_mul, add_zero]
  rw [e]

/-- The trial of the pair. -/
noncomputable abbrev nfT : Diagram :=
  markP4W2.compose (trialOuter 2 6 fA (fun _ => cellD))

/-- **`hstart`**: every private window of the mate carries the words of the inner. -/
theorem nf_hstart : ∀ i < 6, ¬ (∃ a' l', trialLarge 2 fA (fun _ => cellD) a' l' ∧
        a' ≤ i ∧ i < a' + l') →
      (i = 0 ∨ ¬ ¬ (∃ a' l', trialLarge 2 fA (fun _ => cellD) a' l' ∧ a' ≤ i - 1 ∧
        i - 1 < a' + l')) →
        PrivateWindowWords n6Src.cells markP4W2.E 4 2 i := by
  intro i hi _ _
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases markP4W2_legal
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts markP4W2_legal hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hsA := nf_facts.2.1
  have key := privateWindowWords_compose markP4W2_legal markP4W2_period (by norm_num) hph
    nf_facts.1 (j := i) (by omega)
  rw [markP4W2_width] at key
  intro r hr1 hr2
  obtain ⟨k1, k2⟩ := key r hr1 hr2
  obtain ⟨d1, d2⟩ := words_of_cellProfile nf_B_connected n6_cellProfile_src (i * 4 + r)
  exact ⟨d1.trans k1, d2.trans k2⟩

/-- **`hsrcE`**: the source crossing entries at the ends of the free heads. -/
theorem nf_hsrcE : ∀ i ≤ 6, ¬ ((∃ a' l', trialLarge 2 fA (fun _ => cellD) a' l' ∧
        a' ≤ i ∧ i ≤ a' + l') ∨
      (∃ a' l', trialLargeRefl 2 6 fA (fun _ => cellD) a' l' ∧ a' ≤ i ∧ i ≤ a' + l')) →
    SourceCrossZero (projOp (Prof.span n6Src) nfLF jtSeries)
      (projOp (Prof.span n6Src) (antiT nfLF) jtSeries) (i * 4 + (2 + 1)) 4 := by
  intro i hi hnc
  have hc : span cellD = 1 := cellD_span
  interval_cases i
  · obtain ⟨hS, hs, h0, h5⟩ := nf_outer_facts
    have base := sourceCrossZero_headEnd_of_heights (ω := markP4W2) (p := 4) markP4W2_legal
      markP4W2_period (by norm_num) hS (M := 6) (i := 0) hs (by omega) h0 (by simpa using h5)
    rw [markP4W2_width] at base
    have e := q_of_cellProfile (fun m (X : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) =>
        SourceCrossZero (projOp m X jtSeries) (projOp m (antiT X) jtSeries) (0 * 4 + 2 + 1) 4)
      n6_cellProfile_mate base
    exact cast_family nf_hm (Prof.properPaddedInverse n6Mate) (fun m (X : Matrix (Fin (m + 1))
      (Fin (m + 1)) LambdaField) => SourceCrossZero (projOp m X jtSeries)
        (projOp m (antiT X) jtSeries) (0 * 4 + (2 + 1)) 4) e
  · exact absurd (Or.inr ⟨1, 1, ⟨by omega, 1, by omega, by simp [fA], by rw [hc]⟩, by omega,
      by omega⟩) hnc
  · exact absurd (Or.inl ⟨2, 1, ⟨0, by omega, by simp [fA], by rw [hc]⟩, by omega, by omega⟩) hnc
  · exact absurd (Or.inl ⟨2, 1, ⟨0, by omega, by simp [fA], by rw [hc]⟩, by omega, by omega⟩) hnc
  · exact absurd (Or.inl ⟨4, 1, ⟨1, by omega, by simp [fA], by rw [hc]⟩, by omega, by omega⟩) hnc
  · exact absurd (Or.inl ⟨4, 1, ⟨1, by omega, by simp [fA], by rw [hc]⟩, by omega, by omega⟩) hnc
  · intro a b ha hb hd
    have hbm := b.2
    have hs := n6Src_span
    omega

set_option maxHeartbeats 1600000 in
/-- **The strip identities of the trial and the calibration against the mate.** -/
theorem nf_calibration : ∃ l l' : LambdaField⟦X⟧, coeff 0 l = 1 ∧ coeff 0 l' = 1 ∧
    (∀ k, k < 6 * 4 → coeff k (diagU nfT) =
      coeff k (diagU (markP4W2.compose (skewOf [7] [])) * gridExpand 4 l)) ∧
    (∀ k, k < 6 * 4 → coeff k (unitU (Prof.span (cellProfile nfT).2) (antiT (bdL nfT)) jtSeries) =
      coeff k (unitU (Prof.span (cellProfile (markP4W2.compose (skewOf [7] []))).2)
        (antiT (bdL (markP4W2.compose (skewOf [7] [])))) jtSeries * gridExpand 4 l')) ∧
    GriddedBelow 4 (1 * 4) (trialRatio n6Src nfT) ∧
    GriddedBelow 4 (1 * 4) (trialRatio' n6Src nfT) ∧
    AgreeBelow 4 (trialRatio n6Src nfT) 1 ∧ AgreeBelow 4 (trialRatio' n6Src nfT) 1 := by
  obtain ⟨hA, hsA, -⟩ := nf_facts
  have hT := trialOuter_connected nf_layout
  have hTs := trialOuter_span nf_layout
  have hcR : IsConnectedSkew (skewOf [7] []) := (n6_row_words).1
  have hrow : ∀ i, 1 ≤ i → i ≤ 7 → wordY (skewOf [7] []) i = 0 := by decide +kernel
  have hspR : span (skewOf [7] []) = 7 := by decide +kernel
  obtain ⟨l2, l2', h20, h20', h2, h2'⟩ := outer_strips_of_coframe (p := 4) (M := 6) (N := 7)
    (ω := markP4W2) markP4W2_legal markP4W2_period (by norm_num) hT hTs hcR hspR (by omega) hrow
    (n6_coframe hT (by omega))
  obtain ⟨R, R', hR, hR', hR0, hR0', gR, gRi, gR', gR'i, a1, a1'⟩ :=
    calibration_of_rowStrips (p := 4) (M := 6) (N := 7) (ω := markP4W2) markP4W2_legal
      markP4W2_period (by norm_num) hA hT hsA hTs hcR hspR (by omega) hrow (by omega)
      (n6_coframe hA (by omega)) (n6_coframe hT (by omega))
  have hCT := markP4W2_legal.isConnectedSkew_compose hT
  have eF : diagU fB = unitU (Prof.span n6Src) (Prof.properPaddedInverse n6Src) jtSeries :=
    congrArg (fun c : (Σ n, Profile n) => unitU (Prof.span c.2) (Prof.properPaddedInverse c.2)
      jtSeries) n6_cellProfile_src
  have eG : unitU (Prof.span (cellProfile fB).2) (antiT (bdL fB)) jtSeries =
      unitU (Prof.span n6Src) (antiT (Prof.properPaddedInverse n6Src)) jtSeries :=
    congrArg (fun c : (Σ n, Profile n) => unitU (Prof.span c.2)
      (antiT (Prof.properPaddedInverse c.2)) jtSeries) n6_cellProfile_src
  have r1 : trialRatio n6Src nfT = R := by
    unfold trialRatio
    rw [← eF]
    change diagU (markP4W2.compose m6SrcOuter) * (diagU _)⁻¹ = R
    rw [hR, mul_assoc, PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_diagU]; exact one_ne_zero),
      mul_one]
  have r2 : trialRatio' n6Src nfT = R' := by
    unfold trialRatio'
    rw [← eG]
    change unitU (Prof.span (cellProfile fB).2) (antiT (bdL fB)) jtSeries *
      (unitU (Prof.span (cellProfile nfT).2) (antiT (bdL nfT)) jtSeries)⁻¹ = R'
    rw [hR', mul_assoc, PowerSeries.mul_inv_cancel _ (by
      rw [← diagU_rotate hCT, constantCoeff_diagU]; exact one_ne_zero), mul_one]
  refine ⟨l2, l2', h20, h20', h2, h2', ?_, ?_, ?_, ?_⟩
  · rw [r1]; exact gR.mono (by norm_num)
  · rw [r2]; exact gR'.mono (by norm_num)
  · rw [r1]; exact a1
  · rw [r2]; exact a1'

set_option maxHeartbeats 3200000 in
/-- **`lem:private-return` at the `p = 4`, `w = 2`, `N = 26` pair**, with the source of the pair. -/
theorem nf_final : ∃ LT : Matrix (Fin (Prof.span n6Src + 1)) (Fin (Prof.span n6Src + 1))
    LambdaField, PrivateReturnFinal n6Src markP4W2.E LT (trialRatio n6Src nfT)
      (trialRatio' n6Src nfT) 4 2 6 (trialLarge 2 fA (fun _ => cellD)) := by
  obtain ⟨S, h8, hmax⟩ := n6Flip_setting
  obtain ⟨hr, h1, h2⟩ := nf_occ S h8 hmax
  have hch := nf_childSettings S hr h1 h2
  obtain ⟨CF, IF, hF, h0F, hlastF, hχ⟩ := nf_board
  obtain ⟨SFp, SFm, stp, stm, hsrcS⟩ := nf_source_data
  obtain ⟨l, l', hl0, hl0', hstrip, hstrip', g1, g2, a1, a1'⟩ := nf_calibration
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases markP4W2_legal
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts markP4W2_legal hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hcR : IsConnectedSkew (skewOf [7] []) := (n6_row_words).1
  have hrow : ∀ i, 1 ≤ i → i ≤ 7 → wordY (skewOf [7] []) i = 0 := by decide +kernel
  have hspR : span (skewOf [7] []) = 7 := by decide +kernel
  exact lemPrivateReturn_final_of_trial_mixed_refl (ω := markP4W2) (p := 4) (r := 2) (M := 6)
    (a := fA) (D := fun _ => cellD) (P₂ := n6Src) (w := 2) (t := 1)
    markP4W2_legal markP4W2_period (by norm_num) hph markP4W2_width nf_layout
    (fun i hi => by
      interval_cases i
      · simpa [fA] using hch.1
      · simpa [fA] using hch.2)
    nf_kids (by norm_num) (by norm_num) (by rw [n6Src_span])
    hF h0F hlastF hχ SFp SFm nf_Lp_mate nf_Lm_mate stp stm nf_hDelta hsrcS
    nf_hsrcE nf_hstart (fun i hi => by simp [cellD_span]) hcR hspR (by omega) hrow hl0 hl0'
    hstrip hstrip' g1 g2 a1 a1'

end SkewRestorationClock.Probes
