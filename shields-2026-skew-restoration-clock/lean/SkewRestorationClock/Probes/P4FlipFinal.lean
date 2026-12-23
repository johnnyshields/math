/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Probes.P4FlipSource

/-!
# `lem:private-return` at the flipped `p = 4`, `w = 1` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`).

The mate is `p4Src = p4Mark' ∘ p4OuterS` and the source `p4Mate = p4Mark' ∘ p4OuterM` (the roles of `p4_final`
exchanged); the trial is `p4Mark' ∘ trialOuter 1 4 (2) (cell)`.  `pf_final` is the conclusion of
`lemPrivateReturn_final_of_trial_refl` for `p4Flip_setting`; every other hypothesis is produced from
`p4'_coframe`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid SkewRestorationClock.Cell PowerSeries

theorem pf_large_refl :
    trialLargeRefl 1 4 (fun _ => 2) (fun _ => cellD) =
      trialLarge 1 (fun _ => 1) (fun _ => cellD) := by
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

theorem pf_Lp_mate :
    ReadingLayout (projOp (Prof.span p4Src) (Prof.properPaddedInverse p4Src) jtSeries)
      (compN (Prof.properPaddedInverse p4Src)) 4 1 4 (trialLarge 1 (fun _ => 2) (fun _ => cellD)) :=
  q_of_cellProfile (fun m X => ReadingLayout (projOp m X jtSeries) (compN X) 4 1 4
    (trialLarge 1 (fun _ => 2) (fun _ => cellD))) p4_cellProfile_src pf_Lp

theorem pf_Lm_mate :
    ReadingLayout (projOp (Prof.span p4Src) (antiT (Prof.properPaddedInverse p4Src)) jtSeries)
      (compN (antiT (Prof.properPaddedInverse p4Src))) 4 1 4
      (trialLargeRefl 1 4 (fun _ => 2) (fun _ => cellD)) := by
  rw [pf_large_refl]
  exact q_of_cellProfile (fun m X => ReadingLayout (projOp m (antiT X) jtSeries)
    (compN (antiT X)) 4 1 4 (trialLarge 1 (fun _ => 1) (fun _ => cellD)))
    p4_cellProfile_src pf_Lm

/-- **`hΔ`**: the first and last principal blocks of the flipped mate agree. -/
theorem pf_hDelta : ∀ v, v < 4 - 1 - 2 + 1 →
    Matrix.trace (shiftMat (4 - 1 - 2 + 1) v *
        blk (projOp (Prof.span p4Src) (Prof.properPaddedInverse p4Src) jtSeries)
          ((1 + 1) + (4 - 1) * 4) ((1 + 1) + (4 - 1) * 4) (4 - 1 - 2 + 1)) =
      Matrix.trace (shiftMat (4 - 1 - 2 + 1) v *
        blk (projOp (Prof.span p4Src) (Prof.properPaddedInverse p4Src) jtSeries)
          ((1 + 1) + 0 * 4) ((1 + 1) + 0 * 4) (4 - 1 - 2 + 1)) := by
  obtain ⟨hA, hsA, -⟩ := pf_facts
  have hcR : IsConnectedSkew (skewOf [5] []) := p4'_row_words.1
  have base : (fun m (X : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) =>
      ∀ i ≤ 4 - 1, blk (projOp m X jtSeries) ((1 + 1) + i * 4) ((1 + 1) + i * 4) (4 - 1 - 2 + 1) =
        blk (projOp m X jtSeries) (1 + 1) (1 + 1) (4 - 1 - 2 + 1))
      (Prof.span (cellProfile pfB).2) (bdL pfB) :=
    (composite_data_of_coframe (ω := p4Mark') (p := 4) (M := 4) (N := 5) (A := p4OuterS)
      (Rrow := skewOf [5] []) (w := 1) p4Mark'_legal p4Mark'_period (by norm_num) p4Mark'_width
      (by norm_num) hA hsA (by omega) hcR (by decide +kernel) (by omega)
      (by decide +kernel) (p4'_coframe hA (by omega))).2.2.1
  have e := q_of_cellProfile (fun m (X : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) =>
      ∀ i ≤ 4 - 1, blk (projOp m X jtSeries) ((1 + 1) + i * 4) ((1 + 1) + i * 4) (4 - 1 - 2 + 1) =
        blk (projOp m X jtSeries) (1 + 1) (1 + 1) (4 - 1 - 2 + 1)) p4_cellProfile_src base
    (4 - 1) le_rfl
  intro v _
  simp only [zero_mul, add_zero]
  rw [e]

/-- The trial of the flipped pair. -/
noncomputable abbrev pfT : Diagram :=
  p4Mark'.compose (trialOuter 1 4 (fun _ => 2) (fun _ => cellD))

theorem pf_hstart : ∀ i < 4, ¬ (∃ a' l', trialLarge 1 (fun _ => 2) (fun _ => cellD) a' l' ∧
        a' ≤ i ∧ i < a' + l') →
      (i = 0 ∨ ¬ ¬ (∃ a' l', trialLarge 1 (fun _ => 2) (fun _ => cellD) a' l' ∧ a' ≤ i - 1 ∧
        i - 1 < a' + l')) →
        PrivateWindowWords p4Src.cells p4Mark'.E 4 1 i := by
  intro i hi _ _
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases p4Mark'_legal
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts p4Mark'_legal hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hsA := pf_facts.2.1
  have key := privateWindowWords_compose p4Mark'_legal p4Mark'_period (by norm_num) hph
    p4OuterS_connected (j := i) (by omega)
  rw [p4Mark'_width] at key
  rw [p4Src_cells]
  exact key

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem pf_outer_heights : heightB p4OuterM 0 = 1 ∧ heightB p4OuterM 3 = 1 := by decide +kernel

theorem pf_hsrcE : ∀ i ≤ 4, ¬ ((∃ a' l', trialLarge 1 (fun _ => 2) (fun _ => cellD) a' l' ∧
        a' ≤ i ∧ i ≤ a' + l') ∨
      (∃ a' l', trialLargeRefl 1 4 (fun _ => 2) (fun _ => cellD) a' l' ∧ a' ≤ i ∧ i ≤ a' + l')) →
    SourceCrossZero (projOp (Prof.span p4Src) pfLF jtSeries)
      (projOp (Prof.span p4Src) (antiT pfLF) jtSeries) (i * 4 + (1 + 1)) 4 := by
  intro i hi hnc
  have hc : span cellD = 1 := cellD_span
  interval_cases i
  · obtain ⟨hA, hsA, -⟩ := p4_facts
    obtain ⟨h0, h3⟩ := pf_outer_heights
    have base := sourceCrossZero_headEnd_of_heights (ω := p4Mark') (p := 4) p4Mark'_legal
      p4Mark'_period (by norm_num) hA (M := 4) (i := 0) hsA (by omega) h0 (by simpa using h3)
    rw [p4Mark'_width] at base
    have e := q_of_cellProfile (fun m (X : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) =>
        SourceCrossZero (projOp m X jtSeries) (projOp m (antiT X) jtSeries) (0 * 4 + 1 + 1) 4)
      p4_cellProfile_mate base
    exact cast_family pf_hm (Prof.properPaddedInverse p4Mate) (fun m (X : Matrix (Fin (m + 1))
      (Fin (m + 1)) LambdaField) => SourceCrossZero (projOp m X jtSeries)
        (projOp m (antiT X) jtSeries) (0 * 4 + (1 + 1)) 4) e
  · exact absurd (Or.inr ⟨1, 1, ⟨by omega, 0, by omega, rfl, by rw [hc]⟩, by omega, by omega⟩) hnc
  · exact absurd (Or.inl ⟨2, 1, ⟨0, by omega, rfl, by rw [hc]⟩, by omega, by omega⟩) hnc
  · exact absurd (Or.inl ⟨2, 1, ⟨0, by omega, rfl, by rw [hc]⟩, by omega, by omega⟩) hnc
  · intro a b ha hb hd
    have hbm := b.2
    have hs := p4Src_span
    omega

set_option maxHeartbeats 1600000 in
theorem pf_calibration : ∃ l l' : LambdaField⟦X⟧, coeff 0 l = 1 ∧ coeff 0 l' = 1 ∧
    (∀ k, k < 4 * 4 → coeff k (diagU pfT) =
      coeff k (diagU (p4Mark'.compose (skewOf [5] [])) * gridExpand 4 l)) ∧
    (∀ k, k < 4 * 4 → coeff k (unitU (Prof.span (cellProfile pfT).2) (antiT (bdL pfT)) jtSeries) =
      coeff k (unitU (Prof.span (cellProfile (p4Mark'.compose (skewOf [5] []))).2)
        (antiT (bdL (p4Mark'.compose (skewOf [5] [])))) jtSeries * gridExpand 4 l')) ∧
    GriddedBelow 4 (1 * 4) (trialRatio p4Src pfT) ∧
    GriddedBelow 4 (1 * 4) (trialRatio' p4Src pfT) ∧
    AgreeBelow 4 (trialRatio p4Src pfT) 1 ∧ AgreeBelow 4 (trialRatio' p4Src pfT) 1 := by
  obtain ⟨hA, hsA, -⟩ := pf_facts
  have hT := trialOuter_connected p4_layout'
  have hTs := trialOuter_span p4_layout'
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
  have eF : diagU pfB = unitU (Prof.span p4Src) (Prof.properPaddedInverse p4Src) jtSeries :=
    congrArg (fun c : (Σ n, Profile n) => unitU (Prof.span c.2) (Prof.properPaddedInverse c.2)
      jtSeries) p4_cellProfile_src
  have eG : unitU (Prof.span (cellProfile pfB).2) (antiT (bdL pfB)) jtSeries =
      unitU (Prof.span p4Src) (antiT (Prof.properPaddedInverse p4Src)) jtSeries :=
    congrArg (fun c : (Σ n, Profile n) => unitU (Prof.span c.2)
      (antiT (Prof.properPaddedInverse c.2)) jtSeries) p4_cellProfile_src
  have r1 : trialRatio p4Src pfT = R := by
    unfold trialRatio
    rw [← eF]
    change diagU (p4Mark'.compose p4OuterS) * (diagU _)⁻¹ = R
    rw [hR, mul_assoc, PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_diagU]; exact one_ne_zero),
      mul_one]
  have r2 : trialRatio' p4Src pfT = R' := by
    unfold trialRatio'
    rw [← eG]
    change unitU (Prof.span (cellProfile pfB).2) (antiT (bdL pfB)) jtSeries *
      (unitU (Prof.span (cellProfile pfT).2) (antiT (bdL pfT)) jtSeries)⁻¹ = R'
    rw [hR', mul_assoc, PowerSeries.mul_inv_cancel _ (by
      rw [← diagU_rotate hCT, constantCoeff_diagU]; exact one_ne_zero), mul_one]
  refine ⟨l2, l2', h20, h20', h2, h2', ?_, ?_, ?_, ?_⟩
  · rw [r1]; exact gR.mono (by norm_num)
  · rw [r2]; exact gR'.mono (by norm_num)
  · rw [r1]; exact a1
  · rw [r2]; exact a1'

set_option maxHeartbeats 3200000 in
/-- **`lem:private-return` at the flipped `p = 4`, `w = 1` pair**. -/
theorem pf_final : ∃ LT : Matrix (Fin (Prof.span p4Src + 1)) (Fin (Prof.span p4Src + 1))
    LambdaField, PrivateReturnFinal p4Src p4Mark'.E LT (trialRatio p4Src pfT)
      (trialRatio' p4Src pfT) 4 1 4 (trialLarge 1 (fun _ => 2) (fun _ => cellD)) := by
  obtain ⟨S, hS0, -⟩ := p4Flip_setting
  obtain ⟨hr, h1⟩ := pf_setting_facts S hS0
  obtain ⟨CF, IF, hF, h0F, hlastF, hχ⟩ := pf_board
  obtain ⟨SFp, SFm, stp, stm, hsrcS⟩ := pf_source_data
  obtain ⟨l, l', hl0, hl0', hstrip, hstrip', g1, g2, a1, a1'⟩ := pf_calibration
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases p4Mark'_legal
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts p4Mark'_legal hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hcR : IsConnectedSkew (skewOf [5] []) := p4'_row_words.1
  have hrow : ∀ i, 1 ≤ i → i ≤ 5 → wordY (skewOf [5] []) i = 0 := by decide +kernel
  have hspR : span (skewOf [5] []) = 5 := by decide +kernel
  exact lemPrivateReturn_final_of_trial_refl (S := S) (ω := p4Mark') (p := 4) (r := 1) (M := 4)
    (a := fun _ => 2) (D := fun _ => cellD) (w := 1) (sO := 5) (t := 1)
    p4Mark'_legal p4Mark'_period (by norm_num) hph p4Mark'_width p4_layout' hr (pf_chart S hr h1)
    (fun i hi => by obtain rfl : i = 0 := by omega
                    simpa using h1)
    (fun i hi => by simp [cellD_span]) (by norm_num) (by norm_num) (by rw [p4Src_span])
    hF h0F hlastF hχ SFp SFm pf_Lp_mate pf_Lm_mate stp stm pf_hDelta (pf_hocc S hr h1) hsrcS
    pf_hsrcE pf_hstart (fun i hi => by simp [cellD_span]) hcR hspR (by omega) hrow hl0 hl0' hstrip
    hstrip' g1 g2 a1 a1'

end SkewRestorationClock.Probes
