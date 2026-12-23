/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/N20Final.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Probes.N20Setting

/-!
# `lem:private-return` at the `N = 20` pair (`p = 3`, `w = 2 = p - 1`)

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`), with the private
window empty.

The source `pairSrc` and the mate `pairMate` are the composites of `pairMark'` with `srcOuter` and `matOuter`
(span `20`, `M = 6`); the mate has two large components `[6, 11]`, `[12, 17]` of one prime, and the trial is
`pairMark' ∘ trialOuter 2 6 prA (cell)`.  `pr_final` is the conclusion of
`lemPrivateReturn_final_of_trial_mixed_refl_wp1` at this pair, with the source of the pair; every other hypothesis
is produced from the coframe input at `pairMark'` (`pair_coframe`).

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid SkewRestorationClock.Cell PowerSeries

theorem pr_large_refl :
    trialLargeRefl 2 6 prA (fun _ => cellD) = trialLarge 2 prA' (fun _ => cellD) := by
  funext a l
  apply propext
  unfold trialLargeRefl trialLarge
  have hc : span cellD = 1 := cellD_span
  have e0 : prA 0 = 2 := rfl
  have e1 : prA 1 = 4 := rfl
  have f0 : prA' 0 = 1 := rfl
  have f1 : prA' 1 = 3 := rfl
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

/-- The mate's forward reading at the profile `pairMate`. -/
theorem pr_Lp_mate :
    ReadingLayout (projOp (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries)
      (compN (Prof.properPaddedInverse pairMate)) 3 2 6 (trialLarge 2 prA (fun _ => cellD)) :=
  q_of_cellProfile (fun m X => ReadingLayout (projOp m X jtSeries) (compN X) 3 2 6
    (trialLarge 2 prA (fun _ => cellD))) pr_cellProfile_mate pr_Lp

/-- The mate's turned reading at the profile `pairMate`, for the reflected layout. -/
theorem pr_Lm_mate :
    ReadingLayout (projOp (Prof.span pairMate) (antiT (Prof.properPaddedInverse pairMate)) jtSeries)
      (compN (antiT (Prof.properPaddedInverse pairMate))) 3 2 6
      (trialLargeRefl 2 6 prA (fun _ => cellD)) := by
  rw [pr_large_refl]
  exact q_of_cellProfile (fun m X => ReadingLayout (projOp m (antiT X) jtSeries)
    (compN (antiT X)) 3 2 6 (trialLarge 2 prA' (fun _ => cellD)))
    pr_cellProfile_mate pr_Lm

/-- The trial of the pair. -/
noncomputable abbrev prT : Diagram :=
  pairMark'.compose (trialOuter 2 6 prA (fun _ => cellD))

/-- **`hsrcE`**: the source crossing entries at the ends of the free heads. -/
theorem pr_hsrcE : ∀ i ≤ 6, ¬ ((∃ a' l', trialLarge 2 prA (fun _ => cellD) a' l' ∧
        a' ≤ i ∧ i ≤ a' + l') ∨
      (∃ a' l', trialLargeRefl 2 6 prA (fun _ => cellD) a' l' ∧ a' ≤ i ∧ i ≤ a' + l')) →
    SourceCrossZero (projOp (Prof.span pairMate) prLF jtSeries)
      (projOp (Prof.span pairMate) (antiT prLF) jtSeries) (i * 3 + (2 + 1)) 3 := by
  intro i hi hnc
  have hc : span cellD = 1 := cellD_span
  interval_cases i
  · obtain ⟨hS, hs, h0, h5⟩ := pr_outer_facts
    have base := sourceCrossZero_headEnd_of_heights (ω := pairMark') (p := 3) pairMark'_legal
      pairMark'_period (by norm_num) hS (M := 6) (i := 0) hs (by omega) h0 (by simpa using h5)
    rw [pairMark'_width] at base
    have e := q_of_cellProfile (fun m (X : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) =>
        SourceCrossZero (projOp m X jtSeries) (projOp m (antiT X) jtSeries) (0 * 3 + 2 + 1) 3)
      pr_cellProfile_src base
    exact cast_family pr_hm (Prof.properPaddedInverse pairSrc) (fun m (X : Matrix (Fin (m + 1))
      (Fin (m + 1)) LambdaField) => SourceCrossZero (projOp m X jtSeries)
        (projOp m (antiT X) jtSeries) (0 * 3 + (2 + 1)) 3) e
  · exact absurd (Or.inr ⟨1, 1, ⟨by omega, 1, by omega, rfl, by rw [hc]⟩, by omega, by omega⟩) hnc
  · exact absurd (Or.inl ⟨2, 1, ⟨0, by omega, rfl, by rw [hc]⟩, by omega, by omega⟩) hnc
  · exact absurd (Or.inl ⟨2, 1, ⟨0, by omega, rfl, by rw [hc]⟩, by omega, by omega⟩) hnc
  · exact absurd (Or.inl ⟨4, 1, ⟨1, by omega, rfl, by rw [hc]⟩, by omega, by omega⟩) hnc
  · exact absurd (Or.inl ⟨4, 1, ⟨1, by omega, rfl, by rw [hc]⟩, by omega, by omega⟩) hnc
  · intro a b ha hb hd
    have hbm := b.2
    have hs := pairMate_span
    omega

set_option maxHeartbeats 1600000 in
/-- **The strip identities of the trial and the calibration against the mate.** -/
theorem pr_calibration : ∃ l l' : LambdaField⟦X⟧, coeff 0 l = 1 ∧ coeff 0 l' = 1 ∧
    (∀ k, k < 6 * 3 → coeff k (diagU prT) =
      coeff k (diagU (pairMark'.compose (skewOf [7] [])) * gridExpand 3 l)) ∧
    (∀ k, k < 6 * 3 → coeff k (unitU (Prof.span (cellProfile prT).2) (antiT (bdL prT)) jtSeries) =
      coeff k (unitU (Prof.span (cellProfile (pairMark'.compose (skewOf [7] []))).2)
        (antiT (bdL (pairMark'.compose (skewOf [7] [])))) jtSeries * gridExpand 3 l')) ∧
    AgreeBelow 3 (trialRatio pairMate prT) 1 ∧ AgreeBelow 3 (trialRatio' pairMate prT) 1 := by
  obtain ⟨hA, hsA, -⟩ := pr_facts
  have hT := trialOuter_connected pr_layout
  have hTs := trialOuter_span pr_layout
  have hcR : IsConnectedSkew (skewOf [7] []) := (pair_row_words).1
  have hrow : ∀ i, 1 ≤ i → i ≤ 7 → wordY (skewOf [7] []) i = 0 := by decide +kernel
  have hspR : span (skewOf [7] []) = 7 := by decide +kernel
  obtain ⟨l2, l2', h20, h20', h2, h2'⟩ := outer_strips_of_coframe (p := 3) (M := 6) (N := 7)
    (ω := pairMark') pairMark'_legal pairMark'_period (by norm_num) hT hTs hcR hspR (by omega) hrow
    (pair_coframe hT (by omega))
  obtain ⟨R, R', hR, hR', hR0, hR0', gR, gRi, gR', gR'i, a1, a1'⟩ :=
    calibration_of_rowStrips (p := 3) (M := 6) (N := 7) (ω := pairMark') pairMark'_legal
      pairMark'_period (by norm_num) hA hT hsA hTs hcR hspR (by omega) hrow (by omega)
      (pair_coframe hA (by omega)) (pair_coframe hT (by omega))
  have hCT := pairMark'_legal.isConnectedSkew_compose hT
  have eF : diagU prB = unitU (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries :=
    congrArg (fun c : (Σ n, Profile n) => unitU (Prof.span c.2) (Prof.properPaddedInverse c.2)
      jtSeries) pr_cellProfile_mate
  have eG : unitU (Prof.span (cellProfile prB).2) (antiT (bdL prB)) jtSeries =
      unitU (Prof.span pairMate) (antiT (Prof.properPaddedInverse pairMate)) jtSeries :=
    congrArg (fun c : (Σ n, Profile n) => unitU (Prof.span c.2)
      (antiT (Prof.properPaddedInverse c.2)) jtSeries) pr_cellProfile_mate
  have r1 : trialRatio pairMate prT = R := by
    unfold trialRatio
    rw [← eF]
    change diagU (pairMark'.compose matOuter) * (diagU _)⁻¹ = R
    rw [hR, mul_assoc, PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_diagU]; exact one_ne_zero),
      mul_one]
  have r2 : trialRatio' pairMate prT = R' := by
    unfold trialRatio'
    rw [← eG]
    change unitU (Prof.span (cellProfile prB).2) (antiT (bdL prB)) jtSeries *
      (unitU (Prof.span (cellProfile prT).2) (antiT (bdL prT)) jtSeries)⁻¹ = R'
    rw [hR', mul_assoc, PowerSeries.mul_inv_cancel _ (by
      rw [← diagU_rotate hCT, constantCoeff_diagU]; exact one_ne_zero), mul_one]
  refine ⟨l2, l2', h20, h20', h2, h2', ?_, ?_⟩
  · rw [r1]; exact a1
  · rw [r2]; exact a1'

set_option maxHeartbeats 3200000 in
/-- **`lem:private-return` at the `N = 20` pair**, with the source of the pair and `w = p - 1`. -/
theorem pr_final : ∃ LT : Matrix (Fin (Prof.span pairMate + 1)) (Fin (Prof.span pairMate + 1))
    LambdaField, PrivateReturnFinalW pairMate pairMark'.E LT (trialRatio pairMate prT)
      (trialRatio' pairMate prT) 3 2 6 (trialLarge 2 prA (fun _ => cellD)) := by
  obtain ⟨S, -, hmax⟩ := pair_setting_unconditional
  have hocc := pair_largeAreOccurrences S hmax
  obtain ⟨hr, h1, h2⟩ := pr_occ S hocc
  obtain ⟨CF, IF, hF, h0F, hlastF, hχ⟩ := pr_board
  obtain ⟨SFp, SFm, hsrcS⟩ := pr_source_data
  obtain ⟨l, l', hl0, hl0', hstrip, hstrip', a1, a1'⟩ := pr_calibration
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases pairMark'_legal
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts pairMark'_legal hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hcR : IsConnectedSkew (skewOf [7] []) := (pair_row_words).1
  have hrow : ∀ i, 1 ≤ i → i ≤ 7 → wordY (skewOf [7] []) i = 0 := by decide +kernel
  have hspR : span (skewOf [7] []) = 7 := by decide +kernel
  have hch := pr_childSettings S hr h1 h2
  exact lemPrivateReturn_final_of_trial_mixed_refl_wp1 (ω := pairMark') (p := 3) (r := 2) (M := 6)
    (a := prA) (D := fun _ => cellD) (P₂ := pairMate) (w := 2)
    pairMark'_legal pairMark'_period (by norm_num) hph pairMark'_width pr_layout
    (fun i hi => by
      interval_cases i
      · simpa [prA] using hch.1
      · simpa [prA] using hch.2)
    (pr_kids S hocc hr h1 h2) (by norm_num) (by norm_num) (by rw [pairMate_span])
    hF h0F hlastF hχ SFp SFm pr_Lp_mate pr_Lm_mate hsrcS pr_hsrcE hcR hspR (by omega) hrow hl0 hl0'
    hstrip hstrip' a1 a1'

end SkewRestorationClock.Probes
