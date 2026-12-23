/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Probes.W0Setting
import SkewRestorationClock.Probes.P4Source
import SkewRestorationClock.Probes.CompositeData

/-!
# `lem:private-return` at a width-zero pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`), at `w = 0`.

The mate is the composite `w0Mark ∘ matP4` and the source `w0Mark ∘ srcP4` over the empty mark of period `2` and
width `0`; the trial is `w0Mark ∘ trialOuter 1 4 (1) (cell)`.  `w0_final` is the conclusion of
`lemPrivateReturn_final_of_trial_refl` at this pair: the first instance of the private-return chain at width zero.
Every hypothesis is produced from the coframe input at `w0Mark` (`w0_coframe`, the `s = 0` constructor
`coframeOf_rowStrip_zero`) and from `w0_setting`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid SkewRestorationClock.Cell PowerSeries

/-- The strip data of a board. -/
def w0SrcQ (m : ℕ) (X : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) : Prop :=
  StripHyp (projOp m X jtSeries) (compN X) 2 0 4 ∧
  StripHyp (projOp m (antiT X) jtSeries) (compN (antiT X)) 2 0 4 ∧
  (∀ i ≤ 4 - 1, blk (projOp m X jtSeries) ((0 + 1) + i * 2) ((0 + 1) + i * 2) (2 - 0 - 2 + 1) =
    blk (projOp m X jtSeries) (0 + 1) (0 + 1) (2 - 0 - 2 + 1)) ∧
  (∀ i ≤ 4 - 1, blk (projOp m (antiT X) jtSeries) ((0 + 1) + i * 2) ((0 + 1) + i * 2)
      (2 - 0 - 2 + 1) =
    blk (projOp m (antiT X) jtSeries) (0 + 1) (0 + 1) (2 - 0 - 2 + 1)) ∧
  (∀ i ≤ 4, SourceCrossZero (projOp m X jtSeries) (projOp m (antiT X) jtSeries) (i * 2) 2)

set_option maxHeartbeats 1600000 in
theorem w0_base_data : w0SrcQ (Prof.span (cellProfile w0S).2) (bdL w0S) := by
  obtain ⟨-, hS, -, hs, -⟩ := w0_facts
  have hcR : IsConnectedSkew (skewOf [4] []) := w0_row_words.1
  exact composite_data_of_coframe (ω := w0Mark) (p := 2) (M := 4) (N := 4) (A := srcP4)
    (Rrow := skewOf [4] []) (w := 0) w0Mark_legal w0Mark_period (by norm_num) w0Mark_width
    (by norm_num) hS hs (by omega) hcR w0_row_words.2.2.2.2.1 le_rfl w0_row_words.2.2.2.2.2.1
    w0_coframe

section Abstract

variable {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂}
  (h₁ : cellProfile w0S = ⟨n₁, P₁⟩) (h₂ : cellProfile w0B = ⟨n₂, P₂⟩)

include h₁ h₂ in
theorem w0_hm : Prof.span P₁ = Prof.span P₂ := (w0_span1 h₁).trans (w0_span2 h₂).symm

/-- The proper board of the source, transported to the span of the mate. -/
noncomputable abbrev w0LF : Matrix (Fin (Prof.span P₂ + 1)) (Fin (Prof.span P₂ + 1)) LambdaField :=
  bcast (w0_hm h₁ h₂) (Prof.properPaddedInverse P₁)

include h₁ h₂ in
theorem w0_source_data : w0SrcQ (Prof.span P₂) (w0LF h₁ h₂) :=
  cast_family (w0_hm h₁ h₂) (Prof.properPaddedInverse P₁) w0SrcQ
    (q_of_cellProfile w0SrcQ h₁ w0_base_data)

include h₁ h₂ in
/-- **The source board on the mate's index set**: a padded inverse with the same value `χ`. -/
theorem w0_board : ∃ CF IF : Finset (Fin (Prof.span P₂ + 1)),
    IsPaddedInverse (mulMat (Prof.span P₂) jtSeries) (w0LF h₁ h₂) CF IF ∧
      (0 : Fin (Prof.span P₂ + 1)) ∉ CF ∧ Fin.last (Prof.span P₂) ∉ IF ∧
      coeff (Prof.span P₂) (valueV (Prof.span P₂) (w0LF h₁ h₂) jtSeries) =
        coeff (Prof.span P₂) (valueV (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) := by
  have e1 := w0_n1 h₁
  have e2 := w0_n2 h₂
  subst e1 e2
  have hs1 : SkewGluing.span P₁.cells = 8 := by
    have h := Prof.span_cells (P := P₁)
    have h2 := w0_span1 h₁
    unfold Prof.span at h2
    omega
  have hs2 : SkewGluing.span P₂.cells = 8 := by
    have h := Prof.span_cells (P := P₂)
    have h2 := w0_span2 h₂
    unfold Prof.span at h2
    omega
  have hpos : 0 < SkewGluing.span P₁.cells := by omega
  obtain ⟨CF, IF, hF, h0, hl, hχF⟩ := board_of_profile_bcast P₁
    (⟨SkewGluing.span P₁.cells, hpos⟩ : ℕ+) rfl (Prof.span P₂) (w0_hm h₁ h₂)
  obtain ⟨CH, IH, hH, h0H, hlH, hχH⟩ := board_of_profile P₂
    (⟨SkewGluing.span P₁.cells, hpos⟩ : ℕ+) (hs1.trans hs2.symm) (Prof.span P₂) rfl
  refine ⟨CF, IF, hF, h0, hl, ?_⟩
  have hχH' : coeff (Prof.span P₂) (valueV (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) =
      algebraMap Lambda LambdaField P₂.schur /
        algebraMap Lambda LambdaField (MvPolynomial.pderiv (⟨SkewGluing.span P₁.cells, hpos⟩ : ℕ+)
          P₂.schur) := hχH
  rw [hχH', ← w0_schur h₁ h₂]
  exact hχF

include h₂ in
theorem w0_Lp_mate :
    ReadingLayout (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
      (compN (Prof.properPaddedInverse P₂)) 2 0 4 (trialLarge 1 (fun _ => 1) (fun _ => cellD)) :=
  q_of_cellProfile (fun m X => ReadingLayout (projOp m X jtSeries) (compN X) 2 0 4
    (trialLarge 1 (fun _ => 1) (fun _ => cellD))) h₂ w0_Lp

include h₂ in
theorem w0_Lm_mate :
    ReadingLayout (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
      (compN (antiT (Prof.properPaddedInverse P₂))) 2 0 4
      (trialLargeRefl 1 4 (fun _ => 1) (fun _ => cellD)) := by
  rw [p4_large_refl]
  exact q_of_cellProfile (fun m X => ReadingLayout (projOp m (antiT X) jtSeries)
    (compN (antiT X)) 2 0 4 (trialLarge 1 (fun _ => 2) (fun _ => cellD))) h₂ w0_Lm

set_option maxHeartbeats 1600000 in
include h₂ in
/-- **`hΔ`**: the first and last principal blocks of the mate agree. -/
theorem w0_hDelta : ∀ v, v < 2 - 0 - 2 + 1 →
    Matrix.trace (shiftMat (2 - 0 - 2 + 1) v *
        blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
          ((0 + 1) + (4 - 1) * 2) ((0 + 1) + (4 - 1) * 2) (2 - 0 - 2 + 1)) =
      Matrix.trace (shiftMat (2 - 0 - 2 + 1) v *
        blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
          ((0 + 1) + 0 * 2) ((0 + 1) + 0 * 2) (2 - 0 - 2 + 1)) := by
  obtain ⟨hA, -, hsA, -⟩ := w0_facts
  have hcR : IsConnectedSkew (skewOf [4] []) := w0_row_words.1
  have base : (fun m (X : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) =>
      ∀ i ≤ 4 - 1, blk (projOp m X jtSeries) ((0 + 1) + i * 2) ((0 + 1) + i * 2) (2 - 0 - 2 + 1) =
        blk (projOp m X jtSeries) (0 + 1) (0 + 1) (2 - 0 - 2 + 1))
      (Prof.span (cellProfile w0B).2) (bdL w0B) :=
    (composite_data_of_coframe (ω := w0Mark) (p := 2) (M := 4) (N := 4) (A := matP4)
      (Rrow := skewOf [4] []) (w := 0) w0Mark_legal w0Mark_period (by norm_num) w0Mark_width
      (by norm_num) hA hsA (by omega) hcR w0_row_words.2.2.2.2.1 le_rfl
      w0_row_words.2.2.2.2.2.1 w0_coframe).2.2.1
  have e := q_of_cellProfile (fun m (X : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) =>
      ∀ i ≤ 4 - 1, blk (projOp m X jtSeries) ((0 + 1) + i * 2) ((0 + 1) + i * 2) (2 - 0 - 2 + 1) =
        blk (projOp m X jtSeries) (0 + 1) (0 + 1) (2 - 0 - 2 + 1)) h₂ base (4 - 1) le_rfl
  intro v _
  simp only [zero_mul, add_zero]
  rw [e]

include h₂ in
theorem w0_hstart : ∀ i < 4, ¬ (∃ a' l', trialLarge 1 (fun _ => 1) (fun _ => cellD) a' l' ∧
        a' ≤ i ∧ i < a' + l') →
      (i = 0 ∨ ¬ ¬ (∃ a' l', trialLarge 1 (fun _ => 1) (fun _ => cellD) a' l' ∧ a' ≤ i - 1 ∧
        i - 1 < a' + l')) →
        PrivateWindowWords P₂.cells w0Mark.E 2 0 i := by
  intro i hi _ _
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases w0Mark_legal
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts w0Mark_legal hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hsA := w0_facts.2.2.1
  have key := privateWindowWords_compose w0Mark_legal w0Mark_period (by norm_num) hph
    w0_facts.1 (j := i) (by omega)
  rw [w0Mark_width] at key
  intro r hr1 hr2
  obtain ⟨k1, k2⟩ := key r hr1 hr2
  obtain ⟨d1, d2⟩ := words_of_cellProfile w0_B_connected h₂ (i * 2 + r)
  exact ⟨d1.trans k1, d2.trans k2⟩

include h₁ h₂ in
theorem w0_hsrcE : ∀ i ≤ 4, ¬ ((∃ a' l', trialLarge 1 (fun _ => 1) (fun _ => cellD) a' l' ∧
        a' ≤ i ∧ i ≤ a' + l') ∨
      (∃ a' l', trialLargeRefl 1 4 (fun _ => 1) (fun _ => cellD) a' l' ∧ a' ≤ i ∧ i ≤ a' + l')) →
    SourceCrossZero (projOp (Prof.span P₂) (w0LF h₁ h₂) jtSeries)
      (projOp (Prof.span P₂) (antiT (w0LF h₁ h₂)) jtSeries) (i * 2 + (0 + 1)) 2 := by
  intro i hi hnc
  have hc : span cellD = 1 := cellD_span
  interval_cases i
  · obtain ⟨hA, hS, hsA, hsS, -, -, -, -, -, -, -, -, -, -, -, -, -, h0, h3, -⟩ := w0_facts
    have base := sourceCrossZero_headEnd_of_heights (ω := w0Mark) (p := 2) w0Mark_legal
      w0Mark_period (by norm_num) hS (M := 4) (i := 0) hsS (by omega) h0 (by simpa using h3)
    rw [w0Mark_width] at base
    have e := q_of_cellProfile (fun m (X : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) =>
        SourceCrossZero (projOp m X jtSeries) (projOp m (antiT X) jtSeries) (0 * 2 + 0 + 1) 2)
      h₁ base
    exact cast_family (w0_hm h₁ h₂) (Prof.properPaddedInverse P₁) (fun m (X : Matrix (Fin (m + 1))
      (Fin (m + 1)) LambdaField) => SourceCrossZero (projOp m X jtSeries)
        (projOp m (antiT X) jtSeries) (0 * 2 + (0 + 1)) 2) e
  · exact absurd (Or.inl ⟨1, 1, ⟨0, by omega, rfl, by rw [hc]⟩, by omega, by omega⟩) hnc
  · exact absurd (Or.inl ⟨1, 1, ⟨0, by omega, rfl, by rw [hc]⟩, by omega, by omega⟩) hnc
  · exact absurd (Or.inr ⟨2, 1, ⟨by omega, 0, by omega, by simp, by rw [hc]⟩, by omega, by omega⟩) hnc
  · intro a b ha hb hd
    have hbm := b.2
    have hs := w0_span2 h₂
    omega

/-- The trial of the width-zero pair. -/
noncomputable abbrev w0T : Diagram :=
  w0Mark.compose (trialOuter 1 4 (fun _ => 1) (fun _ => cellD))

set_option maxHeartbeats 1600000 in
include h₂ in
/-- **The strip identities of the trial and the calibration against the mate.** -/
theorem w0_calibration : ∃ l l' : LambdaField⟦X⟧, coeff 0 l = 1 ∧ coeff 0 l' = 1 ∧
    (∀ k, k < 4 * 2 → coeff k (diagU w0T) =
      coeff k (diagU (w0Mark.compose (skewOf [4] [])) * gridExpand 2 l)) ∧
    (∀ k, k < 4 * 2 → coeff k (unitU (Prof.span (cellProfile w0T).2) (antiT (bdL w0T)) jtSeries) =
      coeff k (unitU (Prof.span (cellProfile (w0Mark.compose (skewOf [4] []))).2)
        (antiT (bdL (w0Mark.compose (skewOf [4] [])))) jtSeries * gridExpand 2 l')) ∧
    GriddedBelow 2 (1 * 2) (trialRatio P₂ w0T) ∧ GriddedBelow 2 (1 * 2) (trialRatio' P₂ w0T) ∧
    AgreeBelow 2 (trialRatio P₂ w0T) 1 ∧ AgreeBelow 2 (trialRatio' P₂ w0T) 1 := by
  obtain ⟨hA, -, hsA, -⟩ := w0_facts
  have hT := trialOuter_connected p4_layout
  have hTs := trialOuter_span p4_layout
  have hcR : IsConnectedSkew (skewOf [4] []) := w0_row_words.1
  have hrow := w0_row_words.2.2.2.2.2.1
  have hspR := w0_row_words.2.2.2.2.1
  obtain ⟨l2, l2', h20, h20', h2, h2'⟩ := outer_strips_of_coframe (p := 2) (M := 4) (N := 4)
    (ω := w0Mark) w0Mark_legal w0Mark_period (by norm_num) hT hTs hcR hspR le_rfl hrow w0_coframe
  obtain ⟨R, R', hR, hR', hR0, hR0', gR, gRi, gR', gR'i, a1, a1'⟩ :=
    calibration_of_rowStrips (p := 2) (M := 4) (N := 4) (ω := w0Mark) w0Mark_legal
      w0Mark_period (by norm_num) hA hT hsA hTs hcR hspR le_rfl hrow (by omega)
      w0_coframe w0_coframe
  have hCT := w0Mark_legal.isConnectedSkew_compose hT
  have eF : diagU w0B = unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries :=
    congrArg (fun c : (Σ n, Profile n) => unitU (Prof.span c.2) (Prof.properPaddedInverse c.2)
      jtSeries) h₂
  have eG : unitU (Prof.span (cellProfile w0B).2) (antiT (bdL w0B)) jtSeries =
      unitU (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries :=
    congrArg (fun c : (Σ n, Profile n) => unitU (Prof.span c.2)
      (antiT (Prof.properPaddedInverse c.2)) jtSeries) h₂
  have r1 : trialRatio P₂ w0T = R := by
    unfold trialRatio
    rw [← eF]
    change diagU (w0Mark.compose matP4) * (diagU _)⁻¹ = R
    rw [hR, mul_assoc, PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_diagU]; exact one_ne_zero),
      mul_one]
  have r2 : trialRatio' P₂ w0T = R' := by
    unfold trialRatio'
    rw [← eG]
    change unitU (Prof.span (cellProfile w0B).2) (antiT (bdL w0B)) jtSeries *
      (unitU (Prof.span (cellProfile w0T).2) (antiT (bdL w0T)) jtSeries)⁻¹ = R'
    rw [hR', mul_assoc, PowerSeries.mul_inv_cancel _ (by
      rw [← diagU_rotate hCT, constantCoeff_diagU]; exact one_ne_zero), mul_one]
  refine ⟨l2, l2', h20, h20', h2, h2', ?_, ?_, ?_, ?_⟩
  · rw [r1]; exact gR.mono (by norm_num)
  · rw [r2]; exact gR'.mono (by norm_num)
  · rw [r1]; exact a1
  · rw [r2]; exact a1'

set_option maxHeartbeats 3200000 in
include h₁ h₂ in
/-- **`lem:private-return` at the width-zero pair**, for any profiles of the source and the mate. -/
theorem w0_final_of : ∃ LT : Matrix (Fin (Prof.span P₂ + 1)) (Fin (Prof.span P₂ + 1)) LambdaField,
    PrivateReturnFinal P₂ w0Mark.E LT (trialRatio P₂ w0T) (trialRatio' P₂ w0T) 2 0 4
      (trialLarge 1 (fun _ => 1) (fun _ => cellD)) := by
  obtain ⟨S, hS0, -⟩ := w0_setting h₁ h₂
  obtain ⟨hr, h1⟩ := w0_setting_facts h₂ S hS0
  obtain ⟨CF, IF, hF, h0F, hlastF, hχ⟩ := w0_board h₁ h₂
  obtain ⟨SFp, SFm, stp, stm, hsrcS⟩ := w0_source_data h₁ h₂
  obtain ⟨l, l', hl0, hl0', hstrip, hstrip', g1, g2, a1, a1'⟩ := w0_calibration h₂
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases w0Mark_legal
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts w0Mark_legal hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  exact lemPrivateReturn_final_of_trial_refl (S := S) (ω := w0Mark) (p := 2) (r := 1) (M := 4)
    (a := fun _ => 1) (D := fun _ => cellD) (w := 0) (sO := 4 - 2) (t := 1)
    w0Mark_legal w0Mark_period (by norm_num) hph w0Mark_width p4_layout hr (w0_chart h₂ S hr h1)
    (fun i hi => by obtain rfl : i = 0 := by omega
                    simpa using h1)
    (fun i hi => by simp [cellD_span]) (by norm_num) (by norm_num) (by rw [w0_span2 h₂])
    hF h0F hlastF hχ SFp SFm (w0_Lp_mate h₂) (w0_Lm_mate h₂) stp stm (w0_hDelta h₂)
    (w0_hocc h₂ S hr h1) hsrcS (w0_hsrcE h₁ h₂) (w0_hstart h₂) (fun i hi => by simp [cellD_span])
    w0_row_words.1 w0_row_words.2.2.2.2.1 le_rfl w0_row_words.2.2.2.2.2.1 hl0 hl0' hstrip hstrip'
    g1 g2 a1 a1'

end Abstract

/-- **The first width-zero instance of `lem:private-return`.** -/
theorem w0_final : ∃ LT : Matrix (Fin (Prof.span (cellProfile w0B).2 + 1))
    (Fin (Prof.span (cellProfile w0B).2 + 1)) LambdaField,
    PrivateReturnFinal (cellProfile w0B).2 w0Mark.E LT (trialRatio (cellProfile w0B).2 w0T)
      (trialRatio' (cellProfile w0B).2 w0T) 2 0 4 (trialLarge 1 (fun _ => 1) (fun _ => cellD)) :=
  w0_final_of (P₁ := (cellProfile w0S).2) (P₂ := (cellProfile w0B).2) rfl rfl

end SkewRestorationClock.Probes
