/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/TrialInstance4.lean (spanning ribbon head inclusions: clock import closure)
import SkewRestorationClock.Probes.TrialSetting4
import SkewRestorationClock.Probes.TrialStart

/-!
# `lem:private-return` at the second witness, with the supplied inputs named

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`).

`w4_final` instantiates `lemPrivateReturn_final_of_trial` on the second witness (`rowInnerFour ∘
(3,3,2)/(1)`, `p = 3`, `w = 1`, `M = 5`, `t = 1`, two one-cell children): the `Setting` with its charts
(`w4_produced`), the layout, the phases, the row outer `skewOf [5] []`, the source board (the mate's own
board), `hocc`, `hsymm` and `ht` are produced here.  The remaining inputs are binders of `w4_final`: the
source and mate readings (`SFp`, `SFm`, `Lp`, `Lm`, `large'`), the stationarity data `stp`, `stm`, `hΔ`,
the source crossing entries `hsrc`, the run starts `hstart`, the strip identities `hstrip`, `hstrip'` of the
trial's outer, and the calibration `hRg`, `hRg'`, `hR1`, `hR1'`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Grid PowerSeries

/-- The trial of the second witness. -/
noncomputable abbrev w4Trial : Diagram :=
  rowInnerFour.compose (trialOuter 2 5 witnessCoarseA (fun _ => cellD))

theorem w4_final
    (S : Windows.Setting 3 1 (7 - 3) (compProfile w4_h0).schur (cellProfile witnessB4).2
      (cellProfile witnessB4).2)
    (hr : S.O₂.r = 2) (h1 : S.O₂.a 1 = 3) (h2 : S.O₂.a 2 = 9)
    {nFp nFm nHp nHm : LambdaField⟦X⟧}
    (SFp : StripHyp (projOp (Prof.span (cellProfile witnessB4).2)
      (Prof.properPaddedInverse (cellProfile witnessB4).2) jtSeries) nFp 3 1 5)
    (SFm : StripHyp (projOp (Prof.span (cellProfile witnessB4).2)
      (antiT (Prof.properPaddedInverse (cellProfile witnessB4).2)) jtSeries) nFm 3 1 5)
    (large' : ℕ → ℕ → Prop)
    (Lp : ReadingLayout (projOp (Prof.span (cellProfile witnessB4).2)
      (Prof.properPaddedInverse (cellProfile witnessB4).2) jtSeries) nHp 3 1 5
      (trialLarge 2 witnessCoarseA (fun _ => cellD)))
    (Lm : ReadingLayout (projOp (Prof.span (cellProfile witnessB4).2)
      (antiT (Prof.properPaddedInverse (cellProfile witnessB4).2)) jtSeries) nHm 3 1 5 large')
    (stp : ∀ i ≤ 5 - 1, blk (projOp (Prof.span (cellProfile witnessB4).2)
        (Prof.properPaddedInverse (cellProfile witnessB4).2) jtSeries) ((1 + 1) + i * 3)
      ((1 + 1) + i * 3) (3 - 1 - 2 + 1) =
        blk (projOp (Prof.span (cellProfile witnessB4).2)
          (Prof.properPaddedInverse (cellProfile witnessB4).2) jtSeries) (1 + 1) (1 + 1)
          (3 - 1 - 2 + 1))
    (stm : ∀ i ≤ 5 - 1, blk (projOp (Prof.span (cellProfile witnessB4).2)
        (antiT (Prof.properPaddedInverse (cellProfile witnessB4).2)) jtSeries) ((1 + 1) + i * 3)
      ((1 + 1) + i * 3) (3 - 1 - 2 + 1) =
        blk (projOp (Prof.span (cellProfile witnessB4).2)
          (antiT (Prof.properPaddedInverse (cellProfile witnessB4).2)) jtSeries) (1 + 1) (1 + 1)
          (3 - 1 - 2 + 1))
    (hΔ : ∀ v, v < 3 - 1 - 2 + 1 →
      Matrix.trace (shiftMat (3 - 1 - 2 + 1) v *
          blk (projOp (Prof.span (cellProfile witnessB4).2)
            (Prof.properPaddedInverse (cellProfile witnessB4).2) jtSeries)
            ((1 + 1) + (5 - 1) * 3) ((1 + 1) + (5 - 1) * 3) (3 - 1 - 2 + 1)) =
        Matrix.trace (shiftMat (3 - 1 - 2 + 1) v *
          blk (projOp (Prof.span (cellProfile witnessB4).2)
            (Prof.properPaddedInverse (cellProfile witnessB4).2) jtSeries)
            ((1 + 1) + 0 * 3) ((1 + 1) + 0 * 3) (3 - 1 - 2 + 1)))
    (hlayM : LargeExtremes (projOp (Prof.span (cellProfile witnessB4).2)
      (antiT (Prof.properPaddedInverse (cellProfile witnessB4).2)) jtSeries) large' 3 1)
    (hsrcS : ∀ i ≤ 5, SourceCrossZero (projOp (Prof.span (cellProfile witnessB4).2)
          (Prof.properPaddedInverse (cellProfile witnessB4).2) jtSeries)
        (projOp (Prof.span (cellProfile witnessB4).2)
          (antiT (Prof.properPaddedInverse (cellProfile witnessB4).2)) jtSeries) (i * 3) 3)
    (hsrcE : ∀ i ≤ 5, ¬ ((∃ a' l', trialLarge 2 witnessCoarseA (fun _ => cellD) a' l' ∧ a' ≤ i ∧
        i ≤ a' + l') ∨ (∃ a' l', large' a' l' ∧ a' ≤ i ∧ i ≤ a' + l')) →
      SourceCrossZero (projOp (Prof.span (cellProfile witnessB4).2)
          (Prof.properPaddedInverse (cellProfile witnessB4).2) jtSeries)
        (projOp (Prof.span (cellProfile witnessB4).2)
          (antiT (Prof.properPaddedInverse (cellProfile witnessB4).2)) jtSeries) (i * 3 + (1 + 1)) 3)
    (hrefl : ∀ a' l', large' a' l' ↔ (a' + l' ≤ 5 ∧
      trialLarge 2 witnessCoarseA (fun _ => cellD) (5 - a' - l') l'))
    (hstart : ∀ i < 5, ¬ (∃ a' l', trialLarge 2 witnessCoarseA (fun _ => cellD) a' l' ∧ a' ≤ i ∧
        i < a' + l') →
      (i = 0 ∨ ¬ ¬ (∃ a' l', trialLarge 2 witnessCoarseA (fun _ => cellD) a' l' ∧ a' ≤ i - 1 ∧
        i - 1 < a' + l')) →
        PrivateWindowWords (cellProfile witnessB4).2.cells rowInnerFour.E 3 1 i)
    {l l' : LambdaField⟦X⟧} (hl0 : coeff 0 l = 1) (hl0' : coeff 0 l' = 1)
    (hstrip : ∀ k, k < 5 * 3 →
      coeff k (diagU w4Trial) = coeff k (diagU (rowInnerFour.compose (skewOf [5] [])) *
        gridExpand 3 l))
    (hstrip' : ∀ k, k < 5 * 3 →
      coeff k (unitU (Prof.span (cellProfile w4Trial).2) (antiT (bdL w4Trial)) jtSeries) =
        coeff k (unitU (Prof.span (cellProfile (rowInnerFour.compose (skewOf [5] []))).2)
          (antiT (bdL (rowInnerFour.compose (skewOf [5] [])))) jtSeries * gridExpand 3 l'))
    (hRg : GriddedBelow 3 (1 * 3) (trialRatio (cellProfile witnessB4).2 w4Trial))
    (hRg' : GriddedBelow 3 (1 * 3) (trialRatio' (cellProfile witnessB4).2 w4Trial))
    (hR1 : AgreeBelow 3 (trialRatio (cellProfile witnessB4).2 w4Trial) 1)
    (hR1' : AgreeBelow 3 (trialRatio' (cellProfile witnessB4).2 w4Trial) 1) :
    ∃ LT : Matrix (Fin (Prof.span (cellProfile witnessB4).2 + 1))
        (Fin (Prof.span (cellProfile witnessB4).2 + 1)) LambdaField,
      PrivateReturnFinal (cellProfile witnessB4).2 rowInnerFour.E LT
        (trialRatio (cellProfile witnessB4).2 w4Trial)
        (trialRatio' (cellProfile witnessB4).2 w4Trial) 3 1 5
        (trialLarge 2 witnessCoarseA (fun _ => cellD)) := by
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases w4_legal
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts w4_legal hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hH := Prof.isPaddedInverse_properPaddedInverse (P := (cellProfile witnessB4).2)
  have h0H := Prof.properPadded_zero_notMem (P := (cellProfile witnessB4).2)
  have hlastH := Prof.properPadded_last_notMem (P := (cellProfile witnessB4).2)
  have hR : IsConnectedSkew (skewOf [5] []) := by decide +kernel
  have hspR : span (skewOf [5] []) = 5 := by decide +kernel
  have hRrow : ∀ i, 1 ≤ i → i ≤ 5 → wordY (skewOf [5] []) i = 0 := by decide +kernel
  exact lemPrivateReturn_final_of_trial (ω := rowInnerFour) (p := 3) (s0 := s') (t0 := t')
    (r := 2) (M := 5) (a := witnessCoarseA) (D := fun _ => cellD) (t := 1) S w4_legal w4_period
    (by norm_num) hph w4_width witnessLayout hr (w4_chart S hr h1 h2)
    (fun i hi => by interval_cases i <;> simp [witnessCoarseA] <;> assumption)
    (fun i hi => by rw [cellD_span]) (by norm_num) (by norm_num) (by rw [w4_span])
    hH h0H hlastH rfl SFp SFm large' Lp Lm stp stm hΔ (w4_hocc S hr h1 h2) hlayM hsrcS hsrcE hrefl hstart
    (fun i hi => by rw [cellD_span]) hR hspR le_rfl hRrow hl0 hl0' hstrip hstrip' hRg hRg' hR1 hR1'

end SkewRestorationClock.Probes
