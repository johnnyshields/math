/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/TrialDelta4.lean (spanning ribbon head inclusions: clock import closure)
import SkewRestorationClock.Probes.TrialCalib4
import SkewRestorationClock.Probes.EndBlocks

/-!
# `hΔ` at the second witness

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`): the principal blocks of the first and the last private window have equal traces
against the shifts.

On the second witness (`p = 3`, `w = 1`, `M = 5`) the private windows `I_0`, `I_4` are the single sites
`2`, `14`; both are cut at both ends (closed-word heights `1` at `1, 2, 13, 14`) and carry the same flags
(neither is a column or a row flag).  `w4_hDelta` is the input `hΔ` of `w4_final` for the mate's own board.
The general `hΔ_of_flags` asks for the cuts at every window and does not apply inside the large intervals.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Grid PowerSeries

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem w4_end_heights :
    heightB witnessB4 1 = 1 ∧ heightB witnessB4 2 = 1 ∧ heightB witnessB4 13 = 1 ∧
      heightB witnessB4 14 = 1 := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem w4_end_words :
    wordY witnessB4 14 = wordY witnessB4 2 ∧ wordX witnessB4 14 = wordX witnessB4 2 := by
  decide +kernel

theorem w4_hDelta : ∀ v, v < 3 - 1 - 2 + 1 →
    Matrix.trace (shiftMat (3 - 1 - 2 + 1) v *
        blk (projOp (Prof.span (cellProfile witnessB4).2)
          (Prof.properPaddedInverse (cellProfile witnessB4).2) jtSeries)
          ((1 + 1) + (5 - 1) * 3) ((1 + 1) + (5 - 1) * 3) (3 - 1 - 2 + 1)) =
      Matrix.trace (shiftMat (3 - 1 - 2 + 1) v *
        blk (projOp (Prof.span (cellProfile witnessB4).2)
          (Prof.properPaddedInverse (cellProfile witnessB4).2) jtSeries)
          ((1 + 1) + 0 * 3) ((1 + 1) + 0 * 3) (3 - 1 - 2 + 1)) := by
  intro v _
  have hspan := w4_span
  have hH := Prof.isPaddedInverse_properPaddedInverse (P := (cellProfile witnessB4).2)
  obtain ⟨h1, h2, h13, h14⟩ := w4_end_heights
  have hc : ∀ d, 1 ≤ d → d ≤ 15 → heightB witnessB4 (d - 1) = 1 →
      IsCut (Prof.properPaddedInverse (cellProfile witnessB4).2) d := fun d hd1 hd hh =>
    isCut_properPadded_generic _ hd1 (by omega)
      (by rw [Domino.heightB_cellProfile w4_connected (by rw [w4_facts.1]; omega)]; exact hh)
  have hwY : ∀ y, y ≤ 0 → wordY (cellProfile witnessB4).2.cells (14 + y) =
      wordY (cellProfile witnessB4).2.cells (2 + y) := by
    intro y hy
    obtain rfl : y = 0 := by omega
    rw [← Domino.wordY_cellProfile w4_connected, ← Domino.wordY_cellProfile w4_connected]
    exact w4_end_words.1
  have hwX : ∀ y, y ≤ 0 → wordX (cellProfile witnessB4).2.cells (14 + y) =
      wordX (cellProfile witnessB4).2.cells (2 + y) := by
    intro y hy
    obtain rfl : y = 0 := by omega
    rw [← Domino.wordX_cellProfile w4_connected, ← Domino.wordX_cellProfile w4_connected]
    exact w4_end_words.2
  obtain ⟨sC, sI⟩ := winSel_eq_of_words2 (cellProfile witnessB4).2 (a := 14) (a' := 2) (len := 0)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hwY hwX
  have hb : blk (projOp (Prof.span (cellProfile witnessB4).2)
        (Prof.properPaddedInverse (cellProfile witnessB4).2) jtSeries) 14 14 1 =
      blk (projOp (Prof.span (cellProfile witnessB4).2)
        (Prof.properPaddedInverse (cellProfile witnessB4).2) jtSeries) 2 2 1 :=
    blk_projOpOf_congr_flags hH (a := 14) (a' := 2) (w := 0) (by omega) (by omega)
      (hc 14 (by omega) (by omega) (by simpa using h13))
      (hc 15 (by omega) (by omega) (by simpa using h14))
      (hc 2 (by omega) (by omega) (by simpa using h1))
      (hc 3 (by omega) (by omega) (by simpa using h2)) sC sI _
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, zero_mul, add_zero]
  rw [hb]

/-- **`lem:private-return` at the second witness with the calibration and `hΔ` produced.** -/
theorem w4_final2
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
          (antiT (bdL (rowInnerFour.compose (skewOf [5] [])))) jtSeries * gridExpand 3 l')) :
    ∃ LT : Matrix (Fin (Prof.span (cellProfile witnessB4).2 + 1))
        (Fin (Prof.span (cellProfile witnessB4).2 + 1)) LambdaField,
      PrivateReturnFinal (cellProfile witnessB4).2 rowInnerFour.E LT
        (trialRatio (cellProfile witnessB4).2 w4Trial)
        (trialRatio' (cellProfile witnessB4).2 w4Trial) 3 1 5
        (trialLarge 2 witnessCoarseA (fun _ => cellD)) := by
  exact w4_final' S hr h1 h2 SFp SFm large' Lp Lm stp stm w4_hDelta hlayM hsrcS hsrcE hrefl hstart hl0 hl0' hstrip hstrip'

end SkewRestorationClock.Probes
