/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/PrivateFlags.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.DetTrace

/-!
# The flags of the private windows of the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`lem:private-count`, second assertion, and `lem:stationary`): "The last private square is
the turn of the opposite first one, so both end determinants and ranks agree.  Apply
`lem:stationary`."

`private_flags_stationary` assembles the board-level pieces.  For a source and a Schur-equal mate
(proper padded inverses of `M_H`) and a chain of windows `a + i s`, `0 ≤ i ≤ M`, of length `w + 1`,
cut on both sides in the four readings:

* the source windows have equal flags in each reading (`hSp`, `hSm`), hence stationary principal blocks
  (`blk_projOpOf_congr_flags`);
* the first and the last window of the plus reading of the mate contain the same number of starts of
  every prime color (`hcount`: `chart_private_count` for the first window, `card_turn_window` for the
  last) and the same rank (`hrank`), hence equal end traces (`blk_trace_shift_eq_of_counts`);
* then `mate_flags_stationary`: consecutive windows of each mate reading have equal selected rows and
  columns.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators PowerSeries

variable {m : ℕ} {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
  {CF IF CH IH : Finset (Fin (m + 1))}

open Classical in
/-- **The flags of the mate's windows are stationary, from the counts and the ranks.** -/
theorem private_flags_stationary
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    {s w a M : ℕ} (hs : 1 ≤ s) (hsℓ : s + (w + 1) ≤ m + 1) (hw : a + M * s + (w + 1) ≤ m + 1)
    (cFp : ChainCuts (projOp m LF jtSeries) s (w + 1) a M)
    (cFm : ChainCuts (projOp m (antiT LF) jtSeries) s (w + 1) a M)
    (hSp : ∀ i ≤ M, ∀ (hwi : a + i * s + (w + 1) ≤ m + 1) (hw0 : a + (w + 1) ≤ m + 1),
      winSel (a + i * s) w hwi CF = winSel a w hw0 CF ∧
        winSel (a + i * s) w hwi IF = winSel a w hw0 IF)
    (hSm : ∀ i ≤ M, ∀ (hwi : a + i * s + (w + 1) ≤ m + 1) (hw0 : a + (w + 1) ≤ m + 1),
      winSel (a + i * s) w hwi (IF.map Fin.revPerm.toEmbedding) =
          winSel a w hw0 (IF.map Fin.revPerm.toEmbedding) ∧
        winSel (a + i * s) w hwi (CF.map Fin.revPerm.toEmbedding) =
          winSel a w hw0 (CF.map Fin.revPerm.toEmbedding))
    (eH : CH ≃ IH)
    (heH : ∀ c d : CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eH c : Fin (m + 1)) : ℕ) < ((eH d : Fin (m + 1)) : ℕ))
    (hwH : ∀ c : CH, ((c : Fin (m + 1)) : ℕ) ≤ ((eH c : Fin (m + 1)) : ℕ))
    (hcount : ∀ q : Lambda, Prime q →
      ((startsColor eH q).filter fun t => a ≤ t ∧ t < a + (w + 1)).card =
        ((startsColor eH q).filter fun t => a + M * s ≤ t ∧ t < a + M * s + (w + 1)).card)
    (hrank : Matrix.trace (blk (projOp m LH jtSeries) (a + M * s) (a + M * s) (w + 1)) =
      Matrix.trace (blk (projOp m LH jtSeries) a a (w + 1))) :
    ∀ i < M, ∀ (hw1 : a + i * s + (w + 1) ≤ m + 1) (hw2 : a + (i + 1) * s + (w + 1) ≤ m + 1),
      (winSel (a + (i + 1) * s) w hw2 CH = winSel (a + i * s) w hw1 CH ∧
        winSel (a + (i + 1) * s) w hw2 IH = winSel (a + i * s) w hw1 IH) ∧
      (winSel (a + (i + 1) * s) w hw2 (IH.map Fin.revPerm.toEmbedding) =
          winSel (a + i * s) w hw1 (IH.map Fin.revPerm.toEmbedding) ∧
        winSel (a + (i + 1) * s) w hw2 (CH.map Fin.revPerm.toEmbedding) =
          winSel (a + i * s) w hw1 (CH.map Fin.revPerm.toEmbedding)) := by
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨cHp, cHm⟩ := chainCuts_transfer hF hH h0F h0H hlastF hlastH hχ cFp cFm
  have hw0 : a + (w + 1) ≤ m + 1 := by nlinarith
  have hwi : ∀ i ≤ M, a + i * s + (w + 1) ≤ m + 1 := fun i hi => by
    have := Nat.mul_le_mul_right s hi
    omega
  -- the source blocks are stationary
  have stp : ∀ i ≤ M, blk (projOp m LF jtSeries) (a + i * s) (a + i * s) (w + 1) =
      blk (projOp m LF jtSeries) a a (w + 1) := fun i hi =>
    blk_projOpOf_congr_flags hF (hwi i hi) hw0
      (isCut_of_cutAt_jt hF h0F (cFp.2.1 i hi)) (isCut_of_cutAt_jt hF h0F (cFp.2.2 i hi))
      (isCut_of_cutAt_jt hF h0F (by simpa using cFp.2.1 0 (Nat.zero_le _)))
      (isCut_of_cutAt_jt hF h0F (by simpa using cFp.2.2 0 (Nat.zero_le _)))
      (hSp i hi (hwi i hi) hw0).1 (hSp i hi (hwi i hi) hw0).2 (unitU m LF jtSeries)
  have stm : ∀ i ≤ M, blk (projOp m (antiT LF) jtSeries) (a + i * s) (a + i * s) (w + 1) =
      blk (projOp m (antiT LF) jtSeries) a a (w + 1) := fun i hi =>
    blk_projOpOf_congr_flags hF' (hwi i hi) hw0
      (isCut_of_cutAt_jt hF' h0F' (cFm.2.1 i hi)) (isCut_of_cutAt_jt hF' h0F' (cFm.2.2 i hi))
      (isCut_of_cutAt_jt hF' h0F' (by simpa using cFm.2.1 0 (Nat.zero_le _)))
      (isCut_of_cutAt_jt hF' h0F' (by simpa using cFm.2.2 0 (Nat.zero_le _)))
      (hSm i hi (hwi i hi) hw0).1 (hSm i hi (hwi i hi) hw0).2 (unitU m (antiT LF) jtSeries)
  -- the end traces of the mate
  have hΔ := blk_trace_shift_eq_of_counts hH h0H hlastH eH heH hwH hw0 (hwi M le_rfl)
    (isCut_of_cutAt_jt hH h0H (by simpa using cHp.2.1 0 (Nat.zero_le _)))
    (isCut_of_cutAt_jt hH h0H (by simpa using cHp.2.2 0 (Nat.zero_le _)))
    (isCut_of_cutAt_jt hH h0H (cHp.2.1 M le_rfl)) (isCut_of_cutAt_jt hH h0H (cHp.2.2 M le_rfl))
    hcount hrank
  exact mate_flags_stationary hF hH h0F h0H hlastF hlastH hχ hs hsℓ hw cFp cFm stp stm
    (fun v hv => by simpa using hΔ v hv)

end SkewRestorationClock.Ribbon
