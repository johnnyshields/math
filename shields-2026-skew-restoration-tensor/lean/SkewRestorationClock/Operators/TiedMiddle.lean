/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/TiedMiddle.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Ribbon.PrivateStationary

/-!
# The middle interval of `lem:tied`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "the middle is stationary from 0 to `M` ... The first and last middle
determinants and ranks agree.  Apply `lem:stationary` with the whole driver to this subinterval."

For the windows `a + i s`, `0 ≤ i ≤ M`, of length `w' + 1` (the middle `[d + 1, w - d - 1]` of the heads
is `a = d + 1`, `s = p`, `w' = w - 2 d - 2`), `mate_flags_stationary` gives equal selections at
consecutive windows from the cuts of the source (`ChainCuts`), the stationarity of the source middle
blocks (`stp`, `stm`: the paper's "the middle is stationary from 0 to `M`") and the equality of the end
traces of the mate (`hΔ`: the end determinants and ranks).  `tied_middle_flags` chains them: the
selection of the window `i` equals that of the window `0`, in both readings.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix PowerSeries SkewRestorationClock.Ribbon

theorem winSel_congr_pos {m a a' w : ℕ} (h : a = a') (h1 : a + (w + 1) ≤ m + 1)
    (h2 : a' + (w + 1) ≤ m + 1) (S : Finset (Fin (m + 1))) :
    winSel a w h1 S = winSel a' w h2 S := by
  subst h; rfl

/-- **The mate's middle windows have the selection of the first window at every head.** -/
theorem tied_middle_flags {m : ℕ} {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    {s w a M : ℕ} (hs : 1 ≤ s) (hsℓ : s + (w + 1) ≤ m + 1) (hw : a + M * s + (w + 1) ≤ m + 1)
    (cFp : ChainCuts (projOp m LF jtSeries) s (w + 1) a M)
    (cFm : ChainCuts (projOp m (antiT LF) jtSeries) s (w + 1) a M)
    (stp : ∀ i ≤ M, blk (projOp m LF jtSeries) (a + i * s) (a + i * s) (w + 1) =
      blk (projOp m LF jtSeries) a a (w + 1))
    (stm : ∀ i ≤ M, blk (projOp m (antiT LF) jtSeries) (a + i * s) (a + i * s) (w + 1) =
      blk (projOp m (antiT LF) jtSeries) a a (w + 1))
    (hΔ : ∀ v, v < w + 1 →
      Matrix.trace (shiftMat (w + 1) v *
          blk (projOp m LH jtSeries) (a + M * s) (a + M * s) (w + 1)) =
        Matrix.trace (shiftMat (w + 1) v *
          blk (projOp m LH jtSeries) (a + 0 * s) (a + 0 * s) (w + 1))) :
    ∀ i ≤ M, ∀ (hwi : a + i * s + (w + 1) ≤ m + 1) (hw0 : a + (w + 1) ≤ m + 1),
      (winSel (a + i * s) w hwi CH = winSel a w hw0 CH ∧
        winSel (a + i * s) w hwi IH = winSel a w hw0 IH) ∧
      (winSel (a + i * s) w hwi (IH.map Fin.revPerm.toEmbedding) =
          winSel a w hw0 (IH.map Fin.revPerm.toEmbedding) ∧
        winSel (a + i * s) w hwi (CH.map Fin.revPerm.toEmbedding) =
          winSel a w hw0 (CH.map Fin.revPerm.toEmbedding)) := by
  have key := mate_flags_stationary hF hH h0F h0H hlastF hlastH hχ hs hsℓ hw cFp cFm stp stm hΔ
  intro i
  induction i with
  | zero =>
    intro _ hwi hw0
    have e : a + 0 * s = a := by simp
    refine ⟨⟨winSel_congr_pos e _ _ _, winSel_congr_pos e _ _ _⟩,
      ⟨winSel_congr_pos e _ _ _, winSel_congr_pos e _ _ _⟩⟩
  | succ i ih =>
    intro hi hwi hw0
    have hwi' : a + i * s + (w + 1) ≤ m + 1 := by
      have : i * s ≤ (i + 1) * s := Nat.mul_le_mul_right s (Nat.le_succ i)
      omega
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := key i (by omega) hwi' hwi
    obtain ⟨⟨g1, g2⟩, ⟨g3, g4⟩⟩ := ih (by omega) hwi' hw0
    exact ⟨⟨h1.trans g1, h2.trans g2⟩, ⟨h3.trans g3, h4.trans g4⟩⟩

end SkewRestorationClock.Operators
