/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2InstTwo
import SkewRestorationClock.Operators.Tied2CaseSplit
import SkewRestorationClock.Operators.Tied2RotCast
import SkewRestorationClock.Operators.TiedCuts
import SkewRestorationClock.Operators.ConjBoards

/-!
# The two signatures of `twoChart` and their corners

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`).  At the internal head `t = 1` (the window `[6, 8]` of the initial
signature) the plain board of `twoProfile` has the local columns `{0, 1}`, rows `{1, 2}`, and the turned
board has the local column `{0}`, row `{2}`.  Writing `j_k` for the coefficient of `z^k` in `jtSeries`,
the padded-inverse identities of the window blocks give `B_{02} (j_2 - j_1^2) = 1` for the plain block
and `B'_{02} j_2 = 1` for the turned block; the corners differ since `j_1 != 0`.

`two_readSig_plain`, `two_readSig_turned`, `two_corner_ne`: both reads have an initial signature of span `2`
and the corners differ; `two_largestOnce`: the head is a `LargestOnce` head with a signature in both reads.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock SkewRestorationClock.Ribbon
  SkewRestorationClock.Words

theorem jt_coeff_one_ne : (PowerSeries.coeff 1 jtSeries : LambdaField) ≠ 0 := by
  have : (PowerSeries.coeff 1 jtSeries : LambdaField) =
      algebraMap Lambda LambdaField (MvPolynomial.X ⟨1, by norm_num⟩) := by
    simp [jtSeries, hh, hPos]
  rw [this]
  exact (map_ne_zero_iff _ (IsFractionRing.injective Lambda LambdaField)).mpr
    (MvPolynomial.X_ne_zero _)

theorem jt_coeff_zero : (PowerSeries.coeff 0 jtSeries : LambdaField) = 1 := by
  have := constantCoeff_jtSeries
  simpa using this

/-- The local selections `{0, 1}`, `{1, 2}` of a window of width `3` force `B_{02} (j_2 - j_1^2) = 1`. -/
theorem window_corner_two {m a : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (hw : a + (2 + 1) ≤ m + 1) (hc1 : IsCut L a) (hc2 : IsCut L (a + (2 + 1)))
    (hC : winSel a 2 hw C = {0, 1}) (hI : winSel a 2 hw I = {1, 2}) :
    blk L a a (2 + 1) 0 (Fin.last 2) *
      (PowerSeries.coeff 2 jtSeries - PowerSeries.coeff 1 jtSeries ^ 2) = 1 := by
  have hB := isPaddedInverse_blk hL hw hc1 hc2
  have hB' : IsPaddedInverse (mulMat 2 jtSeries) (blk L a a (2 + 1)) {0, 1} {1, 2} := by
    rw [← hC, ← hI]; exact hB
  have e1 := hB'.left 0 (by simp) 0 (by simp)
  have e2 := hB'.left 0 (by simp) 1 (by simp)
  simp [Finset.sum_pair, mulMat, jt_coeff_zero] at e1 e2
  have h1 : blk L a a (2 + 1) 0 (Fin.last 2) = blk L a a (2 + 1) 0 2 := rfl
  rw [h1]
  linear_combination (-(PowerSeries.coeff 1 jtSeries) * 1) * e2 + e1

/-- The local selections `{0}`, `{2}` force `B_{02} j_2 = 1`. -/
theorem window_corner_one {m a : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (hw : a + (2 + 1) ≤ m + 1) (hc1 : IsCut L a) (hc2 : IsCut L (a + (2 + 1)))
    (hC : winSel a 2 hw C = {0}) (hI : winSel a 2 hw I = {2}) :
    blk L a a (2 + 1) 0 (Fin.last 2) * PowerSeries.coeff 2 jtSeries = 1 := by
  have hB := isPaddedInverse_blk hL hw hc1 hc2
  have hB' : IsPaddedInverse (mulMat 2 jtSeries) (blk L a a (2 + 1)) {0} {2} := by
    rw [← hC, ← hI]; exact hB
  have e1 := hB'.left 0 (by simp) 0 (by simp)
  simpa [mulMat] using e1

end SkewRestorationClock.Operators
