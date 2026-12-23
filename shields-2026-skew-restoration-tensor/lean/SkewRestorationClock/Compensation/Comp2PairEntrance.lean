/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairEntrance.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2PairInd

/-!
# The paired sum does not see the deviation

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`eq:head-split`, and the entering edge of `lem:last-column`).

* `headSplit_pair_sum`: for the data of `eq:head-split` the paired sum `B_i^+ + B_i^-` is
  `A + A^* + (λ_i^+ + λ_i^-) E_0`; the deviation `X_i` has cancelled.
* `headSplit_pair_sum_deviation_free`: two head splits with the same reference and the same corner
  sums have the same paired sum whatever their deviations.  Applying any additive map to both sides
  (a derivation of the field of letters acting on the entries, in particular) does not bring `X_i` back.
* `pairedSumAt_map`: the paired-sum identity of the source and the mate (`PairedSumAt`) holds after
  applying any additive map to the entries of the blocks.

The entrance `X_i U_u x = 0` on `R_0` is a statement about `X_i` alone, so it cannot be a consequence of
the paired-sum identity or of its derivatives along the letters: it needs the derivative of each reading
separately (the strip derivative of the log ratios).  That is the content of `EdgePairMod` and
`EnteringEdgeEntrance`.

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Grid

/-- The paired sum of a head split has no deviation. -/
theorem headSplit_pair_sum {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧} {M : ℕ}
    (S : HeadSplit w W M) (i : ℕ) :
    S.Bp i + S.Bm i =
      S.A + adj (gram w W) S.A + (S.lamP i + S.lamM i) • E0 w W := by
  rw [S.plus i, S.minus i, add_smul]
  abel

/-- Two head splits with the same reference and the same corner sums have the same paired sum,
whatever their deviations. -/
theorem headSplit_pair_sum_deviation_free {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧} {M : ℕ}
    (S S' : HeadSplit w W M) (hA : S.A = S'.A) (i : ℕ)
    (hl : S.lamP i + S.lamM i = S'.lamP i + S'.lamM i) :
    S.Bp i + S.Bm i = S'.Bp i + S'.Bm i := by
  rw [headSplit_pair_sum S i, headSplit_pair_sum S' i, hA, hl]

/-- The paired-sum identity of the source and the mate survives any additive map on the entries. -/
theorem pairedSumAt_map {M₁ M₂ : ℕ} {L₁ : Matrix (Fin (M₁ + 1)) (Fin (M₁ + 1)) LambdaField}
    {L₂ : Matrix (Fin (M₂ + 1)) (Fin (M₂ + 1)) LambdaField} {p w j : ℕ}
    (h : PairedSumAt L₁ L₂ p w j) (f : LambdaField →+ LambdaField) :
    (Operators.blk (projOp M₂ L₂ jtSeries) (j * p) (j * p) (w + 1)).map f +
        (Operators.blk (projOp M₂ (antiT L₂) jtSeries) (j * p) (j * p) (w + 1)).map f =
      (Operators.blk (projOp M₁ L₁ jtSeries) (j * p) (j * p) (w + 1)).map f +
        (Operators.blk (projOp M₁ (antiT L₁) jtSeries) (j * p) (j * p) (w + 1)).map f := by
  ext a b
  have := congrArg (fun A => f (A a b)) h
  simpa [Matrix.map_apply, map_add] using this

end SkewRestorationClock.Compensation
