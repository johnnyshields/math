/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2InitialSums.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Ribbon.Paired
import SkewRestorationClock.Operators.Edge
import SkewRestorationClock.Operators.Diagram
import SkewRestorationClock.Ribbon.Letters

/-!
# The initial sums are common to the two originals

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`eq:two-frames`): "The initial and terminal sums are common on the two originals."

For two boards `LF`, `LH` of `M_𝓗` (the source and the mate) with the same terminal Schur complement
(`hχ`), `Ribbon.common_P_sum` gives `P^+ + P^-` common; the principal blocks at any window are the
blocks of the sums, so the sums of the two heads of the plus and minus readings agree
(`head_sums_common`; at the window `0` these are the initial heads `I + J = I' + J'`).  The terminal
sums are the adjoints of the initial sums.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon

theorem blk_add_apply {K : Type*} [Field K] {m : ℕ} (X Y : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (a a' ℓ : ℕ) : Operators.blk (X + Y) a a' ℓ = Operators.blk X a a' ℓ + Operators.blk Y a a' ℓ := by
  ext i j
  simp only [Operators.blk, Matrix.of_apply, Matrix.add_apply, Operators.ext]
  split_ifs <;> simp

/-- **The sums of the heads of the two readings are common to two boards with equal terminal Schur
complement.** -/
theorem head_sums_common {m : ℕ} {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hder : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerOn LambdaField,
      serD D jtSeries = X ^ k)
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerOn LambdaField,
      IsVariation D m jtSeries (X ^ k))
    (a ℓ : ℕ) :
    Operators.blk (projOp m LF jtSeries) a a ℓ + Operators.blk (projOp m (antiT LF) jtSeries) a a ℓ =
      Operators.blk (projOp m LH jtSeries) a a ℓ +
        Operators.blk (projOp m (antiT LH) jtSeries) a a ℓ := by
  have h := common_P_sum hF hH h0F h0H hlastF hlastH (by rw [constantCoeff_jtSeries]; exact one_ne_zero) hχ hder hvar
  rw [← blk_add_apply, ← blk_add_apply, h]

end SkewRestorationClock.Compensation
