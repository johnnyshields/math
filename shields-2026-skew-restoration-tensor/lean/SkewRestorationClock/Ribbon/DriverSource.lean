/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/DriverSource.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.SortedPairing

/-!
# The driver data of the mate from the cuts of the source

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:stationary`) from `lem:paired`: the cuts of `eq:edge` hold in
the two source readings, and transfer to the two mate readings (`cutTransfer_jt`).

* `chainCuts_transfer`: a chain of cuts present in both source readings is present in both mate
  readings.
* `driverData_of_source_cuts_pos`, `driverData_of_source_cuts_zero`: `DriverData` of the mate
  boards from the cuts of the source readings, stationary source blocks and `htel`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open PowerSeries Matrix SkewRestorationClock.Operators

variable {m : ℕ}

/-- **A chain of cuts of the source transfers to the mate.** -/
theorem chainCuts_transfer {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries)) {s ℓ a M : ℕ}
    (cFp : ChainCuts (projOp m LF jtSeries) s ℓ a M)
    (cFm : ChainCuts (projOp m (antiT LF) jtSeries) s ℓ a M) :
    ChainCuts (projOp m LH jtSeries) s ℓ a M ∧
      ChainCuts (projOp m (antiT LH) jtSeries) s ℓ a M := by
  have t : ∀ i : ℕ, CutAt (projOp m LF jtSeries) i → CutAt (projOp m (antiT LF) jtSeries) i →
      CutAt (projOp m LH jtSeries) i ∧ CutAt (projOp m (antiT LH) jtSeries) i :=
    fun i => cutTransfer_jt hF hH h0F h0H hlastF hlastH hχ i
  refine ⟨⟨(t _ cFp.1 cFm.1).1, fun i hi => (t _ (cFp.2.1 i hi) (cFm.2.1 i hi)).1,
      fun i hi => (t _ (cFp.2.2 i hi) (cFm.2.2 i hi)).1⟩,
    ⟨(t _ cFp.1 cFm.1).2, fun i hi => (t _ (cFp.2.1 i hi) (cFm.2.1 i hi)).2,
      fun i hi => (t _ (cFp.2.2 i hi) (cFm.2.2 i hi)).2⟩⟩

/-- **`DriverData` of the mate for a positive driver from the cuts of the source.** -/
theorem driverData_of_source_cuts_pos
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    {v s ℓ a M : ℕ} (hv : 1 ≤ v) (hsv : s + v ≤ m) (hw : a + M * s + ℓ ≤ m + 1)
    (cFp : ChainCuts (projOp m LF jtSeries) s ℓ a M)
    (cFm : ChainCuts (projOp m (antiT LF) jtSeries) s ℓ a M)
    (stp : ∀ i ≤ M, blk (projOp m LF jtSeries) (a + i * s) (a + i * s) ℓ =
      blk (projOp m LF jtSeries) a a ℓ)
    (stm : ∀ i ≤ M, blk (projOp m (antiT LF) jtSeries) (a + i * s) (a + i * s) ℓ =
      blk (projOp m (antiT LF) jtSeries) a a ℓ)
    (htel : coeff s (drive (projOp m LH jtSeries) ((X : LambdaField⟦X⟧) ^ v) s) *
          (Matrix.trace (shiftMat ℓ v * blk (projOp m LH jtSeries) (a + M * s) (a + M * s) ℓ) -
            Matrix.trace (shiftMat ℓ v * blk (projOp m LH jtSeries) (a + 0 * s) (a + 0 * s) ℓ)) +
        coeff s (drive (projOp m (antiT LH) jtSeries) ((X : LambdaField⟦X⟧) ^ v) s) *
          (Matrix.trace (shiftMat ℓ v *
              blk (projOp m (antiT LH) jtSeries) (a + M * s) (a + M * s) ℓ) -
            Matrix.trace (shiftMat ℓ v *
              blk (projOp m (antiT LH) jtSeries) (a + 0 * s) (a + 0 * s) ℓ)) = 0) :
    DriverData ℓ M (fun i => blk (projOp m LH jtSeries) (a + i * s) (a + i * s) ℓ)
      (fun i => blk (projOp m (antiT LH) jtSeries) (a + i * s) (a + i * s) ℓ) v := by
  obtain ⟨cHp, cHm⟩ := chainCuts_transfer hF hH h0F h0H hlastF hlastH hχ cFp cFm
  exact driverData_of_cuts_pos hF hH h0F h0H hlastF hlastH
    (by rw [constantCoeff_jtSeries]; exact one_ne_zero) hχ (exists_letter_derivation m)
    (exists_variation m) hv hsv hw cFp cFm cHp cHm stp stm htel

/-- **`DriverData` of the mate for the constant driver from the cuts of the source.** -/
theorem driverData_of_source_cuts_zero
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    {s ℓ a M : ℕ} (hs : 1 ≤ s) (hsm : s ≤ m) (hw : a + M * s + ℓ ≤ m + 1)
    (cFp : ChainCuts (projOp m LF jtSeries) s ℓ a M)
    (cFm : ChainCuts (projOp m (antiT LF) jtSeries) s ℓ a M)
    (stp : ∀ i ≤ M, blk (projOp m LF jtSeries) (a + i * s) (a + i * s) ℓ =
      blk (projOp m LF jtSeries) a a ℓ)
    (stm : ∀ i ≤ M, blk (projOp m (antiT LF) jtSeries) (a + i * s) (a + i * s) ℓ =
      blk (projOp m (antiT LF) jtSeries) a a ℓ)
    (htel : coeff s (drive (projOp m LH jtSeries) ((X : LambdaField⟦X⟧) ^ 0) s) *
          (Matrix.trace (shiftMat ℓ 0 * blk (projOp m LH jtSeries) (a + M * s) (a + M * s) ℓ) -
            Matrix.trace (shiftMat ℓ 0 * blk (projOp m LH jtSeries) (a + 0 * s) (a + 0 * s) ℓ)) +
        coeff s (drive (projOp m (antiT LH) jtSeries) ((X : LambdaField⟦X⟧) ^ 0) s) *
          (Matrix.trace (shiftMat ℓ 0 *
              blk (projOp m (antiT LH) jtSeries) (a + M * s) (a + M * s) ℓ) -
            Matrix.trace (shiftMat ℓ 0 *
              blk (projOp m (antiT LH) jtSeries) (a + 0 * s) (a + 0 * s) ℓ)) = 0) :
    DriverData ℓ M (fun i => blk (projOp m LH jtSeries) (a + i * s) (a + i * s) ℓ)
      (fun i => blk (projOp m (antiT LH) jtSeries) (a + i * s) (a + i * s) ℓ) 0 := by
  obtain ⟨cHp, cHm⟩ := chainCuts_transfer hF hH h0F h0H hlastF hlastH hχ cFp cFm
  exact driverData_of_cuts_zero hF hH h0F h0H hlastF hlastH
    (by rw [constantCoeff_jtSeries]; exact one_ne_zero) hχ (exists_letter_derivation m)
    (exists_variation m) hs hsm hw cFp cFm cHp cHm stp stm htel

end SkewRestorationClock.Ribbon
