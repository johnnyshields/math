/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/DriverBoards.lean (border matching and window readout)
import SkewRestorationClock.Ribbon.DriverChain

/-!
# The driver data of two Schur-equal boards

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:stationary`) from `lem:paired`.

For a source board `F` and a mate board `H` over the same series, with the same terminal Schur
complement, the paired sum `P^+ + P^-` is common (`Ribbon.common_P_sum`).  If, on a chain of
windows, the cut hypotheses of `eq:edge` hold for the four readings, the source blocks are
stationary and the moving traces telescope, then the principal blocks of the mate readings carry
`Ribbon.DriverData` for the driver `z^v`, for every `v` with `v + s ≤ m` (positive `v`) or `s ≤ m`
(`v = 0`, any `s ≥ 1`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open PowerSeries Matrix SkewRestorationClock.Operators

variable {K : Type*} [Field K] {m : ℕ} {H : K⟦X⟧}

/-- The cut hypotheses of `eq:edge` at the edge from the window at `a` by `s`, and the two self
windows. -/
def ReadingCuts (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (u : K⟦X⟧) (s ℓ a : ℕ) : Prop :=
  EdgeCuts P u s ℓ a ∧ EdgeCuts P u 0 ℓ a ∧ EdgeCuts P u 0 ℓ (a + s)

/-- **`DriverData` of the mate for a positive driver `z^v`.** -/
theorem driverData_boards_pos
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m H) LF CF IF) (hH : IsPaddedInverse (mulMat m H) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hH0 : constantCoeff H ≠ 0)
    (hχ : coeff m (valueV m LF H) = coeff m (valueV m LH H))
    (hder : ∀ k, 1 ≤ k → k ≤ m → ∃ D : Derivation ℤ K K, serD D H = X ^ k)
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : Derivation ℤ K K, IsVariation D m H (X ^ k))
    {v s ℓ a M : ℕ} (hv : 1 ≤ v) (hsv : s + v ≤ m) (hw : a + M * s + ℓ ≤ m + 1)
    (cFp : ∀ i < M, ReadingCuts (projOp m LF H) ((X : K⟦X⟧) ^ v) s ℓ (a + i * s))
    (cFm : ∀ i < M, ReadingCuts (projOp m (antiT LF) H) ((X : K⟦X⟧) ^ v) s ℓ (a + i * s))
    (cHp : ∀ i < M, ReadingCuts (projOp m LH H) ((X : K⟦X⟧) ^ v) s ℓ (a + i * s))
    (cHm : ∀ i < M, ReadingCuts (projOp m (antiT LH) H) ((X : K⟦X⟧) ^ v) s ℓ (a + i * s))
    (stp : ∀ i ≤ M, blk (projOp m LF H) (a + i * s) (a + i * s) ℓ =
      blk (projOp m LF H) a a ℓ)
    (stm : ∀ i ≤ M, blk (projOp m (antiT LF) H) (a + i * s) (a + i * s) ℓ =
      blk (projOp m (antiT LF) H) a a ℓ)
    (htel : coeff s (drive (projOp m LH H) ((X : K⟦X⟧) ^ v) s) *
          (Matrix.trace (shiftMat ℓ v * blk (projOp m LH H) (a + M * s) (a + M * s) ℓ) -
            Matrix.trace (shiftMat ℓ v * blk (projOp m LH H) (a + 0 * s) (a + 0 * s) ℓ)) +
        coeff s (drive (projOp m (antiT LH) H) ((X : K⟦X⟧) ^ v) s) *
          (Matrix.trace (shiftMat ℓ v * blk (projOp m (antiT LH) H) (a + M * s) (a + M * s) ℓ) -
            Matrix.trace (shiftMat ℓ v * blk (projOp m (antiT LH) H) (a + 0 * s) (a + 0 * s) ℓ))
        = 0) :
    DriverData ℓ M (fun i => blk (projOp m LH H) (a + i * s) (a + i * s) ℓ)
      (fun i => blk (projOp m (antiT LH) H) (a + i * s) (a + i * s) ℓ) v := by
  obtain ⟨D1, hD1⟩ := hvar (s + v) (by omega) hsv
  obtain ⟨D0, hD0⟩ := hvar v hv (by omega)
  have e1 : (X : K⟦X⟧) ^ s * (X : K⟦X⟧) ^ v = X ^ (s + v) := (pow_add _ _ _).symm
  have e0 : (X : K⟦X⟧) ^ 0 * (X : K⟦X⟧) ^ v = X ^ v := by rw [pow_zero, one_mul]
  rw [← e1] at hD1
  rw [← e0] at hD0
  have hsum := common_P_sum hF hH h0F h0H hlastF hlastH hH0 hχ hder hvar
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  refine driverData_of_readings_pos (D1 := D1) (D0 := D0) hw
    (fun i hi => edgeReading_plus hF h0F hlastF hD1 hD0 (cFp i hi).1 (cFp i hi).2.1 (cFp i hi).2.2)
    (fun i hi => edgeReading_minus hF h0F hlastF hD1 hD0 (cFm i hi).1 (cFm i hi).2.1
      (cFm i hi).2.2)
    (fun i hi => edgeReading_plus hH h0H hlastH hD1 hD0 (cHp i hi).1 (cHp i hi).2.1 (cHp i hi).2.2)
    (fun i hi => edgeReading_minus hH h0H hlastH hD1 hD0 (cHm i hi).1 (cHm i hi).2.1
      (cHm i hi).2.2)
    hsum stp stm htel

/-- **`DriverData` of the mate for the constant driver `v = 0`.** -/
theorem driverData_boards_zero
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m H) LF CF IF) (hH : IsPaddedInverse (mulMat m H) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hH0 : constantCoeff H ≠ 0)
    (hχ : coeff m (valueV m LF H) = coeff m (valueV m LH H))
    (hder : ∀ k, 1 ≤ k → k ≤ m → ∃ D : Derivation ℤ K K, serD D H = X ^ k)
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : Derivation ℤ K K, IsVariation D m H (X ^ k))
    {s ℓ a M : ℕ} (hs : 1 ≤ s) (hsm : s ≤ m) (hw : a + M * s + ℓ ≤ m + 1)
    (cFp : ∀ i < M, ReadingCuts (projOp m LF H) (1 : K⟦X⟧) s ℓ (a + i * s))
    (cFm : ∀ i < M, ReadingCuts (projOp m (antiT LF) H) (1 : K⟦X⟧) s ℓ (a + i * s))
    (cHp : ∀ i < M, ReadingCuts (projOp m LH H) (1 : K⟦X⟧) s ℓ (a + i * s))
    (cHm : ∀ i < M, ReadingCuts (projOp m (antiT LH) H) (1 : K⟦X⟧) s ℓ (a + i * s))
    (stp : ∀ i ≤ M, blk (projOp m LF H) (a + i * s) (a + i * s) ℓ =
      blk (projOp m LF H) a a ℓ)
    (stm : ∀ i ≤ M, blk (projOp m (antiT LF) H) (a + i * s) (a + i * s) ℓ =
      blk (projOp m (antiT LF) H) a a ℓ)
    (htel : coeff s (drive (projOp m LH H) ((X : K⟦X⟧) ^ 0) s) *
          (Matrix.trace (shiftMat ℓ 0 * blk (projOp m LH H) (a + M * s) (a + M * s) ℓ) -
            Matrix.trace (shiftMat ℓ 0 * blk (projOp m LH H) (a + 0 * s) (a + 0 * s) ℓ)) +
        coeff s (drive (projOp m (antiT LH) H) ((X : K⟦X⟧) ^ 0) s) *
          (Matrix.trace (shiftMat ℓ 0 * blk (projOp m (antiT LH) H) (a + M * s) (a + M * s) ℓ) -
            Matrix.trace (shiftMat ℓ 0 * blk (projOp m (antiT LH) H) (a + 0 * s) (a + 0 * s) ℓ))
        = 0) :
    DriverData ℓ M (fun i => blk (projOp m LH H) (a + i * s) (a + i * s) ℓ)
      (fun i => blk (projOp m (antiT LH) H) (a + i * s) (a + i * s) ℓ) 0 := by
  obtain ⟨D1, hD1⟩ := hvar s hs hsm
  have e1 : (X : K⟦X⟧) ^ s * (1 : K⟦X⟧) = X ^ s := mul_one _
  rw [← e1] at hD1
  have hsum := common_P_sum hF hH h0F h0H hlastF hlastH hH0 hχ hder hvar
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  have rd : ∀ {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))} {i : ℕ},
      IsPaddedInverse (mulMat m H) L C I → 0 ∉ C → Fin.last m ∉ I →
      ReadingCuts (projOp m L H) (1 : K⟦X⟧) s ℓ (a + i * s) →
      EdgeReading0 D1 s ℓ (a + i * s) (projOp m L H) := fun hL h0 hl c =>
    ⟨motion_of_board hL h0 hl hD1, projOp_idem hL h0, c.1, c.2.1, c.2.2⟩
  refine driverData_of_readings_zero (D1 := D1) hw
    (fun i hi => rd hF h0F hlastF (cFp i hi)) (fun i hi => rd hF' h0F' hlF' (cFm i hi))
    (fun i hi => rd hH h0H hlastH (cHp i hi)) (fun i hi => rd hH' h0H' hlH' (cHm i hi))
    hsum stp stm htel

end SkewRestorationClock.Ribbon
