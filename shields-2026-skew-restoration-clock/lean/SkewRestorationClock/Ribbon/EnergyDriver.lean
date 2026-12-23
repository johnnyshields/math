/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Ribbon.DriverChain
import SkewRestorationClock.Domino.OrderedMotion2

/-!
# Energy with an arbitrary local driver

For `eq:energy` in «Ribbon outers and stationary private intervals», only the positive-order
part of the local driver is used in the self variations. The full driver is used on the edge
and in the trace pairing. Idempotence cancels the omitted constant self terms.
-/

namespace SkewRestorationClock.Ribbon

open PowerSeries Matrix SkewRestorationClock.Operators

variable {m : ℕ}

private noncomputable def positivePart (u : LambdaField⟦X⟧) : LambdaField⟦X⟧ :=
  u - C (constantCoeff u)

private theorem tmat_positivePart (u : LambdaField⟦X⟧) (ℓ : ℕ) :
    Tmat u ℓ = Tmat (positivePart u) ℓ + constantCoeff u • 1 := by
  ext i j
  by_cases hij : j ≤ i
  · simp only [Tmat, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, show (j : ℕ) ≤ i from hij, ite_true, positivePart, map_sub]
    by_cases h : i = j
    · subst j; simp [coeff_zero_eq_constantCoeff_apply]
    · have h' : (i : ℕ) - j ≠ 0 := by
        have hj : j < i := lt_of_le_of_ne hij (Ne.symm h)
        exact Nat.sub_ne_zero_of_lt (show (j : ℕ) < i from hj)
      simp [h, coeff_C, h']
  · have hn' : i ≠ j := fun h => hij h.ge
    simp [Tmat, hij, hn']

private theorem self_trace (P : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (u : LambdaField⟦X⟧) (ℓ a : ℕ) (hP : P * P = P)
    (hcut : EdgeCuts P u 0 ℓ a) (hw : a + ℓ ≤ m + 1) :
    Matrix.trace (Tmat u ℓ * blk (motionExpr P u 0) a a ℓ) =
      Matrix.trace (Tmat u ℓ * blk (motionExpr P (positivePart u) 0) a a ℓ) := by
  have hcut' : EdgeCuts P (positivePart u) 0 ℓ a := ⟨by simp, hcut.col, hcut.row⟩
  have e := edge_block P u hcut (by omega : a + 0 + ℓ ≤ m + 1)
  have e' := edge_block P (positivePart u) hcut' (by omega : a + 0 + ℓ ≤ m + 1)
  simp only [add_zero] at e e'
  have hcomm (v : LambdaField⟦X⟧) : Tmat u ℓ * Zmat P v 0 ℓ = Zmat P v 0 ℓ * Tmat u ℓ := by
    cases ℓ with
    | zero => exact Subsingleton.elim _ _
    | succ k => rw [zmat_eq_mulMat, tmat_eq_mulMat]; exact (mulMat_comm _ _).symm
  let B := blk P a a ℓ
  have hB : B * B = B := blk_idem P u ℓ a hP hcut hw
  have htr (Z A : Matrix (Fin ℓ) (Fin ℓ) LambdaField)
      (hZ : Tmat u ℓ * Z = Z * Tmat u ℓ) :
      (Tmat u ℓ * (A + Z * B - B * Z)).trace = (Tmat u ℓ * A).trace := by
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add]
    have : (Tmat u ℓ * (B * Z)).trace = (Tmat u ℓ * (Z * B)).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← hZ, Matrix.mul_assoc]
    rw [this, add_sub_cancel_right]
  unfold motionExpr
  rw [e, e']
  change (Tmat u ℓ * (B * Tmat u ℓ * (1 - B) + Zmat P u 0 ℓ * B - B * Zmat P u 0 ℓ)).trace = _
  rw [htr _ _ (hcomm u), htr _ _ (hcomm (positivePart u))]
  conv_lhs => enter [1, 2, 1, 2]; rw [tmat_positivePart]
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.add_mul, Matrix.smul_mul,
    Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, hB, Matrix.mul_one, sub_self,
    smul_zero, add_zero]

/-- Common energy for an arbitrary series on pairs of idempotent board readings with common sum.
The cuts are the ones for the edge and the two self windows. -/
theorem energy_sum_common_arbitrary {u : LambdaField⟦X⟧} {s ℓ a : ℕ} (hs : 0 < s)
    (hw : a + s + ℓ ≤ m + 1) {P Q R S : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hsum : P + Q = R + S)
    (hL : ∀ V ∈ [P, Q, R, S], ∃ (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
        (C I : Finset (Fin (m + 1))),
      V = projOp m L jtSeries ∧ IsPaddedInverse (mulMat m jtSeries) L C I ∧
        0 ∉ C ∧ Fin.last m ∉ I)
    (hcut : ∀ V ∈ [P, Q, R, S], EdgeCuts V u s ℓ a ∧ EdgeCuts V u 0 ℓ a ∧
      EdgeCuts V u 0 ℓ (a + s)) :
    let E := fun V => energyExpr (Tmat u ℓ) (blk V a a ℓ) (blk V (a + s) (a + s) ℓ)
      (Zmat V u s ℓ)
    E P + E Q = E R + E S := by
  obtain ⟨D₁, hD₁⟩ := Domino.exists_variation_series m ((X : LambdaField⟦X⟧) ^ s * u) (by
    rw [map_mul, map_pow, constantCoeff_X, zero_pow hs.ne', zero_mul])
  obtain ⟨D₀, hD₀⟩ := Domino.exists_variation_series m (positivePart u) (by simp [positivePart])
  have hD₀' : IsVariation D₀ m jtSeries ((X : LambdaField⟦X⟧) ^ 0 * positivePart u) := by
    simpa using hD₀
  have hex (V) (hV : V ∈ [P, Q, R, S]) :
      energyExpr (Tmat u ℓ) (blk V a a ℓ) (blk V (a + s) (a + s) ℓ) (Zmat V u s ℓ) =
        2 * (Tmat u ℓ * blk (matD D₁ V) (a + s) a ℓ).trace -
          (Tmat u ℓ * blk (matD D₀ V) a a ℓ).trace -
          (Tmat u ℓ * blk (matD D₀ V) (a + s) (a + s) ℓ).trace := by
    obtain ⟨hc, hc0, hc1⟩ := hcut V hV
    obtain ⟨L, C, I, rfl, hLI, h0, hlast⟩ := hL V hV
    rw [energyExpr_eq_traces _ u s ℓ a hc hc0 hc1 hw,
      self_trace _ u ℓ a (projOp_idem hLI h0) hc0 (by omega),
      self_trace _ u ℓ (a + s) (projOp_idem hLI h0) hc1 (by omega)]
    rw [show matD D₁ (projOp m L jtSeries) = motionExpr (projOp m L jtSeries) u s from
      motion_of_board hLI h0 hlast hD₁,
      show matD D₀ (projOp m L jtSeries) = motionExpr (projOp m L jtSeries) (positivePart u) 0 from
        motion_of_board hLI h0 hlast hD₀']
  dsimp only
  rw [hex P (by simp), hex Q (by simp), hex R (by simp), hex S (by simp)]
  have hD (D : DerOn LambdaField) (x y : ℕ) :
      (Tmat u ℓ * blk (matD D P) x y ℓ).trace + (Tmat u ℓ * blk (matD D Q) x y ℓ).trace =
        (Tmat u ℓ * blk (matD D R) x y ℓ).trace + (Tmat u ℓ * blk (matD D S) x y ℓ).trace := by
    rw [← Matrix.trace_add, ← Matrix.trace_add, ← Matrix.mul_add, ← Matrix.mul_add,
      ← blk_add, ← blk_add, ← matD_add, ← matD_add, hsum]
  linear_combination 2 * hD D₁ (a + s) a - hD D₀ a a - hD D₀ (a + s) (a + s)

end SkewRestorationClock.Ribbon
