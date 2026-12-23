/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsExitAlgebra

/-!
# The first-grid boundary equation (`rs:weighted-first-row`)

Let `B = M_{gc}` be the product multiplier of the two cap gauges, `ρ = e_wᵗ B` its last row, and `D_0`
a matrix with `ψ D_0 = -D_0` for the weighted reflection `ψ`.  Then for every test vector `v`,
\[ ρ (M_v D_0 + M_{D_0 v}) = 0, \]
so a terminal first defect `X_1 = u ρ` satisfies the full first-edge equation `X_1 (T D_0 + Ω) = 0`
for every tangent, `T = M_v`, `Ω = M_{D_0 v}`.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

variable {w : ℕ}

/-- The last row of the lower Toeplitz multiplier by a vector is that vector reversed. -/
theorem lastRow_connMat (v : Fin (w + 1) → CohField) (k : Fin (w + 1)) :
    ((Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField) ᵥ* connMat v) k = v k.rev := by
  rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single (Fin.last w)]
  · simp only [Pi.single_eq_same, one_mul, connMat]
    rw [Shields.toeplitzLower_apply]
    have hk : k.val ≤ w := Nat.lt_succ_iff.mp k.isLt
    rw [ite_eq_left (by simp only [Fin.val_last]; omega)]
    simp only [columnCoefficients, Fin.val_last]
    rw [dite_eq_left (by omega)]
    congr 1
    exact Fin.ext (by simp only [Fin.val_rev]; omega)
  · intro b _ hb
    simp [hb]
  · simp

/-- The reflection of the reversed test vector. -/
theorem lastRow_tau (v : Fin (w + 1) → CohField) (D0 : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :
    (((Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField) ᵥ* connMat v) ᵥ* ordinaryCapTurn D0) =
      ((Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField) ᵥ* connMat (D0 *ᵥ v)) := by
  funext k
  rw [show ((Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField) ᵥ* connMat v) = fun j => v j.rev from
    funext (lastRow_connMat v), lastRow_connMat]
  simp only [Matrix.vecMul, dotProduct, ordinaryCapTurn, Matrix.submatrix_apply,
    Matrix.transpose_apply, Matrix.mulVec]
  rw [← Equiv.sum_comp (Fin.revPerm : Fin (w + 1) ≃ Fin (w + 1))]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.revPerm_apply, Fin.rev_rev]
  ring

/-- **The first-grid boundary equation.** -/
theorem weighted_first_row (g h : (PowerSeries CohField)ˣ)
    (D0 : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hΨ : ordinaryCapFrameTurn g h D0 = -D0) (v : Fin (w + 1) → CohField) :
    ((Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField) ᵥ*
        powerSeriesToeplitz w (↑(h * g) : PowerSeries CohField)) ᵥ*
      (connMat v * D0 + connMat (D0 *ᵥ v)) = 0 := by
  set e : Fin (w + 1) → CohField := Pi.single (Fin.last w) 1 with he
  set B : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField := powerSeriesToeplitz w (↑(h * g) : PowerSeries CohField)
    with hB
  have hBBi : B * powerSeriesToeplitz w (↑(h * g)⁻¹ : PowerSeries CohField) = 1 := by
    rw [hB, ← map_mul, Units.mul_inv, map_one]
  have hτ : ordinaryCapTurn D0 * B = -(B * D0) := by
    have h1 : powerSeriesToeplitz w (↑(h * g)⁻¹ : PowerSeries CohField) * ordinaryCapTurn D0 * B = -D0 := hΨ
    calc ordinaryCapTurn D0 * B = (B * powerSeriesToeplitz w (↑(h * g)⁻¹ : PowerSeries CohField)) *
          ordinaryCapTurn D0 * B := by rw [hBBi, Matrix.one_mul]
      _ = B * (powerSeriesToeplitz w (↑(h * g)⁻¹ : PowerSeries CohField) * ordinaryCapTurn D0 * B) := by
          simp only [Matrix.mul_assoc]
      _ = -(B * D0) := by rw [h1, Matrix.mul_neg]
  have hcomm : ∀ u : Fin (w + 1) → CohField, B * connMat u = connMat u * B := fun u => by
    rw [hB, connMat_eq_toeplitz, ← map_mul, ← map_mul, mul_comm]
  have step : (e ᵥ* B) ᵥ* (connMat v * D0) = -((e ᵥ* B) ᵥ* connMat (D0 *ᵥ v)) := by
    calc (e ᵥ* B) ᵥ* (connMat v * D0)
        = e ᵥ* (B * (connMat v * D0)) := by rw [Matrix.vecMul_vecMul]
      _ = e ᵥ* (connMat v * (B * D0)) := by rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc]
      _ = (e ᵥ* connMat v) ᵥ* (B * D0) := by rw [Matrix.vecMul_vecMul]
      _ = -((e ᵥ* connMat v) ᵥ* (ordinaryCapTurn D0 * B)) := by
          rw [show B * D0 = -(ordinaryCapTurn D0 * B) by rw [hτ, neg_neg], Matrix.vecMul_neg]
      _ = -(((e ᵥ* connMat v) ᵥ* ordinaryCapTurn D0) ᵥ* B) := by
          rw [← Matrix.vecMul_vecMul (e ᵥ* connMat v) (ordinaryCapTurn D0) B]
      _ = -((e ᵥ* connMat (D0 *ᵥ v)) ᵥ* B) := by rw [he, lastRow_tau]
      _ = -(e ᵥ* (connMat (D0 *ᵥ v) * B)) := by rw [Matrix.vecMul_vecMul]
      _ = -(e ᵥ* (B * connMat (D0 *ᵥ v))) := by rw [hcomm]
      _ = -((e ᵥ* B) ᵥ* connMat (D0 *ᵥ v)) := by rw [Matrix.vecMul_vecMul]
  rw [Matrix.vecMul_add, step]
  simp

/-- A terminal first defect `X_1 = u ρ` satisfies the full first-edge equation for every tangent. -/
theorem first_defect_edge (g h : (PowerSeries CohField)ˣ)
    (D0 : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hΨ : ordinaryCapFrameTurn g h D0 = -D0) (u v : Fin (w + 1) → CohField) :
    Matrix.vecMulVec u ((Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField) ᵥ*
        powerSeriesToeplitz w (↑(h * g) : PowerSeries CohField)) *
      (connMat v * D0 + connMat (D0 *ᵥ v)) = 0 := by
  ext i j
  have h1 := congrFun (weighted_first_row g h D0 hΨ v) j
  rw [Matrix.vecMul, dotProduct] at h1
  rw [Matrix.mul_apply, Matrix.zero_apply]
  simp only [Matrix.vecMulVec_apply]
  calc ∑ x, u i * ((Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField) ᵥ*
        powerSeriesToeplitz w (↑(h * g) : PowerSeries CohField)) x *
          (connMat v * D0 + connMat (D0 *ᵥ v)) x j
      = u i * ∑ x, ((Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField) ᵥ*
        powerSeriesToeplitz w (↑(h * g) : PowerSeries CohField)) x *
          (connMat v * D0 + connMat (D0 *ᵥ v)) x j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    _ = 0 := by rw [h1]; simp

end SkewRestorationBash
