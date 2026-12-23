/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/UniqueEndGauge.lean (adjoint of the principal block: blk_projOp_antiT_adj for the source-end action)
import SkewRestorationClock.Operators.UniqueEndWindow
import SkewRestorationClock.Operators.HeadsGauge

/-!
# The gauges of the heads of a board

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): "Undoing the gauges thus leaves their `d`-diagonal unchanged."

For the padded inverse `L` of the proper square of a board (`0 ∉ C`), `U = 1 - L H` and `V = H U`
have constant term `1` (`unitU_const`, `valueV_const`).  The window block of the projection
`P = M_{1/U} L M_V` of a board with cuts at the ends of a window is `M_{1/U} L_{head} M_V` with the
same series `1/U`, `V` for every window (`projOp_head`), so the heads of one reading share their
gauges, and `M_u`, `M_v` have unit diagonal (`gauge_inv_const`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries Matrix

variable {m : ℕ} {C I : Finset (Fin (m + 1))}

theorem unitU_const {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C) :
    constantCoeff (unitU m L jtSeries) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  unfold unitU
  rw [map_sub, PowerSeries.coeff_one, if_pos rfl]
  have h1 := coeff_ofVec_fin (L *ᵥ coeffVec m jtSeries) (0 : Fin (m + 1))
  have h2 : (((0 : Fin (m + 1)) : ℕ)) = 0 := rfl
  rw [h2] at h1
  rw [h1]
  have : (L *ᵥ coeffVec m jtSeries) 0 = 0 := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_zero fun j _ => by rw [hL.row_eq_zero 0 h0 j, zero_mul]
  simp [this]

theorem valueV_const {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C) :
    constantCoeff (valueV m L jtSeries) = 1 := by
  unfold valueV
  rw [map_mul, unitU_const hL h0, constantCoeff_jtSeries, one_mul]

theorem gauge_inv_const {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C) :
    constantCoeff (unitU m L jtSeries)⁻¹ = 1 := by
  rw [PowerSeries.constantCoeff_inv, unitU_const hL h0]; simp

/-- **The head of the projection is the gauged head with the common gauges of the board.** -/
theorem projOp_head {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C) {a w : ℕ}
    (hw : a + (w + 1) ≤ m + 1) (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1))) :
    blk (projOp m L jtSeries) a a (w + 1) =
      mulMat w (unitU m L jtSeries)⁻¹ * (HeadBoard.ofWindow he hweak hL hw hc1 hc2).L *
        mulMat w (valueV m L jtSeries) := by
  have := (head_gauged hL hw hc1 hc2 (unitU m L jtSeries) (unitU m L jtSeries)
    (fun _ _ => rfl) (by rw [unitU_const hL h0]; exact one_ne_zero)).1
  exact this

end SkewRestorationClock.Operators
