/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/RhoBoard.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.HeadMotion
import SkewRestorationClock.Operators.RhoMotion
import SkewRestorationClock.Operators.StarDuality

/-!
# The motion of `ρ` on the actual boards

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:transverse`, `eq:rho-motion`): "From the initial cut,
`∂_u ρ = ρ M_{u - (A^+ + A^-)u}` modulo `K ρ`."

`serD_unitU_through`: through degree `w` the logarithmic derivative of the gauge `U` of a proper
board is `-A u`, with `A` the initial block (the rows `≤ w` of `P` vanish beyond `w` by the cut at
`w + 1`).  `rho_motion_board`: for `W = H U^+ U^-` of a board and its reflection, `∂ ρ = ρ M_{u - A^+ u - A^- u}`
(the hypothesis `hρ` of `low_derivative`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries Matrix

theorem coeff_drive_act {m w : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (u : LambdaField⟦X⟧) (hw : w + 1 ≤ m + 1)
    (c0 : EdgeCuts (projOp m L jtSeries) u 0 (w + 1) 0) {n : ℕ} (hn : n ≤ w) :
    coeff n (drive (projOp m L jtSeries) u 0) =
      coeff n (act (blk (projOp m L jtSeries) 0 0 (w + 1)) u) := by
  have hZ0 := zmat_eq_act_blk (w := w) (projOp m L jtSeries) u (s := 0) (by omega)
    (fun i k h1 h2 h3 => c0.row i k (by omega) (by omega) (by omega))
  have := congrFun (congrFun hZ0 ⟨n, by omega⟩) 0
  simp only [Zmat, Matrix.of_apply, mulMat_apply, Fin.val_zero, zero_le, if_true, Nat.sub_zero,
    add_zero] at this
  exact this

theorem serD_unitU_through {m w : ℕ} {C I : Finset (Fin (m + 1))}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I) {D : DerL} {u : LambdaField⟦X⟧}
    (hD : IsVariation D m jtSeries u) (hw : w + 1 ≤ m + 1)
    (c0 : EdgeCuts (projOp m L jtSeries) u 0 (w + 1) 0) :
    ∀ n ≤ w, coeff n (serD D (unitU m L jtSeries)) =
      coeff n (unitU m L jtSeries *
        (-act (blk (projOp m L jtSeries) 0 0 (w + 1)) u)) := by
  intro n hn
  have hU : constantCoeff (unitU m L jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU L jtSeries (hL.row_eq_zero 0 h0)]; exact one_ne_zero
  have hq : serD D (unitU m L jtSeries) =
      unitU m L jtSeries * ((unitU m L jtSeries)⁻¹ * serD D (unitU m L jtSeries)) := by
    rw [← mul_assoc, PowerSeries.mul_inv_cancel _ hU, one_mul]
  rw [hq]
  refine coeff_mul_congr_right (N := n) (fun k hk => ?_) le_rfl
  have hdr : drive (projOp m L jtSeries) u 0 = projSeries m L jtSeries u := by
    simp [drive, projSeries]
  rw [coeff_log_unit D hL hlast hD (by omega : k ≤ m), map_neg, ← hdr,
    coeff_drive_act u hw c0 (by omega : k ≤ w)]

/-- **`hρ` on the actual boards.**  `W = H U^+ U^-` for the board and its reflection. -/
theorem rho_motion_board {m w : ℕ} {C I : Finset (Fin (m + 1))}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I) {D : DerL} {u : LambdaField⟦X⟧}
    (hD : IsVariation D m jtSeries u) (hw : w < m)
    (c0 : EdgeCuts (projOp m L jtSeries) u 0 (w + 1) 0)
    (c0' : EdgeCuts (projOp m (antiT L) jtSeries) u 0 (w + 1) 0) (j : Fin (w + 1)) :
    D (rhoRow w (jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries) j) =
      (rhoRow w (jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries) ᵥ*
        mulMat w (u - act (blk (projOp m L jtSeries) 0 0 (w + 1)) u -
          act (blk (projOp m (antiT L) jtSeries) 0 0 (w + 1)) u)) j := by
  obtain ⟨hL', h0', hlast'⟩ := board_antiT hL h0 hlast
  have := rho_motion D (w := w) (H := jtSeries) (Up := unitU m L jtSeries)
    (Um := unitU m (antiT L) jtSeries) (u := u)
    (gp := act (blk (projOp m L jtSeries) 0 0 (w + 1)) u)
    (gm := act (blk (projOp m (antiT L) jtSeries) 0 0 (w + 1)) u)
    (fun n hn => hD n (by omega))
    (fun n hn => by
      exact serD_unitU_through hL h0 hlast hD (by omega) c0 n hn)
    (fun n hn => by
      exact serD_unitU_through hL' h0' hlast' hD (by omega) c0' n hn) j
  rw [mul_assoc]
  exact this

end SkewRestorationClock.Operators
