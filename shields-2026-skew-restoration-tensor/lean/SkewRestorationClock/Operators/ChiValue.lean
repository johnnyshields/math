/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/ChiValue.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.ChiPole
import SkewRestorationClock.Operators.CornerBridge
import SkewRestorationClock.Operators.WindowProfile

/-!
# The terminal Schur complement of a profile depends on its Schur function

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`): "the intrinsic product depends only on the common monic".

`chi_value`: for a profile `P` of any number of rows, `[z^m] V = s_P / ∂_{h_m} s_P` with `m` the span
(`chi_eq_schur_div_pderiv` for at least two rows; for one row both sides are `h_m`).
`chi_eq_of_schur_eq`: profiles of the same span with equal Schur functions have equal `χ`, with the
second proper inverse transported along the span equality.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries Matrix HahnSeries

theorem chi_value {n : ℕ} (P : Profile n) (hw0 : 0 < Prof.span P) :
    coeff (Prof.span P) (valueV (Prof.span P) (Prof.properPaddedInverse P) jtSeries) =
      algebraMap Lambda LambdaField P.schur /
        algebraMap Lambda LambdaField (MvPolynomial.pderiv (⟨Prof.span P, hw0⟩ : ℕ+) P.schur) := by
  cases n with
  | succ m => exact chi_eq_schur_div_pderiv P ⟨Prof.span P, hw0⟩ (Prof.span_cells (P := P)).symm
  | zero =>
    have h0 : P.zeta 0 = 0 := P.zeta_last
    have h1 : P.xi 0 = P.r 0 := by have := P.xi_sub_zeta 0; omega
    have hpos := P.r_pos 0
    have hsch : P.schur = MvPolynomial.X (Nat.toPNat (P.r 0) hpos) := by
      rw [schur_eq_det_jtMatrix, Matrix.det_fin_one]
      simp only [jtMatrix, Matrix.of_apply, h0, h1, sub_zero]
      exact hh_pnat (Nat.toPNat (P.r 0) hpos)
    have hL := Prof.isPaddedInverse_properPaddedInverse P
    have hzero : ∀ c i, Prof.properPaddedInverse P c i = 0 := by
      intro c i
      refine hL.row_eq_zero c ?_ i
      simp
    have hM : mulMat (Prof.span P) jtSeries (Fin.last (Prof.span P)) 0 =
        algebraMap Lambda LambdaField (MvPolynomial.X (Prof.topLetter P)) := by
      rw [mulMat_jtSeries_apply]
      have : (((Fin.last (Prof.span P) : Fin (Prof.span P + 1)) : ℕ) -
          ((0 : Fin (Prof.span P + 1)) : ℕ) : ℤ) = (((Prof.topLetter P : ℕ+) : ℕ) : ℤ) := by
        simp [Prof.topLetter]
      rw [this, hh_natCast, hPos_pnat]
    have hchi : borderChi (mulMat (Prof.span P) jtSeries) (Prof.properPaddedInverse P) 0
        (Fin.last (Prof.span P)) = mulMat (Prof.span P) jtSeries (Fin.last (Prof.span P)) 0 := by
      unfold borderChi
      simp [hzero, Matrix.mulVec, dotProduct]
    have hr : Nat.toPNat (P.r 0) hpos = Prof.topLetter P := by
      apply PNat.eq
      show P.r 0 = Prof.span P
      simp only [Prof.span, h1, Int.toNat_natCast]
    rw [← borderChi_eq_coeff, hchi, hM, hsch, hr]
    have hd : MvPolynomial.pderiv (Prof.topLetter P)
        (MvPolynomial.X (Prof.topLetter P) : Lambda) = 1 := MvPolynomial.pderiv_X_self _
    change _ = _ / algebraMap Lambda LambdaField (MvPolynomial.pderiv (Prof.topLetter P)
      (MvPolynomial.X (Prof.topLetter P)))
    rw [hd, map_one, div_one]

theorem chi_value_window {n : ℕ} (P : Profile n) {w : ℕ} (hs : Prof.span P = w) (hw0 : 0 < w) :
    coeff w (valueV w (hs ▸ Prof.properPaddedInverse P) jtSeries) =
      algebraMap Lambda LambdaField P.schur /
        algebraMap Lambda LambdaField (MvPolynomial.pderiv (⟨w, hw0⟩ : ℕ+) P.schur) := by
  subst hs
  exact chi_value P hw0

theorem chi_eq_of_schur_eq {n n' : ℕ} (P : Profile n) (P' : Profile n') {w : ℕ}
    (hs : Prof.span P = w) (hs' : Prof.span P' = w) (hS : P.schur = P'.schur) (hw0 : 0 < w) :
    coeff w (valueV w (hs ▸ Prof.properPaddedInverse P) jtSeries) =
      coeff w (valueV w (hs' ▸ Prof.properPaddedInverse P') jtSeries) := by
  rw [chi_value_window P hs hw0, chi_value_window P' hs' hw0, hS]

end SkewRestorationClock.Operators
