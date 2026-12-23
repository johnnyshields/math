/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.OneOneSplice.TwoCap

/-!
# A concrete instance of the hypotheses of two-cap rigidity

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Two caps at a literal `11`-splice»
(`sc:11-splice`, `sc:11-two-cap`).  The board `B` with full lists `(3,2)/(1,0)` has span `a = 3`
and one proper row.  The caps `K₁` with `X = (4,5,6)`, `Y = (3,4)` (terminal `6`, two cap columns)
and `K₂` with `X = (4,5)`, `Y = (3)` (terminal `5`) are literal right `11`-caps at `3` with
`6 > 5 > 3`.  Their splices with `B` are connected normalized diagrams whose functions are
evaluated, and every hypothesis of `two_cap_rigidity` is met.  Sorry-free.

Every declaration of this file is a non-vacuity witness for `two_cap_rigidity` or a
counter-witness showing one cap is not enough (`one_cap_not_enough`); none has a consumer.
-/

namespace SkewCoframeRigidity.OneOneSplice

open SkewCofactorIndependence SkewCoframeRigidity

/-- The board with full lists `X = (3, 2)`, `Y = (1, 0)`. -/
def exB : BetaDiagram 2 where
  row := ![3, 2]
  col := ![1, 0]
  row_strictAnti := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all
  col_strictAnti := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all
  row_nonempty := by intro i; fin_cases i <;> simp

theorem exB_row_zero : exB.row 0 = (3 : ℕ) := rfl

theorem exB_norm : IsNorm exB := rfl

theorem exB_connected : exB.Connected :=
  ⟨by omega, fun i hi => by
    have : i = 0 := Fin.ext (by omega)
    subst this
    simp [exB]⟩

/-- The literal right `11`-cap at `3` with `X = (4, 5)`, `Y = (3)`: `T_K = (h_1)`. -/
def exK2 : RightCap 3 1 where
  row := ![5, 4]
  col := ![3]
  row_strictAnti := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all
  col_strictAnti := by intro i j h; fin_cases i; fin_cases j; simp_all
  row_gt := by intro i; fin_cases i <;> simp
  col_ge := by intro j; fin_cases j; simp
  nonsingular := by
    refine betaBoard_det_ne_zero _ _ ?_ ?_ ?_
    · intro i j h; fin_cases i; fin_cases j; simp_all
    · intro i j h; fin_cases i; fin_cases j; simp_all
    · intro i; fin_cases i; simp

/-- The literal right `11`-cap at `3` with `X = (4, 5, 6)`, `Y = (3, 4)`:
`T_K = [[h_1, h_2], [h_0, h_1]]`. -/
def exK1 : RightCap 3 2 where
  row := ![6, 5, 4]
  col := ![4, 3]
  row_strictAnti := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all
  col_strictAnti := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all
  row_gt := by intro i; fin_cases i <;> simp
  col_ge := by intro j; fin_cases j <;> simp
  nonsingular := by
    refine betaBoard_det_ne_zero _ _ ?_ ?_ ?_
    · intro i j h; fin_cases i <;> fin_cases j <;> simp_all
    · intro i j h; fin_cases i <;> fin_cases j <;> simp_all
    · intro i; fin_cases i <;> simp

/-- The terminals satisfy `m₁ > m₂`. -/
theorem ex_terminal_lt : exK2.terminal < exK1.terminal := by decide

open MvPolynomial BetaDiagram in
/-- The splice `K₂ ⋆ B` has the function `h₂² h₃ - 2 h₁ h₂ h₄ + h₁² h₅`. -/
theorem exSplice2_schur :
    (splice exK2 exB exB_row_zero).schur =
      X 2 * X 2 * X 3 - 2 * X 1 * X 2 * X 4 + X 1 * X 1 * X 5 := by
  unfold schur matrix
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, splice, spliceRow, spliceCol]
  simp [complete_of_pos, exK2, exB]
  ring

open MvPolynomial BetaDiagram in
/-- The splice `K₁ ⋆ B` has the function
`-h₁³h₆ + 2h₁²h₂h₅ + h₁²h₃h₄ - 2h₁h₂²h₄ - h₁h₂h₃² + h₁h₂h₆ - h₁h₃h₅ + h₂³h₃ - h₂²h₅ + h₂h₃h₄`. -/
theorem exSplice1_schur :
    (splice exK1 exB exB_row_zero).schur =
      -(X 1 * X 1 * X 1 * X 6) + 2 * X 1 * X 1 * X 2 * X 5 + X 1 * X 1 * X 3 * X 4 -
        2 * X 1 * X 2 * X 2 * X 4 - X 1 * X 2 * X 3 * X 3 + X 1 * X 2 * X 6 -
        X 1 * X 3 * X 5 + X 2 * X 2 * X 2 * X 3 - X 2 * X 2 * X 5 + X 2 * X 3 * X 4 := by
  unfold schur matrix
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.det_succ_row_zero, Matrix.det_unique,
    Matrix.of_apply, splice, spliceRow, spliceCol]
  simp [complete_of_pos, exK1, exB, Fin.succAbove, Fin.lt_def]
  ring

/-- Every hypothesis of `two_cap_rigidity` holds for `B = B'` and the caps `K₁, K₂`. -/
theorem ex_two_cap : exB = exB :=
  eq_of_heq (two_cap_rigidity exK1 exK2 (by decide) exB_row_zero exB_row_zero exB_connected
    rfl rfl).2

/-! ### One cap is not enough -/

/-- The board with full lists `X = (5, 4, 2)`, `Y = (4, 1, 0)`. -/
def exBa : BetaDiagram 3 where
  row := ![5, 4, 2]
  col := ![4, 1, 0]
  row_strictAnti := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all
  col_strictAnti := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all
  row_nonempty := by intro i; fin_cases i <;> simp

/-- The board with full lists `X = (5, 3, 2)`, `Y = (3, 1, 0)`. -/
def exBb : BetaDiagram 3 where
  row := ![5, 3, 2]
  col := ![3, 1, 0]
  row_strictAnti := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all
  col_strictAnti := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all
  row_nonempty := by intro i; fin_cases i <;> simp

/-- The literal right `11`-cap at `5` with `X = (6, 7)`, `Y = (5)`, `T_K = (h_1)`. -/
def exKw : RightCap 5 1 where
  row := ![7, 6]
  col := ![5]
  row_strictAnti := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all
  col_strictAnti := by intro i j h; fin_cases i; fin_cases j; simp_all
  row_gt := by intro i; fin_cases i <;> simp
  col_ge := by intro j; fin_cases j; simp
  nonsingular := by
    refine betaBoard_det_ne_zero _ _ ?_ ?_ ?_
    · intro i j h; fin_cases i; fin_cases j; simp_all
    · intro i j h; fin_cases i; fin_cases j; simp_all
    · intro i; fin_cases i; simp

theorem exBa_row_zero : exBa.row 0 = (5 : ℕ) := rfl
theorem exBb_row_zero : exBb.row 0 = (5 : ℕ) := rfl
theorem exBa_norm : IsNorm exBa := rfl
theorem exBb_norm : IsNorm exBb := rfl

theorem exBa_connected : exBa.Connected :=
  ⟨by omega, fun i hi => by
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> simp [exBa]⟩

theorem exBb_connected : exBb.Connected :=
  ⟨by omega, fun i hi => by
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> simp [exBb]⟩

open MvPolynomial BetaDiagram in
/-- The two boards have the same proper determinant `h₁`. -/
theorem exB_cornerPolynomial : exBa.cornerPolynomial = exBb.cornerPolynomial := by
  unfold cornerPolynomial cornerBoard betaBoard
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp [complete_of_pos, exBa, exBb]

/-- The two boards are different. -/
theorem exBa_ne_exBb : exBa ≠ exBb := by
  intro h
  have := congrArg (fun D : BetaDiagram 3 => D.row 1) h
  simp [exBa, exBb] at this

open MvPolynomial BetaDiagram in
/-- The splice `K ⋆ B_a` has the function
`h₁²h₃h₄ - h₁²h₇ - h₁h₂²h₄ - h₁h₂h₃² + 2h₁h₂h₆ + h₂³h₃ - h₂²h₅`. -/
theorem exSpliceWa_schur :
    (splice exKw exBa exBa_row_zero).schur =
      X 1 * X 1 * X 3 * X 4 - X 1 * X 1 * X 7 - X 1 * X 2 * X 2 * X 4 - X 1 * X 2 * X 3 * X 3 +
        2 * X 1 * X 2 * X 6 + X 2 * X 2 * X 2 * X 3 - X 2 * X 2 * X 5 := by
  unfold schur matrix
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.det_succ_row_zero, Matrix.det_unique,
    Matrix.of_apply, splice, spliceRow, spliceCol]
  simp [complete_of_pos, exKw, exBa, Fin.succAbove, Fin.lt_def]
  ring

open MvPolynomial BetaDiagram in
/-- The splice `K ⋆ B_b` has the same function. -/
theorem exSpliceWb_schur :
    (splice exKw exBb exBb_row_zero).schur =
      X 1 * X 1 * X 3 * X 4 - X 1 * X 1 * X 7 - X 1 * X 2 * X 2 * X 4 - X 1 * X 2 * X 3 * X 3 +
        2 * X 1 * X 2 * X 6 + X 2 * X 2 * X 2 * X 3 - X 2 * X 2 * X 5 := by
  unfold schur matrix
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.det_succ_row_zero, Matrix.det_unique,
    Matrix.of_apply, splice, spliceRow, spliceCol]
  simp [complete_of_pos, exKw, exBb, Fin.succAbove, Fin.lt_def]
  ring

/-- **One literal `11`-cap does not suffice**: two different connected normalized boards of the
same span, row count and proper determinant have the same splice function with the same cap
`K` (terminal `7 = a + 2`), although the boards differ.  `two_cap_rigidity` needs a second
cap. -/
theorem one_cap_not_enough :
    (splice exKw exBa exBa_row_zero).schur = (splice exKw exBb exBb_row_zero).schur ∧
      exBa ≠ exBb ∧ exBa.cornerPolynomial = exBb.cornerPolynomial :=
  ⟨exSpliceWa_schur.trans exSpliceWb_schur.symm, exBa_ne_exBb, exB_cornerPolynomial⟩

end SkewCoframeRigidity.OneOneSplice
