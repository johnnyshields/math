/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.Transfer.WholeTransfer

/-!
# The foil for the whole terminal transfer

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «The whole terminal transfer»
(`sec:periodic-exchange`, `sc:middle-transfer-foil`).

Span `33`, flags `X_A = (5,11,31,33)`, `Y_A = (0,2,10,28)` and `X_B = (5,13,31,33)`,
`Y_B = (0,2,12,28)`.  Both are connected normalized diagrams with common end flags and height one
at the cuts `9` and `23` (`foil_hyp`), the three proper diagonal blocks are `(h_3)`, `(h_1)`,
`(h_3)` on both with signed corner `-h_1 h_3²`, the middle minors agree, and the whole functions
differ: the letter `h_23` occurs in `s_A` only at the corner site `(33,10)`, with coefficient
`-h_3 (h_5 h_9 - h_3 h_11) ≠ 0`, and not at all in `s_B`.  By `schur_eq_iff_transfer_physical`
the transfers `ρ_A`, `ρ_B` therefore differ.  This is also the non-vacuity witness of the
hypotheses of `sc:middle-transfer`; two instances at `l = u = 0` (the one-cell diagram, with empty
proper matrix, and a two-row diagram) cover the boundary of the cut parameters.  Sorry-free.
-/

namespace SkewCoframeRigidity.Transfer

open SkewCofactorIndependence SkewCoframeRigidity.Coframe MvPolynomial

/-- The diagram `A` of the foil: full lists `X = (33,31,11,5)`, `Y = (28,10,2,0)`, written in
decreasing order. -/
def foilA : BetaDiagram 4 where
  row := ![33, 31, 11, 5]
  col := ![28, 10, 2, 0]
  row_strictAnti := by intro i j; revert i j; decide
  col_strictAnti := by intro i j; revert i j; decide
  row_nonempty := by decide

/-- The diagram `B` of the foil: full lists `X = (33,31,13,5)`, `Y = (28,12,2,0)`, written in
decreasing order. -/
def foilB : BetaDiagram 4 where
  row := ![33, 31, 13, 5]
  col := ![28, 12, 2, 0]
  row_strictAnti := by intro i j; revert i j; decide
  col_strictAnti := by intro i j; revert i j; decide
  row_nonempty := by decide

theorem foilA_connected : foilA.Connected := by unfold BetaDiagram.Connected; decide

theorem foilB_connected : foilB.Connected := by unfold BetaDiagram.Connected; decide

theorem foilA_normalized : foilA.Normalized := by unfold BetaDiagram.Normalized; decide

theorem foilB_normalized : foilB.Normalized := by unfold BetaDiagram.Normalized; decide

theorem foilA_span : span foilA = 33 := by
  simp [span, BetaDiagram.largestLabel, foilA]

theorem foilB_span : span foilB = 33 := by
  simp [span, BetaDiagram.largestLabel, foilB]

/-- The end flags of the two boards agree through `9` and strictly after `23`. -/
theorem foil_agree : FlagsAgree (9 : ℤ) 23 foilA foilB := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem foilA_height_9 : boundaryHeight foilA 9 = 1 := by decide

theorem foilA_height_23 : boundaryHeight foilA 23 = 1 := by decide

theorem foilB_height_9 : boundaryHeight foilB 9 = 1 := by decide

theorem foilB_height_23 : boundaryHeight foilB 23 = 1 := by decide

/-- The hypotheses of `sc:middle-transfer` hold for the foil, with `M = 33`, `l = 9`, `u = 23`. -/
theorem foil_hyp : TransferHyp 33 9 23 foilA foilB :=
  ⟨foilA_connected, foilB_connected, foilA_normalized, foilA_span,
    by norm_num, by norm_num, by exact_mod_cast foil_agree, foilA_height_9, foilA_height_23⟩

theorem foilA_rowBlock : rowBlock (9 : ℤ) 23 foilA = ![2, 1, 0] := by decide

theorem foilB_rowBlock : rowBlock (9 : ℤ) 23 foilB = ![2, 1, 0] := by decide

section Blocks

variable {L : Type*} [Field L] (h : ℕ → L)

/-- On the proper matrix of `A` the three diagonal blocks are `(h_3)`, `(h_1)`, `(h_3)`. -/
theorem foilA_blocks :
    (leftBlock (9 : ℤ) 23 h foilA).det = h 3 ∧ middleDet (9 : ℤ) 23 h foilA = h 1 ∧
      (rightBlock (9 : ℤ) 23 h foilA).det = h 3 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold leftBlock
    rw [det_cross_of_unique _ _ 0 2 (by decide) (by decide)]
    simp [properMatrixOf, foilA, letterOf]
  · unfold middleDet middleBlock
    rw [det_cross_of_unique _ _ 1 1 (by decide) (by decide)]
    simp [properMatrixOf, foilA, letterOf]
  · unfold rightBlock
    rw [det_cross_of_unique _ _ 2 0 (by decide) (by decide)]
    simp [properMatrixOf, foilA, letterOf]

/-- On the proper matrix of `B` the three diagonal blocks are `(h_3)`, `(h_1)`, `(h_3)`. -/
theorem foilB_blocks :
    (leftBlock (9 : ℤ) 23 h foilB).det = h 3 ∧ middleDet (9 : ℤ) 23 h foilB = h 1 ∧
      (rightBlock (9 : ℤ) 23 h foilB).det = h 3 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold leftBlock
    rw [det_cross_of_unique _ _ 0 2 (by decide) (by decide)]
    simp [properMatrixOf, foilB, letterOf]
  · unfold middleDet middleBlock
    rw [det_cross_of_unique _ _ 1 1 (by decide) (by decide)]
    simp [properMatrixOf, foilB, letterOf]
  · unfold rightBlock
    rw [det_cross_of_unique _ _ 2 0 (by decide) (by decide)]
    simp [properMatrixOf, foilB, letterOf]

/-- The signed proper corner of `A` is `-h_1 h_3²`. -/
theorem foilA_corner : cornerOf h foilA = -(h 1 * h 3 ^ 2) := by
  rw [cornerOf_eq_blocks (l := (9 : ℤ)) (u := 23) h foilA_normalized (by norm_num) (by norm_num)
    (by rw [show span foilA = 33 from foilA_span]; norm_num) (by exact_mod_cast foilA_height_9)
    (by exact_mod_cast foilA_height_23)]
  obtain ⟨a, b, c⟩ := foilA_blocks h
  rw [a, b, c]; ring

/-- The signed proper corner of `B` is `-h_1 h_3²`. -/
theorem foilB_corner : cornerOf h foilB = -(h 1 * h 3 ^ 2) := by
  rw [cornerOf_eq_blocks (l := (9 : ℤ)) (u := 23) h foilB_normalized (by norm_num) (by norm_num)
    (by rw [show span foilB = 33 from foilB_span]; norm_num) (by exact_mod_cast foilB_height_9)
    (by exact_mod_cast foilB_height_23)]
  obtain ⟨a, b, c⟩ := foilB_blocks h
  rw [a, b, c]; ring

/-- The middle minors of the foil are equal. -/
theorem foil_middleDet_eq : middleDet (9 : ℤ) 23 h foilA = middleDet (9 : ℤ) 23 h foilB := by
  rw [(foilA_blocks h).2.1, (foilB_blocks h).2.1]

end Blocks

section Functions

/-- The derivative of a complete generator in a positive variable. -/
theorem pderiv_complete (p : ℕ+) (z : ℤ) :
    pderiv p (complete z) = if z = (p : ℤ) then 1 else 0 := by
  have hp : (0 : ℤ) < p := by exact_mod_cast p.pos
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · simp [complete_of_neg hz, show z ≠ p by omega]
  · simp [show (0 : ℤ) ≠ p by omega]
  · obtain ⟨q, hq⟩ : ∃ q : ℕ+, (q : ℕ) = z.toNat := ⟨⟨z.toNat, by omega⟩, rfl⟩
    have e : complete z = X q := by
      rw [complete_of_pos hz]; congr 1; exact PNat.eq hq.symm
    rw [e, pderiv_X, Pi.single_apply]
    by_cases hzp : z = p
    · have : p = q := PNat.eq (by omega)
      simp [hzp, this]
    · have : p ≠ q := fun e => hzp (by subst e; omega)
      simp [hzp, Ne.symm this]

/-- The letter `h_23` occurs in `s_A` only at the corner site `(33,10)`; the coefficient is
`-h_3 (h_5 h_9 - h_3 h_11)`. -/
theorem foilA_pderiv : pderiv (23 : ℕ+) foilA.schur =
    -(complete 3 * (complete 9 * complete 5 - complete 11 * complete 3)) := by
  have e : pderiv (23 : ℕ+) foilA.schur =
      -(complete 3 * (complete 9 * complete 5 + -(complete 11 * complete 3))) := by
    unfold BetaDiagram.schur BetaDiagram.matrix
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Fin.succAbove, foilA, pderiv_complete]
  rw [e]; ring

/-- No row-column difference of `B` is `23`: `h_23` does not occur in `s_B`. -/
theorem foilB_pderiv : pderiv (23 : ℕ+) foilB.schur = 0 := by
  unfold BetaDiagram.schur BetaDiagram.matrix
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Fin.succAbove, foilB, pderiv_complete]

theorem eval_complete_pnat (f : ℕ+ → ℚ) (k : ℕ+) : eval f (complete ((k : ℕ) : ℤ)) = f k := by
  rw [complete_nat]; simp

/-- The coefficient of `h_23` in `s_A` is nonzero. -/
theorem foil_coeff_ne_zero :
    -(complete 3 * (complete 9 * complete 5 - complete 11 * complete 3)) ≠ (0 : CompleteRing) := by
  intro hz
  have := congrArg (eval fun k : ℕ+ => if (k : ℕ) = 11 then (0 : ℚ) else 1) hz
  have e3 := eval_complete_pnat (fun k : ℕ+ => if (k : ℕ) = 11 then (0 : ℚ) else 1) 3
  have e5 := eval_complete_pnat (fun k : ℕ+ => if (k : ℕ) = 11 then (0 : ℚ) else 1) 5
  have e9 := eval_complete_pnat (fun k : ℕ+ => if (k : ℕ) = 11 then (0 : ℚ) else 1) 9
  have e11 := eval_complete_pnat (fun k : ℕ+ => if (k : ℕ) = 11 then (0 : ℚ) else 1) 11
  norm_num at e3 e5 e9 e11
  simp only [map_neg, map_mul, map_sub, e3, e5, e9, e11, map_zero] at this
  norm_num at this

/-- **The whole functions of the foil differ.** -/
theorem foil_schur_ne : foilA.schur ≠ foilB.schur := by
  intro h
  have := congrArg (pderiv (23 : ℕ+)) h
  rw [foilA_pderiv, foilB_pderiv] at this
  exact foil_coeff_ne_zero this

/-- The terminal transfers of the foil differ, although the middle minors are equal. -/
theorem foil_transfer_ne :
    wholeTransfer (9 : ℤ) 23 physLetters foilA ≠ wholeTransfer (9 : ℤ) 23 physLetters foilB := by
  intro h
  apply foil_schur_ne
  have := (schur_eq_iff_transfer_physical foil_hyp).mpr ⟨foil_middleDet_eq physLetters, by
    exact_mod_cast h⟩
  exact this

end Functions

section Boundary

/-- The one-cell diagram, full lists `X = (1)`, `Y = (0)`: no proper rows or columns. -/
def cellDiagram : BetaDiagram 1 where
  row := ![1]
  col := ![0]
  row_strictAnti := by intro i j; revert i j; decide
  col_strictAnti := by intro i j; revert i j; decide
  row_nonempty := by decide

/-- Boundary instance `l = u = 0`, empty proper matrix: the hypotheses of `sc:middle-transfer`
hold for the cell and itself.  Non-vacuity witness with no consumer. -/
theorem cell_hyp : TransferHyp 1 0 0 cellDiagram cellDiagram :=
  TransferHyp.of_left_heights (by unfold BetaDiagram.Connected; decide)
    (by unfold BetaDiagram.Connected; decide) (by unfold BetaDiagram.Normalized; decide)
    (by simp [span, BetaDiagram.largestLabel, cellDiagram]) le_rfl (by norm_num)
    ⟨rfl, rfl, rfl, rfl⟩ (by decide) (by decide)

/-- The two-row diagram with full lists `X = (2,3)`, `Y = (0,1)`. -/
def twoRowDiagram : BetaDiagram 2 where
  row := ![3, 2]
  col := ![1, 0]
  row_strictAnti := by intro i j; revert i j; decide
  col_strictAnti := by intro i j; revert i j; decide
  row_nonempty := by decide

/-- Boundary instance `l = u = 0` with a nonempty proper matrix, which is then the whole right
block.  Non-vacuity witness with no consumer. -/
theorem twoRow_hyp : TransferHyp 3 0 0 twoRowDiagram twoRowDiagram :=
  TransferHyp.of_left_heights (by unfold BetaDiagram.Connected; decide)
    (by unfold BetaDiagram.Connected; decide) (by unfold BetaDiagram.Normalized; decide)
    (by simp [span, BetaDiagram.largestLabel, twoRowDiagram]) le_rfl (by norm_num)
    ⟨rfl, rfl, rfl, rfl⟩ (by decide) (by decide)

end Boundary

end SkewCoframeRigidity.Transfer
