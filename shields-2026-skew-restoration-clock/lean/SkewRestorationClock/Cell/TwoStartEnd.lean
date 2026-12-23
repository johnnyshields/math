/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.TwoStartHeads
import SkewRestorationClock.Cell.CellBlocksTwo

/-!
# The end heads of the two-starts pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:cell-blocks`, `lem:two-starts`).

`tsE`: the end heads at `tsA` (`A_± = [[0, 0], [0, 1]]`, `T_± = [[1, 0], [h_1, 0]]`), with the
reflection `T^σ = (A^{-σ})^*` (`tsAdj`) and the paired end equality (`tsE`, `paired`).
`edV_row_one`: an edge expression whose three heads have second row `(0, 1)` has second
coordinate zero.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Cell Matrix
  PowerSeries

theorem tsW_coeffs : coeff 0 tsW = 1 ∧ coeff 1 tsW = -coeff 1 jtSeries :=
  have hs1 : (tsG1 : ℕ) + 1 < Prof.span tsA + 1 := by
    change 3 + 1 < Prof.span tsA + 1; rw [tsA_span]; norm_num
  have hs2 : (tsG1 : ℕ) + 3 + 1 < Prof.span tsA + 1 := by
    change 3 + 3 + 1 < Prof.span tsA + 1; rw [tsA_span]; norm_num
  (tsA_facts1 hs1 hs2).2.2.2.2

/-- The initial head. -/
noncomputable abbrev tsN0 : Matrix (Fin 2) (Fin 2) LambdaField := !![0, 0; 0, 1]

/-- The head at `g + 3`. -/
noncomputable abbrev tsNp : Matrix (Fin 2) (Fin 2) LambdaField := !![1, 0; coeff 1 jtSeries, 0]

theorem tsGram : gram 1 tsW = !![-coeff 1 jtSeries, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Operators.gram, tsW_coeffs.1, tsW_coeffs.2]

theorem tsAdj : adj (gram 1 tsW) tsN0 = tsNp := by
  have hinv : (!![-coeff 1 jtSeries, 1; 1, 0] : Matrix (Fin 2) (Fin 2) LambdaField)⁻¹ =
      !![0, 1; 1, coeff 1 jtSeries] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have ht : tsN0.transpose = tsN0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [tsN0]
  unfold adj
  rw [tsGram, hinv, ht]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tsN0, tsNp, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The end heads at `tsA`.** -/
noncomputable def tsE : EndHeads LambdaField 1 tsW where
  A _ := tsN0
  T _ := tsNp
  turn _ := tsAdj.symm
  paired x hx := by
    have hx' : -coeff 1 jtSeries * x 0 + x 1 = 0 := by
      have := hx
      simp [rhoRow, dotProduct, Fin.sum_univ_two, tsW_coeffs.1, tsW_coeffs.2] at this
      linear_combination this
    refine ⟨((tsN0 - tsNp + (tsN0 - tsNp)) *ᵥ x) 0, ?_⟩
    funext i
    fin_cases i
    · simp [e0, tsN0, tsNp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, e0, tsN0, tsNp]
      linear_combination 2 * hx'

theorem rm_two (a b : Fin 2 → LambdaField) :
    rm a b = ![a 0 * b 0, a 0 * b 1 + a 1 * b 0] := by
  rw [rm_eq_coeffVec]
  funext i
  fin_cases i
  · simp [coeffVec, PowerSeries.coeff_mul]
  · simp [coeffVec, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]

/-- **An edge expression whose three heads have second row `(0, 1)` has second coordinate zero.** -/
theorem edV_row_one {B' B B1 : Matrix (Fin 2) (Fin 2) LambdaField}
    (h' : B' 1 = ![0, 1]) (h : B 1 = ![0, 1]) (h1 : B1 1 = ![0, 1]) (u x : Fin 2 → LambdaField) :
    edV B' B B1 u x 1 = 0 := by
  have r' : ∀ v, (B' *ᵥ v) 1 = v 1 := fun v => by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h']
  have r : ∀ v, (B *ᵥ v) 1 = v 1 := fun v => by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h]
  have r1 : ∀ v, (B1 *ᵥ v) 1 = v 1 := fun v => by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h1]
  unfold edV
  simp only [Pi.add_apply, Pi.sub_apply, r', rm_two, r, r1]
  simp
  ring

end SkewRestorationClock.Strip
