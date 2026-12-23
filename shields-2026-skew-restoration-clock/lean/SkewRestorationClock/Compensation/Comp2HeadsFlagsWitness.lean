/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.HeadsFlags

/-!
# An instance of the flag transfer `heads_eq_of_pv_eq`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`): "Undo their common invertible gauges.  The two membership tests
(`eq:flags`) remain valid on the regular squares, so their integer flags agree."

`heads_eq_of_pv_eq` takes two gauged heads `Gl L Gr`, `Gl L' Gr` of padded inverses of one regular
square `M`, gauges with regular inverses, and equal pole values.  The instance: `K = F = ℚ`,
`ι = HahnSeries.C` (every element is regular with pole value itself), the square
`M = [[1, 0], [1, 1]]` with the padded inverse for the selection `({0}, {1})` (`L[0, 1] = 1`), and
the nontrivial gauges `Gl = [[1, 0], [2, 1]]`, `Gr = [[1, 3], [0, 1]]` with their inverses.  All
hypotheses are discharged, so the transfer is not vacuous; the conclusion is `C = C'`, `I = I'`
and equal heads.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries

private def M2 : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 1, 1]
private def L2 : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]
private def Gl2 : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 2, 1]
private def Gl2' : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; -2, 1]
private def Gr2 : Matrix (Fin 2) (Fin 2) ℚ := !![1, 3; 0, 1]
private def Gr2' : Matrix (Fin 2) (Fin 2) ℚ := !![1, -3; 0, 1]

private theorem L2_padded :
    IsPaddedInverse M2 L2 ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc i
    have : c = 1 := by fin_cases c <;> simp_all
    subst this; fin_cases i <;> simp [L2]
  · intro c i hi
    have : i = 0 := by fin_cases i <;> simp_all
    subst this; fin_cases c <;> simp [L2]
  · intro c hc c' hc'
    simp at hc hc'
    subst hc; subst hc'
    simp [L2, M2]
  · intro i hi i' hi'
    simp at hi hi'
    subst hi; subst hi'
    simp [L2, M2]

private theorem regMat (A : Matrix (Fin 2) (Fin 2) ℚ) :
    RegMat (HahnSeries.C : ℚ →+* LaurentSeries ℚ) A := fun i j =>
  ⟨PowerSeries.C (A i j), by simp⟩

/-- **The flag transfer at an instance**: nontrivial gauges, a genuine padded inverse, every
hypothesis of `heads_eq_of_pv_eq` discharged. -/
theorem heads_eq_of_pv_eq_instance :
    ({0} : Finset (Fin 2)) = {0} ∧ ({1} : Finset (Fin 2)) = {1} ∧
      Gl2 * L2 * Gr2 = Gl2 * L2 * Gr2 := by
  have hGl : Gl2' * Gl2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Gl2, Gl2', Matrix.mul_apply, Fin.sum_univ_two]
  have hGr : Gr2 * Gr2' = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Gr2, Gr2', Matrix.mul_apply, Fin.sum_univ_two]
  exact heads_eq_of_pv_eq (ι := (HahnSeries.C : ℚ →+* LaurentSeries ℚ)) L2_padded L2_padded hGl hGr
    (regMat _) (regMat _) (regMat _) (regMat _) (regMat _) (regMat _) (regMat _) rfl

end SkewRestorationClock.Operators
