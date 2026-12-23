-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/LeftRecordUnique.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/LeftRecordUnique.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/LeftRecordUnique.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.ReturnedChart
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The left record is determined by any row relation

Formalizes the reading step of `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, equation
`ph:row-value`: the closed value of the row record `T = L_β` is obtained by exhibiting the native
row relation that `H G' = P'` produces and identifying it with `L`.  That identification is the
uniqueness of the solution of `L D = ℋ_{s - C₀}`.

* `leftRecord_eq_of_relation`: if `g` satisfies `∑_b g_b ℋ_{B₀ b - C₀ c} = ℋ_{s - C₀ c}` for every
  column `c` and the fixed block is invertible, then `leftRecord = g`.
* `coeff_leftRecord_eq_of_relation`: the coefficientwise form, the shape consumed by `RowValue`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

variable {K : Type*} [CommRing K] {k : ℕ}

/-- **Uniqueness of the left record.**  Any row `g` of power series solving the column equations
`g D = ℋ_{s - C₀}` is the left record, when `det D` is a unit. -/
theorem leftRecord_eq_of_relation (h : ℤ → K) (r : ℕ) (s : ℤ) (B₀ C₀ : Fin k → ℤ)
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (g : Fin k → PowerSeries K)
    (hg : ∀ c, ∑ b, g b * respSeries h r (B₀ b - C₀ c) = respSeries h r (s - C₀ c)) :
    leftRecord h r s B₀ C₀ = g := by
  have e : (fun c => respSeries h r (s - C₀ c)) = Matrix.vecMul g (fixedBlock h r B₀ C₀) := by
    funext c
    rw [← hg c, Matrix.vecMul, dotProduct]
    rfl
  unfold leftRecord
  rw [e, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hD, Matrix.vecMul_one]

/-- The coefficientwise form: if a coefficient family `g n b` solves the column equations at every
order, the coefficient of `L_b` at order `n` is `g n b`. -/
theorem coeff_leftRecord_eq_of_relation (h : ℤ → K) (r : ℕ) (s : ℤ) (B₀ C₀ : Fin k → ℤ)
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (g : Fin k → PowerSeries K)
    (hg : ∀ c, ∑ b, g b * respSeries h r (B₀ b - C₀ c) = respSeries h r (s - C₀ c))
    (n : ℕ) (b : Fin k) :
    PowerSeries.coeff n (leftRecord h r s B₀ C₀ b) = PowerSeries.coeff n (g b) := by
  rw [leftRecord_eq_of_relation h r s B₀ C₀ hD g hg]

end SkewRibbonRecognition.Comparison
