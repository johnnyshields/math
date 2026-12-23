/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleRawAffine

/-!
# Local and central parts of a period block

Inside one period the local rows and columns lie in `[0, w]` and the central ones in `(w, p)`.  A
local row has a negative difference against every central column, so the period block is block
triangular and its determinant is the product of the local and the central determinants.
-/

namespace SkewRestorationBash

namespace PeriodBand

open Matrix

/-- The determinant of an appended board factors when the first rows vanish against the second
columns. -/
theorem det_rawMatrix_append {R : Type*} [CommRing R] (h : ℤ → R) {a₁ a₂ : ℕ}
    (r₁ c₁ : Fin a₁ → ℤ) (r₂ c₂ : Fin a₂ → ℤ)
    (hz : ∀ i j, h (r₁ i - c₂ j) = 0) :
    (rawMatrix h (Fin.append r₁ r₂) (Fin.append c₁ c₂)).det =
      (rawMatrix h r₁ c₁).det * (rawMatrix h r₂ c₂).det := by
  have hA : rawMatrix h (Fin.append r₁ r₂) (Fin.append c₁ c₂) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (rawMatrix h r₁ c₁) 0
          (Matrix.of fun (i : Fin a₂) (j : Fin a₁) => h (r₂ i - c₁ j)) (rawMatrix h r₂ c₂)) := by
    ext i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp [rawMatrix]
    · simp [rawMatrix, hz]
    · simp [rawMatrix]
    · simp [rawMatrix]
  rw [hA, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]

/-- A period block: local rows and columns in `[0, w]`, central ones above `w`.  Its determinant is
the local minor times the central minor. -/
theorem det_period_block {R : Type*} [CommRing R] (h : ℤ → R) (hneg : ∀ d < 0, h d = 0)
    {a₁ a₂ : ℕ} (w : ℤ) (r₁ c₁ : Fin a₁ → ℤ) (r₂ c₂ : Fin a₂ → ℤ)
    (hr₁ : ∀ i, r₁ i ≤ w) (hc₂ : ∀ j, w < c₂ j) :
    (rawMatrix h (Fin.append r₁ r₂) (Fin.append c₁ c₂)).det =
      (rawMatrix h r₁ c₁).det * (rawMatrix h r₂ c₂).det :=
  det_rawMatrix_append h r₁ c₁ r₂ c₂ fun i j => hneg _ (by have := hr₁ i; have := hc₂ j; omega)

end PeriodBand

end SkewRestorationBash
