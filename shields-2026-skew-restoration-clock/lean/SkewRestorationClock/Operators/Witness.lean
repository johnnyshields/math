/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Motion

/-!
# A smallest instance of the operator hypotheses

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, `eq:flags`, `eq:motion`).

The hypotheses of the operator results (a padded inverse with `0 ∉ C` and `m ∉ I`, and a
variation in the proper degrees) are satisfiable.  For `m = 2` and `H` with constant term `1`, the
selection `I = {1}`, `C = {1}` is a one-by-one square with row `m = 2` and column `0` absent; its
padded inverse is the matrix unit at `(1, 1)`.  The variation is the zero derivation
of `ℚ` with `f = 0`; a nonzero derivation needs a differential field, which this library does not
package.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix Finset

/-- The matrix unit `E₁₁` is the padded inverse of the selection `I = C = {1}` of `M_H`, `m = 2`,
for `H` with constant term `1`. -/
theorem isPaddedInverse_witness {K : Type*} [Field K] {H : K⟦X⟧} (hH : constantCoeff H = 1) :
    IsPaddedInverse (mulMat 2 H) (Matrix.single (1 : Fin 3) (1 : Fin 3) (1 : K)) {1} {1} where
  row_eq_zero c hc i := by
    have : c ≠ 1 := by simpa using hc
    simp [this.symm]
  col_eq_zero c i hi := by
    have : i ≠ 1 := by simpa using hi
    simp [this.symm]
  left c hc c' hc' := by
    simp only [Finset.mem_singleton] at hc hc'
    subst hc; subst hc'
    simp [mulMat_apply, hH]
  right i hi i' hi' := by
    simp only [Finset.mem_singleton] at hi hi'
    subst hi; subst hi'
    simp [mulMat_apply, hH]

theorem witness_zero_notMem : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide

theorem witness_last_notMem : Fin.last 2 ∉ ({1} : Finset (Fin 3)) := by decide

/-- The zero variation of `ℚ` with `f = 0` satisfies `IsVariation`, so the hypotheses of
`partial_proj` hold. -/
theorem isVariation_zero (m : ℕ) (H : ℚ⟦X⟧) :
    IsVariation (0 : Derivation ℤ ℚ ℚ) m H 0 := by
  intro n _
  simp [serD]

/-- `partial_proj` applied to the smallest instance. -/
example (H : ℚ⟦X⟧) (hH : constantCoeff H = 1) :
    matD (0 : Derivation ℤ ℚ ℚ) (projOp 2 (Matrix.single (1 : Fin 3) (1 : Fin 3) (1 : ℚ)) H) =
      (mulMat 2 (projSeries 2 (Matrix.single (1 : Fin 3) (1 : Fin 3) (1 : ℚ)) H 0) *
          projOp 2 (Matrix.single (1 : Fin 3) (1 : Fin 3) (1 : ℚ)) H
        - projOp 2 (Matrix.single (1 : Fin 3) (1 : Fin 3) (1 : ℚ)) H *
          mulMat 2 (projSeries 2 (Matrix.single (1 : Fin 3) (1 : Fin 3) (1 : ℚ)) H 0))
        + projOp 2 (Matrix.single (1 : Fin 3) (1 : Fin 3) (1 : ℚ)) H * mulMat 2 0 *
          (1 - projOp 2 (Matrix.single (1 : Fin 3) (1 : Fin 3) (1 : ℚ)) H) :=
  partial_proj 0 (isPaddedInverse_witness hH) witness_last_notMem witness_zero_notMem
    (isVariation_zero 2 H)

end SkewRestorationClock.Operators
