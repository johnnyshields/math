/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2CycLift.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2UnionBridge
import SkewRestorationClock.Domino.NeutralSquare

/-!
# From a finite padded inverse to a cyclic one

A padded inverse of the lower triangular Toeplitz matrix `mulMat (p - 1) g` on a selection
`(C, I)` of `Fin p` is a padded inverse of the phase square at `t = 0` (`toep p g`); the selected
square then has a nonzero determinant, hence a unit determinant over `K⟦t⟧`, and the cyclic padded
inverse of `phaseMat p g` on the same selection exists.

* `exists_cyclic_of_finite`: the lift.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Domino SkewRestorationClock.Operators PowerSeries Matrix

variable {K : Type*} [Field K] {m : ℕ}

/-- **Lift of a finite padded inverse to the cyclic phase matrix.** -/
theorem exists_cyclic_of_finite {g : K⟦X⟧} {Lf : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {C I : Finset (Fin (m + 1))} (hcard : C.card = I.card)
    (hL : IsPaddedInverse (mulMat m g) Lf C I) :
    ∃ L : Matrix (Fin (m + 1)) (Fin (m + 1)) K⟦X⟧, IsPaddedInverse (phaseMat (m + 1) g) L C I := by
  let e : C ≃ I := Finset.equivOfCardEq hcard
  have hdet := det_square_ne_zero hL e
  have hmap : squareOf (mulMat m g) e = (squareOf (phaseMat (m + 1) g) e).map
      PowerSeries.constantCoeff := by
    ext a b
    simp only [squareOf, Matrix.of_apply, Matrix.map_apply]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_phaseMat, mulMat_apply]
    by_cases h : (b : ℕ) ≤ (e a : ℕ)
    · have h1 : (b : ℕ) ≤ 0 * (m + 1) + (e a : ℕ) := by omega
      simp [h, h1]
    · have h1 : ¬ (b : ℕ) ≤ 0 * (m + 1) + (e a : ℕ) := by omega
      simp [h, h1]
  have hdet' : PowerSeries.constantCoeff (squareOf (phaseMat (m + 1) g) e).det ≠ 0 := by
    have := RingHom.map_det (PowerSeries.constantCoeff (R := K))
      (squareOf (phaseMat (m + 1) g) e)
    rw [this]
    simpa [RingHom.mapMatrix_apply, ← hmap] using hdet
  have hunit : IsUnit (squareOf (phaseMat (m + 1) g) e).det :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hdet')
  exact ⟨paddedInvR _ e, isPaddedInverse_paddedInvR _ e hunit⟩

end SkewRestorationClock.Compensation
