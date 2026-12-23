/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/CycBridge.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.PrivateSolution
import SkewRestorationClock.Domino.CyclicMotion

/-!
# Bridge lemmas between the cyclic matrices and series

Generic lemmas on `cycApply` used when a derivation of the letter field acts on a cyclic projection
(`sec:private-period`, the commutator `[M_b, P]`):

* `serD_ofPhases`: `∂` of a series with given phases is the series of the differentiated phases;
* `serD_cycApply`: Leibniz rule `∂ (P x) = (∂P) x + P (∂ x)`, and `cycApply_matD_of_zero`:
  `cycApply (∂P) x = ∂ (P x)` when `∂ x = 0`;
* `cycApply_phaseMat_mul`: `cycApply (M_g M) x = g · cycApply M x`;
* `coeff_cycApply_local`: a coefficient of `P x` at `n` depends only on the coefficients of `x` below
  `n + p` (`P` lowers the degree by at most `p - 1`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

variable {K : Type*} [Field K] {p : ℕ}

theorem serD_ofPhases (D : Derivation ℤ K K) (hp : 0 < p) (v : Fin p → K⟦X⟧) :
    serD D (ofPhases p v) = ofPhases p (fun i => serD D (v i)) := by
  ext n
  rw [coeff_serD]
  simp [ofPhases, hp, coeff_serD]

/-- **Leibniz rule for `cycApply`**: `∂ (P x) = (∂P) x + P (∂ x)`. -/
theorem serD_cycApply (D : Derivation ℤ K K) (hp : 0 < p) (P : Matrix (Fin p) (Fin p) K⟦X⟧)
    (x : K⟦X⟧) :
    serD D (cycApply P x) = cycApply (matD (serDer D) P) x + cycApply P (serD D x) := by
  unfold cycApply
  rw [serD_ofPhases D hp]
  have h1 := matD_mulVec (serDer D) P (phaseVec p x)
  have h2 : (fun i => serDer D (phaseVec p x i)) = phaseVec p (serD D x) := by
    funext i
    exact (phase_serD D x i).symm
  rw [h2] at h1
  rw [← ofPhases_add]
  congr 1

theorem cycApply_matD_of_zero (D : Derivation ℤ K K) (hp : 0 < p)
    (P : Matrix (Fin p) (Fin p) K⟦X⟧) {x : K⟦X⟧} (hx : serD D x = 0) :
    cycApply (matD (serDer D) P) x = serD D (cycApply P x) := by
  rw [serD_cycApply D hp, hx]
  have : cycApply P (0 : K⟦X⟧) = 0 := by
    have := cycApply_arg_add P 0 0
    simpa using this
  rw [this, add_zero]

theorem cycApply_phaseMat_mul (hp : 0 < p) (g : K⟦X⟧) (M : Matrix (Fin p) (Fin p) K⟦X⟧)
    (x : K⟦X⟧) : cycApply (phaseMat p g * M) x = g * cycApply M x := by
  rw [cycApply_mulMat, cycApply_phaseMat hp]

/-- **Locality**: the coefficient `n` of `P x` depends only on the coefficients of `x` below
`n + p`. -/
theorem coeff_cycApply_local (hp : 0 < p) (P : Matrix (Fin p) (Fin p) LambdaField⟦X⟧)
    {x x' : LambdaField⟦X⟧} {n : ℕ} (h : ∀ k, k < n + p → coeff k x = coeff k x') :
    coeff n (cycApply P x) = coeff n (cycApply P x') := by
  rw [show cycApply P x = cycApply P (X ^ 0 * x) by simp,
    show cycApply P x' = cycApply P (X ^ 0 * x') by simp, coeff_cycApply_series hp,
    coeff_cycApply_series hp]
  exact Finset.sum_congr rfl fun m hm => by rw [h m (Finset.mem_range.mp hm)]

end SkewRestorationClock.Domino
