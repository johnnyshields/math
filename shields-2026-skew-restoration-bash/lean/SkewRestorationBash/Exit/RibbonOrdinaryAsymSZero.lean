/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.RankOnePolarization

/-!
# The source tensor depends on its series only through degree `w`

If the two factors of a source tensor agree through degree `w` with the coframe series of the whole
`W` and of its half-turn, the tensors of the two readings agree.
-/

namespace SkewRestorationBash

variable {R : Type*} [CommRing R] {w : ℕ}

/-- The tensor `coframeTensor w 1 S` depends on `S` only through degree `w`. -/
theorem coframeTensor_one_eq_of_trunc_eq {S S' : PowerSeries R}
    (h : PowerSeries.trunc (w + 1) S = PowerSeries.trunc (w + 1) S') :
    coframeTensor w 1 S = coframeTensor w 1 S' := by
  unfold coframeTensor
  congr 1
  funext j
  have := congrArg (fun p : Polynomial R => p.coeff (Fin.rev j).val) h
  simpa [coframeRow, coframeColumn, PowerSeries.coeff_trunc, (Fin.rev j).isLt] using this

/-- Two products whose factors agree through degree `w` with fixed series have the same tensor. -/
theorem S0_coincide {r l r' l' R₀ L₀ : PowerSeries R}
    (h1 : PowerSeries.trunc (w + 1) r = PowerSeries.trunc (w + 1) R₀)
    (h2 : PowerSeries.trunc (w + 1) l = PowerSeries.trunc (w + 1) L₀)
    (h3 : PowerSeries.trunc (w + 1) r' = PowerSeries.trunc (w + 1) R₀)
    (h4 : PowerSeries.trunc (w + 1) l' = PowerSeries.trunc (w + 1) L₀) :
    coframeTensor w 1 (r * l) = coframeTensor w 1 (r' * l') := by
  apply coframeTensor_one_eq_of_trunc_eq
  rw [← PowerSeries.trunc_trunc_mul_trunc, h1, h2, ← h3, ← h4, PowerSeries.trunc_trunc_mul_trunc]

/-- Two series with the same image through degree `w` have the same source tensor. -/
theorem coframeTensor_one_eq_of_image_eq {K : Type*} [Field K] [Algebra R K] {S S' : PowerSeries R}
    [IsDomain R] (hinj : Function.Injective (algebraMap R K)) (X : ℕ → K)
    (hS : ∀ i ≤ w, algebraMap R K (PowerSeries.coeff i S) = X i)
    (hS' : ∀ i ≤ w, algebraMap R K (PowerSeries.coeff i S') = X i) :
    coframeTensor w 1 S = coframeTensor w 1 S' := by
  apply coframeTensor_one_eq_of_trunc_eq
  apply Polynomial.ext
  intro k
  by_cases hk : k ≤ w
  · simp only [PowerSeries.coeff_trunc, Nat.lt_succ_of_le hk, if_true]
    exact hinj ((hS k hk).trans (hS' k hk).symm)
  · simp only [PowerSeries.coeff_trunc, show ¬ k < w + 1 by omega, if_false]

end SkewRestorationBash
