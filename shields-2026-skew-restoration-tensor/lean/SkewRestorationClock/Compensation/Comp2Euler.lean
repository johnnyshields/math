/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2Euler.lean (dependency closure of the cell admission)
import SkewRestorationClock.Operators.Projection
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# The rank and the weight of a head

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`sec:compensation`, `lem:native-pair`): "The trace of a principal projection is its rank, and the
trace after multiplication by `M_{z𝓗'/𝓗}` is the weight of its weak determinant by the Euler
derivative ... (weight is the row sum minus the column sum)."

For a padded inverse `L` of `M_H` on the selection `(C, I)` and a gauge `a` with nonzero constant
term, the gauged head `M_{1/a} L M_{H a}` has trace `|C|` (`trace_gauged_head`), and
`tr (M_g M_{1/a} L M_{H a}) = tr (L M_{H g})` (`trace_mul_gauged_head`).  For `H g = z 𝓗'` the
trace is the weight: `tr (L M_{z 𝓗'}) = Σ I - Σ C` (`trace_euler`), by the flags
`(L M)_{jj} = [j ∈ C]`, `(M L)_{jj} = [j ∈ I]` since the entry `(i, c)` of `M_{z 𝓗'}` is
`(i - c)` times that of `M_H`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators

variable {K : Type*} [Field K] {w : ℕ}

/-- **The rank.**  The gauged head has trace `|C|`. -/
theorem trace_gauged_head {H : K⟦X⟧} {C I : Finset (Fin (w + 1))}
    {L : Matrix (Fin (w + 1)) (Fin (w + 1)) K} (hL : IsPaddedInverse (mulMat w H) L C I)
    {a : K⟦X⟧} (ha : constantCoeff a ≠ 0) :
    Matrix.trace (mulMat w a⁻¹ * L * mulMat w (H * a)) = C.card := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, mulMat_mul_inv_mul H a ha,
    hL.trace_mul]

/-- `tr (M_g P) = tr (L M_{H g})` for the gauged head `P`. -/
theorem trace_mul_gauged_head {H : K⟦X⟧} {L : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    {a : K⟦X⟧} (ha : constantCoeff a ≠ 0) (g : K⟦X⟧) :
    Matrix.trace (mulMat w g * (mulMat w a⁻¹ * L * mulMat w (H * a))) =
      Matrix.trace (L * mulMat w (H * g)) := by
  have hBA : mulMat w (H * a) * mulMat w a⁻¹ = mulMat w H := mulMat_mul_inv_mul H a ha
  have hcomm : mulMat w g * mulMat w a⁻¹ = mulMat w a⁻¹ * mulMat w g := mulMat_comm _ _
  have hB : mulMat w (H * a) * (mulMat w g * mulMat w a⁻¹) = mulMat w (H * g) := by
    rw [hcomm, ← Matrix.mul_assoc, hBA, ← mulMat_mul]
  calc Matrix.trace (mulMat w g * (mulMat w a⁻¹ * L * mulMat w (H * a)))
      = Matrix.trace (mulMat w (H * a) * (mulMat w g * mulMat w a⁻¹ * L)) := by
        rw [show mulMat w g * (mulMat w a⁻¹ * L * mulMat w (H * a)) =
            (mulMat w g * mulMat w a⁻¹ * L) * mulMat w (H * a) by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    _ = Matrix.trace (L * mulMat w (H * g)) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (mulMat w g), hB,
          Matrix.trace_mul_comm]

theorem coeff_X_mul_derivative (H : K⟦X⟧) (n : ℕ) :
    coeff n (X * (PowerSeries.derivative (R := K)) H) = (n : K) * coeff n H := by
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

/-- The entry `(i, c)` of `M_{z 𝓗'}` is `(i - c)` times the entry of `M_H`. -/
theorem mulMat_euler_apply (H : K⟦X⟧) (i c : Fin (w + 1)) :
    mulMat w (X * (PowerSeries.derivative (R := K)) H) i c = ((i : ℕ) - (c : ℕ) : K) * mulMat w H i c := by
  simp only [mulMat_apply]
  by_cases h : (c : ℕ) ≤ i
  · rw [if_pos h, if_pos h, coeff_X_mul_derivative, Nat.cast_sub h]
  · rw [if_neg h, if_neg h]; simp

/-- **The weight.**  `tr (L M_{z 𝓗'}) = Σ I - Σ C`: row sum minus column sum. -/
theorem trace_euler {H : K⟦X⟧} {C I : Finset (Fin (w + 1))}
    {L : Matrix (Fin (w + 1)) (Fin (w + 1)) K} (hL : IsPaddedInverse (mulMat w H) L C I) :
    Matrix.trace (L * mulMat w (X * (PowerSeries.derivative (R := K)) H)) =
      (∑ i ∈ I, ((i : ℕ) : K)) - ∑ c ∈ C, ((c : ℕ) : K) := by
  have e1 : Matrix.trace (L * mulMat w (X * (PowerSeries.derivative (R := K)) H)) =
      ∑ i : Fin (w + 1), ((i : ℕ) : K) * (mulMat w H * L) i i -
        ∑ c : Fin (w + 1), ((c : ℕ) : K) * (L * mulMat w H) c c := by
    have h1 : Matrix.trace (L * mulMat w (X * (PowerSeries.derivative (R := K)) H)) =
        ∑ x : Fin (w + 1), ∑ y : Fin (w + 1), (((y : ℕ) : K) * (L x y * mulMat w H y x) -
          ((x : ℕ) : K) * (L x y * mulMat w H y x)) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, mulMat_euler_apply]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      push_cast
      ring
    rw [h1]
    simp only [Finset.sum_sub_distrib, Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun (x y : Fin (w + 1)) => ((y : ℕ) : K) * (L x y * mulMat w H y x))]
    congr 1
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [e1]
  simp only [hL.flags_right, hL.flags_left, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_mem, Finset.sum_ite_mem]
  simp

end SkewRestorationClock.Compensation
