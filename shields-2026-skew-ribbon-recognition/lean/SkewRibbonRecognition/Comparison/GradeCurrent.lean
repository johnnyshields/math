/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.RingTheory.Derivation.Basic

/-!
# The first grade of an identically vanishing current

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, proof of `ph:finite-block`): "Scale all positive coarse
returns by an auxiliary parameter.  Let `μ` be the first nonzero grade of the entire array
`Δ𝒜` ...  All higher source corrections multiply a lower entire zero array."

With the positive returns scaled by `ε`, the keyed array and the compression are polynomials in
`ε`.  If `∑ Δ𝒜 W = 0` identically and every grade of `Δ𝒜` below `μ` vanishes, the coefficient of
`ε^μ` is `∑ Δ𝒜^{[μ]} W^{[0]} = 0`: only the grade-zero compression, the one with every positive
return set to zero, meets the first grade of the array.

* `grade_current`: the grade-`μ` part of a vanishing current.
* `grade_current_der`: the same after a derivation of the coefficients that kills the array, the
  form consumed by the one- and two-wave crossings.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial

variable {R : Type*} [CommRing R] {ι κ : Type*}

/-- **The first grade of a vanishing current.**  If `∑_{j,k} A_{jk} W_{jk} = 0` in `R[ε]` and every
`A_{jk}` vanishes below the grade `μ`, then `∑_{j,k} [ε^μ] A_{jk} · [ε^0] W_{jk} = 0`. -/
theorem grade_current (s : Finset ι) (t : Finset κ) (A W : ι → κ → R[X]) (μ : ℕ)
    (hcur : ∑ j ∈ s, ∑ k ∈ t, A j k * W j k = 0)
    (hlow : ∀ j k, ∀ μ' < μ, (A j k).coeff μ' = 0) :
    ∑ j ∈ s, ∑ k ∈ t, (A j k).coeff μ * (W j k).coeff 0 = 0 := by
  have h := congrArg (fun f : R[X] => f.coeff μ) hcur
  simp only [finsetSum_coeff, coeff_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_eq_zero fun p hp => by rw [hlow j k p (Finset.mem_range.1 hp), zero_mul], zero_add,
    Nat.sub_self]

/-- **The first grade after a variation.**  For a derivation `D` of `R[ε]` that kills every
`A_{jk}`, the variation of a vanishing current gives `∑ [ε^μ] A_{jk} · [ε^0] D W_{jk} = 0`. -/
theorem grade_current_der [Algebra ℚ R] (D : Derivation ℚ R[X] R[X]) (s : Finset ι) (t : Finset κ)
    (A W : ι → κ → R[X]) (μ : ℕ) (hcur : ∑ j ∈ s, ∑ k ∈ t, A j k * W j k = 0)
    (hA : ∀ j k, D (A j k) = 0) (hlow : ∀ j k, ∀ μ' < μ, (A j k).coeff μ' = 0) :
    ∑ j ∈ s, ∑ k ∈ t, (A j k).coeff μ * (D (W j k)).coeff 0 = 0 := by
  refine grade_current s t A (fun j k => D (W j k)) μ ?_ hlow
  have h := congrArg D hcur
  simpa [map_sum, Derivation.leibniz, hA] using h

end SkewRibbonRecognition.Comparison
