/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# The discarded-tail expansion of the endpoint scalar

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`, the step "using only
`P' = [H G']_{<N}` and `P^{*'} = [H G^{*'}]_{<N}`, expand the exact discarded tails": for two power
series `U`, `V` and `K = N + δ`,
`[z^K] (P' V - U P^{*'}) = -[z^K] H (U V_{≤δ} - V U_{≤δ})`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Completion

open PowerSeries Finset

variable {R : Type*} [CommRing R]

open Polynomial in
/-- Coefficient `N + δ` of a product whose left factor is truncated below `N`: the discarded part
of the left factor meets only the coefficients of the right factor up to `δ`. -/
theorem coeff_trunc_mul (f V : R⟦X⟧) (N δ : ℕ) :
    coeff (N + δ) (((trunc N f : R[X]) : R⟦X⟧) * V) =
      coeff (N + δ) (f * V) - coeff (N + δ) (f * ((trunc (δ + 1) V : R[X]) : R⟦X⟧)) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpp := Finset.mem_antidiagonal.mp hp
  simp only [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  by_cases h : p.1 < N
  · have : ¬ p.2 < δ + 1 := by omega
    simp [h, this]
  · have : p.2 < δ + 1 := by omega
    simp [h, this]

open Polynomial in
/-- **The discarded-tail expansion.**  For `P = [H U]_{<N}` and `P* = [H V]_{<N}`,
`[z^{N+δ}] (P V - U P*) = -[z^{N+δ}] H (U V_{≤δ} - V U_{≤δ})`. -/
theorem coeff_trunc_cross (H U V : R⟦X⟧) (N δ : ℕ) :
    coeff (N + δ) ((((trunc N (H * U) : R[X]) : R⟦X⟧)) * V -
        U * (((trunc N (H * V) : R[X]) : R⟦X⟧))) =
      -coeff (N + δ) (H * (U * ((trunc (δ + 1) V : R[X]) : R⟦X⟧) -
        V * ((trunc (δ + 1) U : R[X]) : R⟦X⟧))) := by
  rw [map_sub, mul_comm U, coeff_trunc_mul, coeff_trunc_mul]
  have e1 : H * U * V = H * V * U := by ring
  have e2 : H * (U * ((trunc (δ + 1) V : R[X]) : R⟦X⟧) - V * ((trunc (δ + 1) U : R[X]) : R⟦X⟧)) =
      H * U * ((trunc (δ + 1) V : R[X]) : R⟦X⟧) - H * V * ((trunc (δ + 1) U : R[X]) : R⟦X⟧) := by
    ring
  rw [e2, map_sub, e1]
  ring

end SkewRibbonRecognition.Completion
