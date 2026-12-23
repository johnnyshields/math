/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.Potential
import Shields.Analysis.Complex.RieszDelta
import Shields.MeasureTheory.Measure.Empirical

/-!
# The Riesz measure of an approximant, as an area integral

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §2.3 (`thm:riesz`): that the Riesz
measure of the exterior potential is `(2π)^{-1}Δ𝒰`.

`Potential.Missing` records the two potential-theoretic inputs `thm:riesz` rests on, and
`PotentialTheory.missing_of_tendsto_powerSum` discharges both.  It discharges the second one
**by discarding its antecedent**: the zeros lie in `[0,1]`, so the weak convergence of the
empirical measures is Hausdorff moment convergence and no Laplacian is needed.  That is a
legitimate and shorter route, but it means the tree nowhere says what the *Riesz measure* of an
approximant actually is.  This module says it.

`Shields.riesz_delta` is the statement at a single pole: for a `C²` test function supported in a
disk about `a`,

  `∫_{ε < ‖z-a‖ < R} log‖z-a‖ · Δφ(z) dz → 2π φ(a)`   as `ε → 0⁺`,

which is `Δ log‖·-a‖ = 2π δ_a` written as an area integral over the region where the kernel is
regular -- the mass the annulus misses being exactly the point mass at the pole.  Nothing here
needs distributions: the identity is Green's on an annulus (`Shields.green_annulus_log`, built
from the polar Laplacian because Mathlib's divergence theorem is stated on a box) with both
boundary terms taken to their limits.

Summing over a finite root family gives the Riesz measure of the approximant against its own
empirical measure, which is `riesz_delta_empirical`.  The normalization `(2π)^{-1}` of
`thm:riesz` is the `2π` on the right.

Sorry-free.
-/

open Filter Topology MeasureTheory Real Shields Laplacian

namespace EdreiRecon

/-- **The Riesz measure of a normalized log-modulus is its empirical zero measure.**

For a finite family `ρ` of roots and a `C²` test function `φ` supported in a disk of radius `S`
about each of them, the annulus integrals of `log‖z - ρ_j‖ · Δφ` against the normalizing factor
`m⁻¹` converge to `2π ∫ φ dμ`, with `μ` the empirical measure of `ρ`.

This is `thm:riesz`'s `μ = (2π)^{-1}Δ𝒰` for the approximants of `eq:weak-exterior`, in the form
`Shields.riesz_delta` supplies at one pole: the excluded disk is per-root, so the sum is over the
family rather than over one region. -/
theorem riesz_delta_empirical {m : ℕ} (ρ : Fin m → ℝ) {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ 2 φ) {S R : ℝ} (hS : 0 < S) (hR : S < R)
    (hsupp : ∀ j : Fin m, ∀ z : ℂ, S ≤ ‖z - (ρ j : ℂ)‖ → φ z = 0) :
    Tendsto (fun ε : ℝ => (m : ℝ)⁻¹ * ∑ j : Fin m,
        ∫ z in {z : ℂ | ε < ‖z - (ρ j : ℂ)‖ ∧ ‖z - (ρ j : ℂ)‖ < R},
          Real.log ‖z - (ρ j : ℂ)‖ * Δ φ z)
      (𝓝[>] 0) (𝓝 (2 * π * ∫ p, φ (p : ℂ) ∂(empirical ρ))) := by
  have hpole : ∀ j : Fin m, Tendsto (fun ε : ℝ =>
      ∫ z in {z : ℂ | ε < ‖z - (ρ j : ℂ)‖ ∧ ‖z - (ρ j : ℂ)‖ < R},
        Real.log ‖z - (ρ j : ℂ)‖ * Δ φ z)
      (𝓝[>] 0) (𝓝 (2 * π * φ (ρ j : ℂ))) := fun j =>
    Shields.riesz_delta hφ _ (hsupp j) hS hR
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin m)) fun j _ => hpole j
  have hconst := hsum.const_mul ((m : ℝ)⁻¹)
  have hval : (m : ℝ)⁻¹ * ∑ j : Fin m, 2 * π * φ (ρ j : ℂ)
      = 2 * π * ∫ p, φ (p : ℂ) ∂(empirical ρ) := by
    rw [integral_empirical, ← Finset.mul_sum]
    ring
  rwa [hval] at hconst

/-- The same statement with the test function's support hypothesis in the single form that a
compactly supported `φ` satisfies: a radius working for every root at once. -/
theorem riesz_delta_empirical_of_supp {m : ℕ} (ρ : Fin m → ℝ) {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ 2 φ) {S R : ℝ} (hS : 0 < S) (hR : S < R)
    (hsupp : ∀ z : ℂ, (∃ j : Fin m, S ≤ ‖z - (ρ j : ℂ)‖) → φ z = 0) :
    Tendsto (fun ε : ℝ => (m : ℝ)⁻¹ * ∑ j : Fin m,
        ∫ z in {z : ℂ | ε < ‖z - (ρ j : ℂ)‖ ∧ ‖z - (ρ j : ℂ)‖ < R},
          Real.log ‖z - (ρ j : ℂ)‖ * Δ φ z)
      (𝓝[>] 0) (𝓝 (2 * π * ∫ p, φ (p : ℂ) ∂(empirical ρ))) :=
  riesz_delta_empirical ρ hφ hS hR fun j z hz => hsupp z ⟨j, hz⟩

end EdreiRecon
