/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib


/-!
# The residue of a cleared quadratic identity with a rank-one source correction

The identity \(\sum_ix_i^2-r\,x_{i_0}=\omega\sum_ix_i+r\,(a-r)\) in a field into which a ring
\(R\) embeds, with \(\delta x_i,\delta r,\delta\omega,\delta a\) the images of ring elements,
holds in \(R\) for those elements, hence at residues.  This is the first-edge form of the double
residue, where the source increment is rank one.

Sorry-free.
-/

namespace SkewRestorationBash

/-- The residue of a cleared quadratic identity with one rank-one source correction. -/
theorem cleared_first_edge_identity {ι R F S : Type*} [Fintype ι] [CommRing R] [CommRing F]
    [CommRing S] (e : R →+* F) (he : Function.Injective e) (δ : F) (x : ι → F) (i₀ : ι)
    (r ω a : F)
    (hx : ∑ i, x i ^ 2 - r * x i₀ = ω * ∑ i, x i + r * (a - r)) (y : ι → R) (ρ m α : R)
    (hy : ∀ i, e (y i) = δ * x i) (hρ : e ρ = δ * r) (hm : e m = δ * ω) (hα : e α = δ * a)
    (res : R →+* S) :
    ∑ i, res (y i) ^ 2 - res ρ * res (y i₀) =
      res m * ∑ i, res (y i) + res ρ * (res α - res ρ) := by
  have h1 : ∑ i, y i ^ 2 - ρ * y i₀ = m * ∑ i, y i + ρ * (α - ρ) := by
    apply he
    simp only [map_sub, map_add, map_sum, map_pow, map_mul, hy, hρ, hm, hα]
    have e1 : ∑ i, (δ * x i) ^ 2 = δ ^ 2 * ∑ i, x i ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, δ * x i = δ * ∑ i, x i := by rw [Finset.mul_sum]
    rw [e1, e2]
    linear_combination δ ^ 2 * hx
  have h2 := congrArg res h1
  simpa only [map_sub, map_add, map_sum, map_pow, map_mul] using h2

end SkewRestorationBash
