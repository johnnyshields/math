/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib


/-!
# The residue of a cleared quadratic identity

If \(\sum x_i^2=\omega\sum x_i\) in a field into which a ring \(R\) embeds, and \(\delta x_i\) and
\(\delta\omega\) are images of elements \(y_i,m\in R\), then \(\sum y_i^2=m\sum y_i\) in \(R\), and a
ring map out of \(R\) carries the identity to the residues.  This is the double residue at a
simple pole, with the local ring and its residue map of a selected prime.

Sorry-free.
-/

namespace SkewRestorationBash

/-- **The residue of a cleared quadratic identity.**  If \(\sum x_i^2=\omega\sum x_i\) in a field
into which a ring \(R\) embeds, and \(\delta x_i\) and \(\delta\omega\) are images of elements
\(y_i\), \(m\) of \(R\), then \(\sum y_i^2=m\sum y_i\) in \(R\); a ring map out of \(R\) then
carries the identity to its residues. -/
theorem cleared_square_identity {ι R F S : Type*} [Fintype ι] [CommRing R] [CommRing F]
    [CommRing S] (e : R →+* F) (he : Function.Injective e) (δ : F) (x : ι → F) (ω : F)
    (hx : ∑ i, x i ^ 2 = ω * ∑ i, x i) (y : ι → R) (m : R)
    (hy : ∀ i, e (y i) = δ * x i) (hm : e m = δ * ω) (res : R →+* S) :
    ∑ i, res (y i) ^ 2 = res m * ∑ i, res (y i) := by
  have h1 : ∑ i, y i ^ 2 = m * ∑ i, y i := by
    apply he
    simp only [map_sum, map_pow, map_mul, hy, hm]
    calc ∑ i, (δ * x i) ^ 2 = δ ^ 2 * ∑ i, x i ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = δ ^ 2 * (ω * ∑ i, x i) := by rw [hx]
      _ = δ * ω * ∑ i, δ * x i := by rw [← Finset.mul_sum]; ring
  have h2 := congrArg res h1
  simpa only [map_sum, map_pow, map_mul] using h2

end SkewRestorationBash
