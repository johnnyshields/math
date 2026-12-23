/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# A polynomial quotient of lower weight is zero

If a weighted homogeneous polynomial `N` of weight `n` is a polynomial multiple of a weighted
homogeneous polynomial `D` of strictly larger weight `m`, then `N = 0`.  This is the algebraic
content of "negative raw weight leaves no polynomial remainder": a quotient `N / D` of homogeneous
weight `n − m < 0` that is a polynomial vanishes.

Sorry-free.
-/

open MvPolynomial

namespace SkewRestorationBash

/-- **A polynomial multiple of higher weight cannot have lower homogeneous weight.** -/
theorem weighted_quotient_eq_zero {σ R : Type*} [CommRing R] [IsDomain R] (w : σ → ℕ)
    {N Q D : MvPolynomial σ R} {n m : ℕ} (hN : IsWeightedHomogeneous w N n)
    (hD : IsWeightedHomogeneous w D m) (hnm : n < m) (hprod : N = Q * D) : N = 0 := by
  classical
  by_contra hN0
  have hQ0 : Q ≠ 0 := fun h => hN0 (by rw [hprod, h, zero_mul])
  have hD0 : D ≠ 0 := fun h => hN0 (by rw [hprod, h, mul_zero])
  -- the lowest weight occurring in `Q`
  let S : Finset ℕ := Q.support.image (Finsupp.weight w)
  have hS : S.Nonempty := by
    obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr
      (fun h => hQ0 (MvPolynomial.support_eq_empty.mp h))
    exact ⟨_, Finset.mem_image_of_mem _ hd⟩
  let a := S.min' hS
  have hQsum : Q = ∑ l ∈ S, weightedHomogeneousComponent w l Q := by
    conv_lhs => rw [← sum_weightedHomogeneousComponent w Q]
    apply finsum_eq_sum_of_support_subset
    intro l hl
    simp only [Function.mem_support, ne_eq] at hl
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, S]
    by_contra hnot
    apply hl
    apply weightedHomogeneousComponent_eq_zero'
    simpa [Set.mem_image] using hnot
  have hQa : weightedHomogeneousComponent w a Q ≠ 0 := by
    obtain ⟨d, hd, hda⟩ := Finset.mem_image.mp (S.min'_mem hS)
    intro h
    have := coeff_weightedHomogeneousComponent (w := w) a Q d
    rw [h, if_pos hda] at this
    exact (mem_support_iff.mp hd) (by simpa using this.symm)
  -- the component of `N = Q * D` at weight `a + m`
  have hcomp : weightedHomogeneousComponent w (a + m) N =
      weightedHomogeneousComponent w a Q * D := by
    rw [hprod]
    conv_lhs => rw [hQsum, Finset.sum_mul, map_sum]
    rw [Finset.sum_eq_single a]
    · exact (IsWeightedHomogeneous.mul (weightedHomogeneousComponent_isWeightedHomogeneous a Q)
        hD).weightedHomogeneousComponent_same
    · intro l hl hla
      have hlt : a < l := lt_of_le_of_ne (S.min'_le l hl) (Ne.symm hla)
      exact (IsWeightedHomogeneous.mul (weightedHomogeneousComponent_isWeightedHomogeneous l Q)
        hD).weightedHomogeneousComponent_ne _ (by omega)
    · intro h; exact absurd (S.min'_mem hS) h
  have hne : weightedHomogeneousComponent w a Q * D ≠ 0 := mul_ne_zero hQa hD0
  rw [← hcomp] at hne
  have : a + m = n := by
    by_contra hdiff
    exact hne (hN.weightedHomogeneousComponent_ne _ hdiff)
  omega

end SkewRestorationBash
