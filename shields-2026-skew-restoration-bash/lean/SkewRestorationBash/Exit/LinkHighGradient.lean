/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The high gradient of the link quotient (`a25coframes:high-gradient`)

Over the polynomial ring in the raws, the actual link quotient is the direct convolution minus the
gap correction.  A raw `h_{K-m}` with `0 ≤ m ≤ S` has index above every raw occurring in the two
anchor coframes, the gap inverse and the two creation borders, so its derivative reads only the
direct convolution: `[z^m] R L`.
-/

open MvPolynomial

namespace SkewRestorationBash

variable {ι R : Type*} [CommRing R] [DecidableEq ι]

/-- The actual link quotient over the full ring of raws.  `var n` is the variable of `h_n`. -/
noncomputable def linkGen (var : ℕ → ι) (p t w d : ℕ) (α β : ℕ → MvPolynomial ι R)
    (Minv : Matrix (Fin d) (Fin d) (MvPolynomial ι R)) : MvPolynomial ι R :=
  (∑ i ∈ Finset.range (t * p + w), ∑ j ∈ Finset.range (t * p + w),
      α i * β j * X (var ((2 * t + 1) * p + w - i - j))) -
  ∑ y : Fin d, ∑ x : Fin d,
    (∑ j ∈ Finset.range (t * p + w),
        β j * X (var ((2 * t + 1) * p + w - t * p - (w + 1 + y) - j))) * Minv y x *
      ∑ i ∈ Finset.range (t * p + w), α i * X (var (t * p + (w + 1 + x) - i))

/-- **`a25coframes:high-gradient`.**  For `0 ≤ m ≤ S = tp + w` the derivative of the link quotient
at `h_{K-m}` is `[z^m]` of the product of the two anchor coframes (the sum over `i + j = m`), given
that the raw `h_{K-m}` does not occur in the coframes or in the gap inverse. -/
theorem link_high_gradient (var : ℕ → ι) (hvar : Function.Injective var) {p t w d : ℕ}
    (hp : p = w + 1 + d) (α β : ℕ → MvPolynomial ι R)
    (Minv : Matrix (Fin d) (Fin d) (MvPolynomial ι R)) {m : ℕ} (hm : m ≤ t * p + w)
    (hα : ∀ i, pderiv (var ((2 * t + 1) * p + w - m)) (α i) = 0)
    (hβ : ∀ j, pderiv (var ((2 * t + 1) * p + w - m)) (β j) = 0)
    (hM : ∀ y x, pderiv (var ((2 * t + 1) * p + w - m)) (Minv y x) = 0) :
    pderiv (var ((2 * t + 1) * p + w - m)) (linkGen var p t w d α β Minv) =
      ∑ i ∈ Finset.range (t * p + w), ∑ j ∈ Finset.range (t * p + w),
        if i + j = m then α i * β j else 0 := by
  have hK : (2 * t + 1) * p = t * p + t * p + p := by ring
  have hX : ∀ n, pderiv (var ((2 * t + 1) * p + w - m)) (X (var n) : MvPolynomial ι R) =
      if n = (2 * t + 1) * p + w - m then 1 else 0 := by
    intro n
    rw [pderiv_X, Pi.single_apply]
    by_cases h : n = (2 * t + 1) * p + w - m
    · simp [h]
    · have : var n ≠ var ((2 * t + 1) * p + w - m) := fun e => h (hvar e)
      simp [this, h, Ne.symm this]
  unfold linkGen
  rw [map_sub]
  have hfirst : pderiv (var ((2 * t + 1) * p + w - m))
      (∑ i ∈ Finset.range (t * p + w), ∑ j ∈ Finset.range (t * p + w),
        α i * β j * X (var ((2 * t + 1) * p + w - i - j))) =
      ∑ i ∈ Finset.range (t * p + w), ∑ j ∈ Finset.range (t * p + w),
        if i + j = m then α i * β j else 0 := by
    simp only [map_sum, Derivation.leibniz, smul_eq_mul, hα, hβ, hX]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    by_cases h : i + j = m
    · rw [if_pos h, if_pos (by omega)]; simp
    · rw [if_neg h, if_neg (by omega)]; simp
  have hgap : ∀ y x : Fin d, pderiv (var ((2 * t + 1) * p + w - m))
      ((∑ j ∈ Finset.range (t * p + w),
        β j * X (var ((2 * t + 1) * p + w - t * p - (w + 1 + y) - j))) * Minv y x *
      ∑ i ∈ Finset.range (t * p + w), α i * X (var (t * p + (w + 1 + x) - i))) = 0 := by
    intro y x
    have hy := y.isLt
    have hx := x.isLt
    have hB : pderiv (var ((2 * t + 1) * p + w - m))
        (∑ j ∈ Finset.range (t * p + w),
          β j * X (var ((2 * t + 1) * p + w - t * p - (w + 1 + y) - j))) = 0 := by
      simp only [map_sum, Derivation.leibniz, smul_eq_mul, hβ, hX]
      refine Finset.sum_eq_zero fun j hj => ?_
      have := Finset.mem_range.mp hj
      rw [if_neg (by omega)]; simp
    have hA : pderiv (var ((2 * t + 1) * p + w - m))
        (∑ i ∈ Finset.range (t * p + w), α i * X (var (t * p + (w + 1 + x) - i))) = 0 := by
      simp only [map_sum, Derivation.leibniz, smul_eq_mul, hα, hX]
      refine Finset.sum_eq_zero fun i hi => ?_
      have := Finset.mem_range.mp hi
      rw [if_neg (by omega)]; simp
    simp only [Derivation.leibniz, smul_eq_mul, hB, hA, hM]
    simp
  rw [hfirst]
  simp only [map_sum, hgap, Finset.sum_const_zero, sub_zero]

end SkewRestorationBash
