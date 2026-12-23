/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Shear invariance of an outside derivative

Formalizes the step of `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, that the returned
shift does not change the first-matrix entries.  A quantity `x'` that differs from `x` by
`∑_{n ∈ S} b_n c_n`, where each `b_n` (a rational function of the low letters) and each `c_n` (the
shift of the `n`-th moved letter) is killed by the derivation `D`, has `D x' = D x`.

* `shear_invariance`: the abstract statement.
* `shear_invariance_letters`: the same with `c_n = h'_n - h_n`, the difference of the shifted and
  the neutral letter.

The affine decomposition `x' = x + ∑ b_n c_n` and the vanishing of `D b_n`, `D c_n` are hypotheses
here; they are the content of the block structure of the proper matrix and of the shift-freeness of
the letters, respectively.

Sorry-free.
-/

namespace SkewRibbonRecognition

variable {K : Type*} [Field K] [Algebra ℚ K] {ι : Type*}

theorem shear_invariance (D : Derivation ℚ K K) (S : Finset ι) (x x' : K) (b c : ι → K)
    (hx : x' = x + ∑ n ∈ S, b n * c n) (hb : ∀ n ∈ S, D (b n) = 0) (hc : ∀ n ∈ S, D (c n) = 0) :
    D x' = D x := by
  classical
  have h : ∀ n ∈ S, D (b n * c n) = 0 := fun n hn => by
    rw [Derivation.leibniz, hb n hn, hc n hn]; simp
  rw [hx, map_add, map_sum, Finset.sum_eq_zero h, add_zero]

theorem shear_invariance_letters (D : Derivation ℚ K K) (S : Finset ι) (x x' : K)
    (h h' b : ι → K) (hx : x' = x + ∑ n ∈ S, b n * (h' n - h n))
    (hb : ∀ n ∈ S, D (b n) = 0) (hh : ∀ n ∈ S, D (h' n) = D (h n)) :
    D x' = D x :=
  shear_invariance D S x x' b (fun n => h' n - h n) hx hb fun n hn => by
    rw [map_sub, hh n hn, sub_self]

end SkewRibbonRecognition
