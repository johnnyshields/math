/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.EquationsEarly.TwoBox
import SkewExistenceAyb.Offsets.LagAssembly

/-!
# The cubic of the common notation (`eq:short-product`)

`X` and `Y` are skew, satisfy `eq:polarized` on the box of size `N`, and `Y` has no entry below
total `n`.  The equation at three exponents of sum `n + A + s`, each leg at most `A`, is the sum
over the legs `u` of

* the old terms, `X u p` of total below `A`, and
* the grades `g ≤ s` of `Y` multiplying `X u (A + s - g - u)`.

* `CubicArrays`: the data.
* `CubicArrays.leg`: one leg, split in this way.
* `CubicArrays.legs`: the cyclic sum of the three legs vanishes.
-/

namespace SkewExistenceAyb.FirstGrid

open Finset SkewExistenceAyb.EquationsEarly SkewExistenceAyb.Offsets

variable {K : Type*} [Field K]

/-- Two skew arrays satisfying `eq:polarized` on the box, the second of lowest total `n`. -/
structure CubicArrays (n N : ℕ) (X Y : ℕ → ℕ → K) : Prop where
  X_skew : ∀ i j, X i j = -X j i
  Y_skew : ∀ i j, Y i j = -Y j i
  polarized : ∀ x ≤ N, ∀ y ≤ N, ∀ z ≤ N,
    EquationsEarly.polTerm X Y x y z + EquationsEarly.polTerm X Y y z x
      + EquationsEarly.polTerm X Y z x y = 0
  Y_below : ∀ x y, x + y < n → Y x y = 0

/-- The terms of `eq:polarized` carrying the row `u` of `X`, the other exponents being `v`,
`w`. -/
def legSum (X Y : ℕ → ℕ → K) (u v w : ℕ) : K :=
  ∑ p ∈ range (v + 1), X u p * Y (v - p) w + ∑ p ∈ range (w + 1), X u p * Y (w - p) v

namespace CubicArrays

variable {n N : ℕ} {X Y : ℕ → ℕ → K}

/-- The cyclic sum of the three legs vanishes. -/
theorem legs (h : CubicArrays n N X Y) {x y z : ℕ} (hx : x ≤ N) (hy : y ≤ N) (hz : z ≤ N) :
    legSum X Y x y z + legSum X Y y z x + legSum X Y z x y = 0 := by
  have flip : ∀ u v w : ℕ,
      ∑ p ∈ range (u + 1), X p v * Y w (u - p) = ∑ p ∈ range (u + 1), X v p * Y (u - p) w := by
    intro u v w
    refine sum_congr rfl fun p _ => ?_
    rw [h.X_skew, h.Y_skew w, neg_mul_neg]
  rw [← h.polarized x hx y hy z hz]
  unfold legSum EquationsEarly.polTerm
  rw [flip x y z, flip y z x, flip z x y]
  ring

private theorem row (h : CubicArrays n N X Y) {A s u v w : ℕ} (sum : u + v + w = n + A + s) :
    ∑ p ∈ range (v + 1), X u p * Y (v - p) w
      = ∑ p ∈ range (A + s - u + 1), X u p * zEntry Y ((v : ℤ) - p) w := by
  set f : ℕ → K := fun p => X u p * zEntry Y ((v : ℤ) - p) w with hf
  have val : ∀ p ≤ v, f p = X u p * Y (v - p) w := by
    intro p pv
    simp only [hf, zEntry]
    rw [ite_eq_left ⟨by omega, by omega⟩, show ((v : ℤ) - p).toNat = v - p by omega,
      Int.toNat_natCast]
  have past : ∀ p, v < p → f p = 0 := by
    intro p vp
    simp only [hf, zEntry]
    rw [ite_eq_right (by omega), mul_zero]
  have far : ∀ p, A + s - u < p → f p = 0 := by
    intro p c
    rcases Nat.lt_or_ge v p with d | d
    · exact past p d
    rw [val p d, h.Y_below _ _ (by omega), mul_zero]
  have extend : ∀ m ≤ max (v + 1) (A + s - u + 1), (∀ p, m ≤ p → f p = 0) →
      ∑ p ∈ range m, f p = ∑ p ∈ range (max (v + 1) (A + s - u + 1)), f p := by
    intro m mle z
    exact sum_subset (range_mono mle) fun p _ c => z p (by simpa using c)
  rw [sum_congr rfl fun p hp => (val p (Nat.lt_succ_iff.1 (mem_range.1 hp))).symm,
    extend (v + 1) (le_max_left _ _) fun p c => past p (by omega),
    ← extend (A + s - u + 1) (le_max_right _ _) fun p c => far p (by omega)]

/-- **One leg of the cubic** (`eq:short-product`): the old terms, and the grades of `Y` through
`s`. -/
theorem leg (h : CubicArrays n N X Y) {A s u v w : ℕ} (uA : u ≤ A)
    (sum : u + v + w = n + A + s) :
    legSum X Y u v w
      = ∑ p ∈ range (A - u), X u p * (zEntry Y ((v : ℤ) - p) w + zEntry Y ((w : ℤ) - p) v)
        + ∑ g ∈ range (s + 1), X u (A + s - g - u)
          * (zEntry Y ((n : ℤ) + g - w) w + zEntry Y ((n : ℤ) + g - v) v) := by
  unfold legSum
  rw [h.row sum, h.row (w := v) (v := w) (u := u) (A := A) (s := s) (by omega), ← sum_add_distrib,
    show A + s - u + 1 = (A - u) + (s + 1) by omega, sum_range_add]
  congr 1
  · exact sum_congr rfl fun p _ => by ring
  · rw [← sum_range_reflect]
    refine sum_congr rfl fun g hg => ?_
    have := mem_range.1 hg
    rw [show A - u + (s + 1 - 1 - g) = A + s - g - u by omega, mul_add]
    congr 3 <;> omega

end CubicArrays

end SkewExistenceAyb.FirstGrid
