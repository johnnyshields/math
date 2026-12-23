/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.EdgePerturbation

/-!
# The reflection clauses of `lem:edge-packet` and `lem:staircase-boundary-pair`

Two of the paper's lemmas carry symmetry clauses that are independent of the root geometry they
otherwise rest on, and those clauses are proved here.

**`lem:edge-packet`.**  Its bracket is `EdgePerturbation.oddQuot`, the symmetrized divided
difference `-(Φ(w) - Φ(-w))/(2κpw)` with the removable value at `w = 0` filled in.  The lemma
further asserts that the remainders are **even** and **real on the imaginary axis**; both are
proved below, the second for a `Φ` commuting with conjugation and a real `κp`, where the bracket
takes the value `-Im Φ(iy)/(κpy)`.  `oddQuot_eq_dslope` also identifies the explicit `if` with
`dslope`, which is the same removable-value convention `PacketIntegral` and `PacketDeform` use, so
the three modules speak one language.

**`lem:staircase-boundary-pair`.**  The inner multiset is conjugation-invariant, and the lemma
reads off that its product is real — and positive when the members pair up.  A ring hom commutes
with a multiset product, so invariance under conjugation is exactly reality of the product, and
the one-sided exterior products `𝔯_{k,±}` are then conjugate.

What is **not** proved is what makes those hypotheses true for the staircase: that the level set
of `f(t) = 1 - 1/p` has a unique simple conjugate pair at modulus ranks `k, k+1` and a
conjugation-invariant inner multiset.  That is real-lobe geometry, which this development does not
carry; it enters below as hypotheses.

## Main results

* `oddQuot_eq_dslope` — the bracket is the divided difference, `if` and all.
* `oddQuot_even` — **evenness**.
* `oddQuot_im_eq_zero` — **real on the imaginary axis**, for a reflecting `Φ`.
* `prod_isReal_of_conj_invariant`, `conj_pair_prod_pos` — the conjugation-invariant product.
* `conj_boundary_products` — the one-sided exterior products are conjugate.

Sorry-free.
-/

open Complex

namespace ExtSinc

/-! ### The bracket of `lem:edge-packet` -/

/-- The bracket is the divided difference on the packet `{-w, w}`, so the explicit `if` at `w = 0`
is `dslope`'s removable value — the same convention as `PacketIntegral` and `PacketDeform`. -/
theorem oddQuot_eq_dslope (kappa : ℝ) (p : ℂ) (Φ : ℂ → ℂ) (w : ℂ) :
    oddQuot kappa p Φ w = -(1 / ((kappa : ℂ) * p)) * dslope Φ (-w) w := by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [oddQuot_zero, neg_zero, dslope_same]
  · have hne : w ≠ -w := fun h => hw (by linear_combination h / 2)
    rw [oddQuot, ite_eq_right hw, dslope_of_ne _ hne, slope_def_field]
    have h2w : w - -w = 2 * w := by ring
    rw [h2w]
    field_simp

/-- **The bracket is even**, which is the lemma's "even holomorphic remainders". -/
theorem oddQuot_even (kappa : ℝ) (p : ℂ) (Φ : ℂ → ℂ) (w : ℂ) :
    oddQuot kappa p Φ (-w) = oddQuot kappa p Φ w := by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [neg_zero]
  · rw [oddQuot, oddQuot, ite_eq_right (neg_ne_zero.mpr hw), ite_eq_right hw, neg_neg]
    congr 1
    rw [div_eq_div_iff (neg_ne_zero.mpr hw) hw]
    ring

/-- **The bracket is real on the imaginary axis** when `Φ` commutes with conjugation and the
prefactor is real: there `Φ(-w) = \overline{Φ(w)}`, so the quotient is `2i·Im Φ(w)` over `iy`. -/
theorem oddQuot_im_eq_zero {Φ : ℂ → ℂ}
    (hrefl : ∀ z : ℂ, Φ (starRingEnd ℂ z) = starRingEnd ℂ (Φ z))
    (kappa : ℝ) (c : ℝ) {y : ℝ} (hy : y ≠ 0) :
    (oddQuot kappa (c : ℂ) Φ ((y : ℂ) * I)).im = 0 := by
  have hw : ((y : ℂ) * I) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hy) Complex.I_ne_zero
  have hconj : (starRingEnd ℂ) ((y : ℂ) * I) = -((y : ℂ) * I) := by simp
  have hneg : Φ (-((y : ℂ) * I)) = starRingEnd ℂ (Φ ((y : ℂ) * I)) := by rw [← hconj, hrefl]
  have hquot : (Φ ((y : ℂ) * I) - Φ (-((y : ℂ) * I))) / ((y : ℂ) * I)
      = (((2 * (Φ ((y : ℂ) * I)).im / y : ℝ)) : ℂ) := by
    rw [hneg, Complex.sub_conj]
    have hy' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
    push_cast
    field_simp
  rw [oddQuot, ite_eq_right hw, hquot]
  simp

/-! ### The conjugation-invariant product of `lem:staircase-boundary-pair` -/

/-- **A conjugation-invariant product is real.**  Conjugation is a ring hom, so it commutes with
the multiset product; invariance of the multiset is therefore fixedness of the product. -/
theorem prod_isReal_of_conj_invariant {s : Multiset ℂ}
    (hs : s.map (starRingEnd ℂ) = s) : (starRingEnd ℂ) s.prod = s.prod := by
  conv_lhs => rw [← Multiset.prod_hom s (starRingEnd ℂ), hs]

theorem prod_im_eq_zero_of_conj_invariant {s : Multiset ℂ}
    (hs : s.map (starRingEnd ℂ) = s) : s.prod.im = 0 := by
  have := congrArg Complex.im (prod_isReal_of_conj_invariant hs)
  simp only [Complex.conj_im] at this
  linarith

/-- A conjugate pair contributes a positive factor, which is what makes `Π_{k-1}(p) > 0` when the
inner multiset pairs up. -/
theorem conj_pair_prod_pos {ζ : ℂ} (hζ : ζ ≠ 0) :
    ζ * (starRingEnd ℂ) ζ = ((Complex.normSq ζ : ℝ) : ℂ) ∧ 0 < Complex.normSq ζ :=
  ⟨Complex.mul_conj ζ, Complex.normSq_pos.mpr hζ⟩

/-- **The one-sided exterior products are conjugate.**  With a real inner product `P` and a
boundary pair `ζ, \overline ζ`, the products `P·\overline ζ` and `P·ζ` are conjugates — the
lemma's `𝔯_{k,+}` and `𝔯_{k,-}`. -/
theorem conj_boundary_products {P ζ : ℂ} (hP : (starRingEnd ℂ) P = P) :
    (starRingEnd ℂ) (P * (starRingEnd ℂ) ζ) = P * ζ := by
  rw [map_mul, hP, Complex.conj_conj]

/-! ### Axiom footprint -/

/--
info: 'ExtSinc.oddQuot_eq_dslope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms oddQuot_eq_dslope

/--
info: 'ExtSinc.oddQuot_even' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms oddQuot_even

/--
info: 'ExtSinc.oddQuot_im_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms oddQuot_im_eq_zero

/--
info: 'ExtSinc.prod_isReal_of_conj_invariant' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms prod_isReal_of_conj_invariant

/--
info: 'ExtSinc.conj_boundary_products' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms conj_boundary_products

end ExtSinc
