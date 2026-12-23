/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LinkHighGradient

/-!
# The high gradient commutes with the specialization (`a25continue:adjacent-product`)

A specialization substitutes constants for some of the raws and leaves the others.  Its composite
with the derivative at a raw it does not touch is the derivative of its composite, and a derivative
at a raw above the modulus preserves membership in the ideal of the modulus.  Together with the
high gradient of the link quotient, matched links give equal coframe products modulo the modulus.
-/

open MvPolynomial

namespace SkewRestorationBash

variable {ι R : Type*} [CommRing R] [DecidableEq ι]

/-- The specialization: raws in `s` become the constants `c`, the others stay variables. -/
noncomputable def specialize (s : Set ι) (c : ι → R) [DecidablePred (· ∈ s)] :
    MvPolynomial ι R →ₐ[R] MvPolynomial ι R :=
  aeval fun i => if i ∈ s then C (c i) else X i

theorem pderiv_specialize (s : Set ι) (c : ι → R) [DecidablePred (· ∈ s)] {v : ι} (hv : v ∉ s)
    (f : MvPolynomial ι R) :
    specialize s c (pderiv v f) = pderiv v (specialize s c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [pderiv_C]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    have hi : specialize s c (X i) = if i ∈ s then C (c i) else X i := by
      simp [specialize]
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hp, hi, pderiv_X]
    by_cases his : i ∈ s
    · have hne : v ≠ i := fun h => hv (h ▸ his)
      simp [his, hne, pderiv_C, Pi.single_apply]
    · by_cases hvi : v = i
      · subst hvi; simp [his, Pi.single_apply, specialize]
      · simp [his, hvi, Pi.single_apply, specialize]

/-- A derivative at a raw above the modulus keeps membership in the modulus ideal. -/
theorem pderiv_mem_span {f D : MvPolynomial ι R} (v : ι) (hf : pderiv v f = 0)
    (h : D ∈ Ideal.span {f}) : pderiv v D ∈ Ideal.span {f} := by
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp h |>.imp fun a ha => ha.symm
  rw [Derivation.leibniz, hf]
  simp only [smul_eq_mul, mul_zero, add_zero]
  exact Ideal.mem_span_singleton'.mpr ⟨pderiv v a, by ring⟩

/-- **Matched links give equal coframe products modulo the modulus.**  If the specialized links
agree modulo `f`, `f` has no `v`-dependence, and `v` is not specialized, then the specialized
`v`-derivatives of the two links agree modulo `f`. -/
theorem adjacent_product_mod (s : Set ι) (c : ι → R) [DecidablePred (· ∈ s)] {v : ι} (hv : v ∉ s)
    {f χ₀ χ₁ : MvPolynomial ι R} (hf : pderiv v f = 0)
    (h : specialize s c χ₁ - specialize s c χ₀ ∈ Ideal.span {f}) :
    specialize s c (pderiv v χ₁) - specialize s c (pderiv v χ₀) ∈ Ideal.span {f} := by
  have := pderiv_mem_span v hf h
  rwa [map_sub, ← pderiv_specialize s c hv, ← pderiv_specialize s c hv] at this

end SkewRestorationBash
