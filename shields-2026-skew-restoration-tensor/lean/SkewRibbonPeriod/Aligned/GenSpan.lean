-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/GenSpan.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/GenSpan.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/GenSpan.lean (spanning ribbon head inclusions)
import SkewRibbonPeriod.Aligned.Statements
import SkewRibbonPeriod.Faithful.PivotSubstitution
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Generator span of a polynomial

Supports `prop:full-image` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`).

The generator span `genSpan f` of a complete-generator polynomial is the largest index of a
generator occurring in it.  Over the integral domain `Λ` it is additive in the maximum over
products, so a divisor has span at most that of a nonzero multiple.  Consequently an irreducible
polynomial whose span exceeds that of `g` does not divide `g` and is relatively prime to it, which
is the coprimality of a connected function of large span with a low-span normalizer.  For a
product whose total degree in a generator is one, exactly one factor involves that generator.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing MvPolynomial

theorem le_genSpan {f : Lambda} {k : ℕ+} (hk : k ∈ f.vars) : (k : ℕ) ≤ genSpan f :=
  Finset.le_sup (f := fun k : ℕ+ => (k : ℕ)) hk

theorem genSpan_le {f : Lambda} {n : ℕ} (h : ∀ k ∈ f.vars, (k : ℕ) ≤ n) : genSpan f ≤ n :=
  Finset.sup_le h

theorem degreeOf_mul_add {f g : Lambda} (hf : f ≠ 0) (hg : g ≠ 0) (k : ℕ+) :
    (f * g).degreeOf k = f.degreeOf k + g.degreeOf k :=
  degreeOf_mul_eq hf hg

/-- A divisor of a nonzero polynomial has generator span at most that of the multiple. -/
theorem genSpan_dvd_le {f g : Lambda} (hg : g ≠ 0) (h : f ∣ g) : genSpan f ≤ genSpan g := by
  obtain ⟨c, rfl⟩ := h
  have hf : f ≠ 0 := left_ne_zero_of_mul hg
  have hc : c ≠ 0 := right_ne_zero_of_mul hg
  refine genSpan_le fun k hk => le_genSpan ?_
  rw [mem_vars_iff_degreeOf_ne_zero] at hk ⊢
  rw [degreeOf_mul_add hf hc]
  omega

/-- A polynomial of larger generator span does not divide a nonzero one of smaller span. -/
theorem not_dvd_of_genSpan_lt {f g : Lambda} (hg : g ≠ 0) (h : genSpan g < genSpan f) :
    ¬ f ∣ g := fun hd => absurd (genSpan_dvd_le hg hd) (not_le.mpr h)

/-- An irreducible polynomial of larger generator span is relatively prime to a nonzero
polynomial of smaller span. -/
theorem isRelPrime_of_genSpan_lt {f g : Lambda} (hf : Irreducible f) (hg : g ≠ 0)
    (h : genSpan g < genSpan f) : IsRelPrime f g :=
  (hf.isRelPrime_iff_not_dvd).mpr (not_dvd_of_genSpan_lt hg h)

/-- If a product of nonzero polynomials has degree one in a generator, one factor is free of it
and the other has degree one. -/
theorem degreeOf_one_split {P₁ P₂ : Lambda} (h₁ : P₁ ≠ 0) (h₂ : P₂ ≠ 0) {R : ℕ+}
    (h : (P₁ * P₂).degreeOf R = 1) :
    (P₁.degreeOf R = 0 ∧ P₂.degreeOf R = 1) ∨ (P₁.degreeOf R = 1 ∧ P₂.degreeOf R = 0) := by
  rw [degreeOf_mul_add h₁ h₂] at h
  omega

/-- **Irreducibility from linearity.**  A polynomial of degree one in the generator `h_R` is
irreducible when no nonunit free of `h_R` divides it, i.e. when it is primitive as a polynomial in
`h_R` over the other generators. -/
theorem irreducible_of_degreeOf_one {P : Lambda} {R : ℕ+} (hP : P.degreeOf R = 1)
    (hprim : ∀ q : Lambda, q ≠ 0 → q.degreeOf R = 0 → q ∣ P → IsUnit q) : Irreducible P := by
  have hP0 : P ≠ 0 := fun h => by simp [h] at hP
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · obtain ⟨c, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 hu
    rw [hc.2, degreeOf_C] at hP
    exact zero_ne_one hP
  · have ha : a ≠ 0 := fun h => hP0 (by rw [hab, h, zero_mul])
    have hb : b ≠ 0 := fun h => hP0 (by rw [hab, h, mul_zero])
    rcases degreeOf_one_split ha hb (hab ▸ hP) with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact Or.inl (hprim a ha h1 ⟨b, hab⟩)
    · exact Or.inr (hprim b hb h2 ⟨a, by rw [hab, mul_comm]⟩)

/-- Free of a generator is the same as supported off it. -/
theorem mem_supported_ne_of_degreeOf_eq_zero {q : Lambda} {R : ℕ+} (h : q.degreeOf R = 0) :
    q ∈ supported ℚ {k : ℕ+ | k ≠ R} := by
  rw [mem_supported]
  intro k hk
  have hk' : k ∈ q.vars := Finset.mem_coe.1 hk
  rw [mem_vars_iff_degreeOf_ne_zero] at hk'
  show k ≠ R
  rintro rfl
  exact hk' h

theorem notMem_vars_of_supported {f : Lambda} {R : ℕ+}
    (h : f ∈ supported ℚ {k : ℕ+ | k ≠ R}) : R ∉ f.vars := fun hR =>
  (mem_supported.1 h (Finset.mem_coe.2 hR)) rfl

/-- **Gauss for a linear polynomial.**  If `a` and `b` are relatively prime and free of `h_R`, no
nonunit free of `h_R` divides `a h_R + b`. -/
theorem free_divisor_unit {a b : Lambda} {R : ℕ+}
    (ha : a ∈ supported ℚ {k : ℕ+ | k ≠ R}) (hb : b ∈ supported ℚ {k : ℕ+ | k ≠ R})
    (hcop : IsRelPrime a b) :
    ∀ q : Lambda, q.degreeOf R = 0 → q ∣ a * X R + b → IsUnit q := by
  intro q hq hd
  have hqs := mem_supported_ne_of_degreeOf_eq_zero hq
  -- `q ∣ a` through the derivative in `h_R`
  have hda : pderiv R (a * X R + b) = a := by
    have h1 : pderiv R a = 0 := pderiv_eq_zero_of_notMem_vars (notMem_vars_of_supported ha)
    have h2 : pderiv R b = 0 := pderiv_eq_zero_of_notMem_vars (notMem_vars_of_supported hb)
    simp [h1, h2]
  have hdq : pderiv R q = 0 :=
    pderiv_eq_zero_of_notMem_vars (notMem_vars_of_supported hqs)
  have hqa : q ∣ a := by
    obtain ⟨c, hc⟩ := hd
    have := congrArg (pderiv R) hc
    rw [hda, Derivation.leibniz, hdq] at this
    simp at this
    exact ⟨_, this⟩
  -- `q ∣ b` by setting `h_R` to zero
  set e : Lambda →ₐ[ℚ] Lambda := aeval (Function.update X R 0) with he
  have hfix : ∀ m ∈ supported ℚ {k : ℕ+ | k ≠ R}, e m = m := fun m hm =>
    aeval_eq_self_of_mem_supported (fun k hk => by simp [Function.update_of_ne hk]) hm
  have hqb : q ∣ b := by
    obtain ⟨c, hc⟩ := hd
    have := congrArg e hc
    have hX : e (X R) = 0 := by simp [he]
    rw [map_add, map_mul, map_mul, hfix a ha, hfix b hb, hfix q hqs, hX] at this
    exact ⟨e c, by simpa using this⟩
  exact hcop hqa hqb

/-- **A linear polynomial with relatively prime coefficients is irreducible.**  For `a ≠ 0` and
`b` free of `h_R` with `a`, `b` relatively prime, `a h_R + b` is irreducible. -/
theorem irreducible_linear {a b : Lambda} {R : ℕ+}
    (ha : a ∈ supported ℚ {k : ℕ+ | k ≠ R}) (hb : b ∈ supported ℚ {k : ℕ+ | k ≠ R})
    (ha0 : a ≠ 0) (hcop : IsRelPrime a b) : Irreducible (a * X R + b) :=
  irreducible_of_degreeOf_one (degreeOf_affine_top ha hb ha0)
    fun q _ hq hd => free_divisor_unit ha hb hcop q hq hd

end SkewRibbonPeriod
