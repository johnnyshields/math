-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingStageC2Const.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingStageC2Const.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingStageC2Const.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.RationalField
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Elements of the coordinate field with every partial derivative zero are rational constants

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `app:first-responses`, `ph:gradient`: the
last step of the coherent-degree argument, that a coefficient of the first matrix which depends on
no coordinate is a constant.

* `eq_const_of_pderiv_eq_zero`: a polynomial all of whose partial derivatives vanish is constant.
* `degreeOf_pderiv_lt`: a nonzero partial derivative lowers the degree in its variable.
* `exists_rat_of_partialField_eq_zero`: an element of the rational coordinate field all of whose
  partial derivations vanish is a rational number.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open MvPolynomial

variable {ι : Type*}

/-- A polynomial all of whose partial derivatives vanish is constant. -/
theorem eq_const_of_pderiv_eq_zero (p : MvPolynomial ι ℚ) (h : ∀ i, pderiv i p = 0) :
    p = C (p.coeff 0) := by
  classical
  ext m
  rw [coeff_C]
  by_cases hm : 0 = m
  · subst hm; simp
  · rw [if_neg hm]
    obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hm (Finsupp.ext fun i => (hcon i).symm)
    have hle : Finsupp.single i 1 ≤ m := by
      rw [Finsupp.single_le_iff]; exact Nat.one_le_iff_ne_zero.mpr hi
    have h1 := congrArg (fun p : MvPolynomial ι ℚ => p.coeff (m - Finsupp.single i 1)) (h i)
    simp only [coeff_pderiv, tsub_add_cancel_of_le hle] at h1
    have h0 : (0 : MvPolynomial ι ℚ).coeff (m - Finsupp.single i 1) = 0 := rfl
    rw [h0] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact h2
    · exfalso
      have h3 : (0 : ℚ) < (((m - Finsupp.single i 1 : ι →₀ ℕ) i : ℕ) : ℚ) + 1 := by positivity
      exact h3.ne' h2

/-- A nonzero partial derivative lowers the degree in its variable. -/
theorem degreeOf_pderiv_lt (i : ι) (f : MvPolynomial ι ℚ) (hf : pderiv i f ≠ 0) :
    degreeOf i (pderiv i f) < degreeOf i f := by
  classical
  have hne : (pderiv i f).support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (fun h0 => hf (support_eq_empty.mp h0))
  have hall : ∀ m ∈ (pderiv i f).support, m i + 1 ≤ degreeOf i f := by
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    have h1 : f.coeff (m + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul hm
    have := monomial_le_degreeOf i (mem_support_iff.mpr h1)
    simpa using this
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup _ hne (fun m : ι →₀ ℕ => m i)
  have := hall m hm
  rw [degreeOf_eq_sup i (pderiv i f), hmax]
  omega

variable [DecidableEq ι]

/-- **An element of the rational coordinate field with every partial derivation zero is a
rational number.** -/
theorem exists_rat_of_partialField_eq_zero (x : CoordField ι) (h : ∀ i, partialField i x = 0) :
    ∃ q : ℚ, x = (q : CoordField ι) := by
  let _ : Algebra ℚ (CoordField ι) := OreLocalization.instAlgebra
  set A := MvPolynomial ι ℚ
  set ι' := algebraMap A (CoordField ι) with hι
  set a : A := IsFractionRing.num A x
  set b : A := (IsFractionRing.den A x : A)
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero (IsFractionRing.den A x).2
  have hxd : x = ι' a / ι' b := (IsFractionRing.mk'_num_den' A x).symm
  have hbne : ι' b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A (CoordField ι))).mpr hb0
  have hxb : x * ι' b = ι' a := by rw [hxd]; field_simp
  have hrel : ∀ i, a * pderiv i b = b * pderiv i a := by
    intro i
    have h1 := congrArg (partialField i) hxb
    rw [Derivation.leibniz, h i, partialField_algebraMap, partialField_algebraMap] at h1
    simp only [smul_eq_mul, mul_zero, add_zero] at h1
    apply IsFractionRing.injective A (CoordField ι)
    rw [map_mul, map_mul, ← hι]
    calc ι' a * ι' (pderiv i b) = x * ι' b * ι' (pderiv i b) := by rw [hxb]
      _ = ι' b * (x * ι' (pderiv i b)) := by ring
      _ = ι' b * ι' (pderiv i a) := by rw [show ι' (pderiv i b) = _ from rfl] at h1 ⊢; rw [h1]
  have hdb : ∀ i, pderiv i b = 0 := by
    intro i
    by_contra hne
    have hdvd : b ∣ pderiv i b := by
      have : b ∣ a * pderiv i b := ⟨pderiv i a, hrel i⟩
      exact ((IsFractionRing.num_den_reduced A x).symm).dvd_of_dvd_mul_left this
    obtain ⟨q, hq⟩ := hdvd
    have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hne hq
    have h1 := degreeOf_mul_eq hb0 hq0 (n := i)
    rw [← hq] at h1
    have := degreeOf_pderiv_lt i b hne
    omega
  have hda : ∀ i, pderiv i a = 0 := fun i => by
    have := hrel i
    rw [hdb i, mul_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hb0
  have ha := eq_const_of_pderiv_eq_zero a hda
  have hb := eq_const_of_pderiv_eq_zero b hdb
  obtain ⟨c1, hc1⟩ : ∃ c1, a = C c1 := ⟨_, ha⟩
  obtain ⟨c2, hc2⟩ : ∃ c2, b = C c2 := ⟨_, hb⟩
  refine ⟨c1 / c2, ?_⟩
  rw [hxd, hc1, hc2]
  have e : ∀ q : ℚ, ι' (C q) = (q : CoordField ι) := fun q =>
    eq_ratCast (ι'.comp (C : ℚ →+* A)) q
  have h3 := map_div₀ (ι'.comp (C : ℚ →+* A)) c1 c2
  simp only [RingHom.comp_apply] at h3
  rw [← h3, e]

end SkewRibbonRecognition.Comparison
