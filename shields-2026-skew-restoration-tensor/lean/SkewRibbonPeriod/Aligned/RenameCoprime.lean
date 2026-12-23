-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/RenameCoprime.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/RenameCoprime.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/RenameCoprime.lean (dependency closure of the cell admission)
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Renaming along an injective map preserves relative primality

Supports `prop:full-image` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`).

A divisor of a polynomial in the image of `rename e` involves only variables in the range of `e`,
so it and its cofactor are themselves renamed polynomials.  Hence a common divisor of two renamed
polynomials is the rename of a common divisor.

Sorry-free.
-/

namespace SkewRibbonPeriod

open MvPolynomial

variable {σ τ : Type*} {e : σ → τ}

/-- A factor of a nonzero polynomial involves only variables of the product. -/
theorem vars_subset_of_mul {a b : MvPolynomial τ ℚ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a.vars ⊆ (a * b).vars := by
  classical
  intro k hk
  rw [mem_vars_iff_degreeOf_ne_zero] at hk ⊢
  rw [degreeOf_mul_eq ha hb]
  omega

/-- A divisor of a renamed nonzero polynomial is renamed, with a renamed cofactor. -/
theorem exists_rename_of_dvd (he : Function.Injective e) {f : MvPolynomial σ ℚ}
    (hf : rename e f ≠ 0) {d : MvPolynomial τ ℚ} (hd : d ∣ rename e f) :
    ∃ d' : MvPolynomial σ ℚ, d = rename e d' ∧ d' ∣ f := by
  classical
  obtain ⟨h, hh⟩ := hd
  have hd0 : d ≠ 0 := left_ne_zero_of_mul (hh ▸ hf)
  have hh0 : h ≠ 0 := right_ne_zero_of_mul (hh ▸ hf)
  have hrange : ∀ {x : MvPolynomial τ ℚ}, x.vars ⊆ (rename e f).vars → ↑x.vars ⊆ Set.range e := by
    intro x hx k hk
    have := vars_rename e f (hx hk)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 this
    exact ⟨j, rfl⟩
  have hv1 : d.vars ⊆ (rename e f).vars := by
    rw [hh]; exact vars_subset_of_mul hd0 hh0
  have hv2 : h.vars ⊆ (rename e f).vars := by
    rw [hh, mul_comm]; exact vars_subset_of_mul hh0 hd0
  obtain ⟨d', hd'⟩ := exists_rename_eq_of_vars_subset_range d e he (hrange hv1)
  obtain ⟨h', hh'⟩ := exists_rename_eq_of_vars_subset_range h e he (hrange hv2)
  refine ⟨d', hd'.symm, h', ?_⟩
  apply rename_injective e he
  rw [map_mul, hd', hh', ← hh]

/-- Renaming along an injective map preserves relative primality. -/
theorem isRelPrime_rename (he : Function.Injective e) {f g : MvPolynomial σ ℚ}
    (h : IsRelPrime f g) : IsRelPrime (rename e f) (rename e g) := by
  intro d hdf hdg
  by_cases hf : rename e f = 0
  · have hf0 : f = 0 := (rename_injective e he).eq_iff.1 (by simpa using hf)
    subst hf0
    have hg : IsUnit g := isRelPrime_zero_left.1 h
    have : IsUnit (rename e g) := hg.map _
    exact isUnit_of_dvd_unit hdg this
  · obtain ⟨d', rfl, hd'f⟩ := exists_rename_of_dvd he hf hdf
    by_cases hg : rename e g = 0
    · have hg0 : g = 0 := (rename_injective e he).eq_iff.1 (by simpa using hg)
      subst hg0
      have hf1 : IsUnit f := isRelPrime_zero_left.1 h.symm
      exact (isUnit_of_dvd_unit hd'f hf1).map _
    · obtain ⟨d'', hd''eq, hd'g⟩ := exists_rename_of_dvd he hg hdg
      have : d' = d'' := (rename_injective e he) hd''eq
      subst this
      exact (h hd'f hd'g).map _

end SkewRibbonPeriod
