-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Specialize.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Specialize.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Specialize.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Faithful.PivotSubstitution
import SkewRibbonPeriod.Aligned.TriangularEquiv
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Specializing the non-pivot generators

Supports `prop:full-image` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`).

`spec p w t` sends the pivot generator `h_{jp+w}` to `h_j` and every non-pivot generator `h_k` to
the rational `t k`.  A polynomial using only generators below the period becomes the constant
`eval t`, and one supported below the pivot `h_{jp+w}` becomes one supported below `h_j`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing MvPolynomial

variable (p : ℕ+) (w : ℕ)

open Classical in
/-- The specialization of the non-pivot generators at the point `t`, renumbering the pivots. -/
noncomputable def spec (t : ℕ+ → ℚ) : Lambda →ₐ[ℚ] Lambda :=
  aeval fun k => if h : ∃ j, pv p w j = k then X h.choose else C (t k)

theorem spec_pv (t : ℕ+ → ℚ) (j : ℕ+) : spec p w t (X (pv p w j)) = X j := by
  classical
  have h : ∃ i, pv p w i = pv p w j := ⟨j, rfl⟩
  have : h.choose = j := pv_injective p w h.choose_spec
  simp [spec, h, this]

theorem spec_nonpivot (t : ℕ+ → ℚ) {k : ℕ+} (hk : ¬ ∃ j, pv p w j = k) :
    spec p w t (X k) = C (t k) := by
  classical
  simp [spec, hk]

theorem not_pivot_of_lt {k : ℕ+} (hk : (k : ℕ) < p) : ¬ ∃ j, pv p w j = k := by
  rintro ⟨j, rfl⟩
  have := le_pv p w j
  omega

/-- A polynomial in the generators below the period becomes a rational constant. -/
theorem spec_low (t : ℕ+ → ℚ) {f : Lambda} (hf : f ∈ supported ℚ {k : ℕ+ | (k : ℕ) < p}) :
    spec p w t f = C (eval t f) :=
  aeval_eq_C_eval_of_mem_supported t (fun k hk => by
    have := spec_nonpivot p w t (not_pivot_of_lt p w hk)
    simpa [spec] using this) hf

/-- Specialization maps polynomials below a pivot to polynomials below the renumbered pivot. -/
theorem spec_supported_lt (t : ℕ+ → ℚ) {j : ℕ+} {f : Lambda}
    (hf : f ∈ supported ℚ {k : ℕ+ | k < pv p w j}) :
    spec p w t f ∈ supported ℚ {i : ℕ+ | i < j} := by
  classical
  have hle : supported ℚ {k : ℕ+ | k < pv p w j} ≤
      (supported ℚ {i : ℕ+ | i < j}).comap (spec p w t) := by
    rw [supported_eq_adjoin_X, Algebra.adjoin_le_iff]
    rintro _ ⟨k, hk, rfl⟩
    change spec p w t (X k) ∈ supported ℚ {i : ℕ+ | i < j}
    by_cases h : ∃ i, pv p w i = k
    · obtain ⟨i, rfl⟩ := h
      rw [spec_pv]
      refine (X_mem_supported (R := ℚ)).2 ?_
      have hk' : ((pv p w i : ℕ+) : ℕ) < ((pv p w j : ℕ+) : ℕ) := hk
      simp only [pv_coe] at hk'
      have hp := p.pos
      have : (i : ℕ) < j := by
        by_contra hc
        push Not at hc
        have : (j : ℕ) * p ≤ (i : ℕ) * p := Nat.mul_le_mul_right _ hc
        omega
      exact_mod_cast this
    · rw [spec_nonpivot p w t h]
      exact Subalgebra.algebraMap_mem _ _
  exact hle hf

/-- The chain rule for the specialization: differentiating in a renumbered pivot. -/
theorem pderiv_spec (t : ℕ+ → ℚ) (j₀ : ℕ+) (f : Lambda) :
    pderiv j₀ (spec p w t f) = spec p w t (pderiv (pv p w j₀) f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f k hf =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, hf, map_add]
    simp only [smul_eq_mul, map_mul]
    by_cases h : ∃ i, pv p w i = k
    · obtain ⟨i, rfl⟩ := h
      rw [spec_pv]
      simp only [pderiv_X]
      by_cases hi : j₀ = i
      · subst hi; simp
      · have : pv p w j₀ ≠ pv p w i := fun e => hi (pv_injective p w e)
        simp [hi, this]
    · rw [spec_nonpivot p w t h]
      have : pv p w j₀ ≠ k := fun e => h ⟨j₀, e⟩
      simp [this]

/-- In characteristic zero, a polynomial with vanishing derivative in a variable is free of it. -/
theorem degreeOf_eq_zero_of_pderiv_eq_zero {f : Lambda} {i : ℕ+} (h : pderiv i f = 0) :
    f.degreeOf i = 0 := by
  classical
  by_contra hne
  have hv : i ∈ f.vars := mem_vars_iff_degreeOf_ne_zero.2 hne
  obtain ⟨m, hm, him⟩ := (mem_vars_iff_mem_support i).1 hv
  have hmi : 1 ≤ m i := by
    have : i ∈ m.support := him
    have := Finsupp.mem_support_iff.1 this
    omega
  have hle : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.2 hmi
  have hc := coeff_pderiv (i := i) f (m - Finsupp.single i 1)
  rw [h, tsub_add_cancel_of_le hle] at hc
  rw [MvPolynomial.coeff_zero] at hc
  have h1 : f.coeff m ≠ 0 := mem_support_iff.1 hm
  have h2 : ((((m - Finsupp.single i 1 : ℕ+ →₀ ℕ) i : ℕ) : ℚ) + 1) ≠ 0 := by positivity
  exact mul_ne_zero h1 h2 hc.symm

end SkewRibbonPeriod
