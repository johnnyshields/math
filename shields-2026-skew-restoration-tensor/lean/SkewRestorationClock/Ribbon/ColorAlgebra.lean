/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/ColorAlgebra.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.PoleValuation

/-!
# Associated linear forms in the top letter

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`): "different connected functions give nonassociate primes", and
«Ribbon outers and stationary private intervals» (`sec:ribbon-outer`, `lem:threshold`): a color is a
connected whole function, determined up to a constant.

Let `p = a h_ℓ + R` with `a ≠ 0` and `a`, `R` free of `h_ℓ`, all letters at most `ℓ`.  Then
`pderiv ℓ p = a` (`pderiv_linear`) and `ℓ ∈ vars p`.  If `p` and `q = a' h_{ℓ'} + R'` of the same
kind are associates then `ℓ = ℓ'` (`assoc_top_eq`) and `q = κ p`, `a' = κ a`, `R' = κ R` with `κ` a
nonzero rational (`assoc_linear`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing MvPolynomial

/-- `p = a h_ℓ + R`, `a ≠ 0`, `a`, `R` free of `h_ℓ` and of the letters above `ℓ`. -/
structure LinForm (ℓ : ℕ+) (p a R : Lambda) : Prop where
  eq : p = a * X ℓ + R
  ne : a ≠ 0
  fa : ℓ ∉ a.vars
  fR : ℓ ∉ R.vars
  lea : ∀ k ∈ a.vars, k < ℓ
  le : ∀ k ∈ p.vars, k ≤ ℓ

theorem pderiv_linear {ℓ : ℕ+} {p a R : Lambda} (h : LinForm ℓ p a R) : pderiv ℓ p = a := by
  rw [h.eq, map_add, pderiv_mul, pderiv_X_self, pderiv_eq_zero_of_notMem_vars h.fa,
    pderiv_eq_zero_of_notMem_vars h.fR]
  simp

theorem LinForm.mem_vars {ℓ : ℕ+} {p a R : Lambda} (h : LinForm ℓ p a R) : ℓ ∈ p.vars := by
  by_contra hn
  have := pderiv_eq_zero_of_notMem_vars hn
  rw [pderiv_linear h] at this
  exact h.ne this

/-- An associate is a rational multiple. -/
theorem assoc_const {p q : Lambda} (hass : Associated p q) :
    ∃ κ : ℚ, κ ≠ 0 ∧ q = C κ * p := by
  obtain ⟨u, hu⟩ := hass
  obtain ⟨κ, hκu, hκ⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced (P := (u : Lambda))).mp u.isUnit
  refine ⟨κ, isUnit_iff_ne_zero.mp hκu, ?_⟩
  rw [← hu, hκ, mul_comm]

theorem vars_const_mul {p : Lambda} {κ : ℚ} (hκ : κ ≠ 0) :
    (C κ * p).vars = p.vars := by
  apply Finset.Subset.antisymm
  · intro k hk
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul (C κ) p hk) with h | h
    · simp at h
    · exact h
  · intro k hk
    have hp : p = C κ⁻¹ * (C κ * p) := by
      rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hκ, C_1, one_mul]
    rw [hp] at hk
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul (C κ⁻¹) (C κ * p) hk) with h | h
    · simp at h
    · exact h

/-- Associated linear forms have the same top letter. -/
theorem assoc_top_eq {ℓ ℓ' : ℕ+} {p a R q a' R' : Lambda} (h : LinForm ℓ p a R)
    (h' : LinForm ℓ' q a' R') (hass : Associated p q) : ℓ = ℓ' := by
  obtain ⟨κ, hκ, hq⟩ := assoc_const hass
  have hv : q.vars = p.vars := by rw [hq, vars_const_mul hκ]
  have h1 : ℓ ≤ ℓ' := h'.le ℓ (by rw [hv]; exact h.mem_vars)
  have h2 : ℓ' ≤ ℓ := h.le ℓ' (by rw [← hv]; exact h'.mem_vars)
  exact le_antisymm h1 h2

/-- Associated linear forms in the same letter are rational multiples coefficientwise. -/
theorem assoc_linear {ℓ : ℕ+} {p a R q a' R' : Lambda} (h : LinForm ℓ p a R)
    (h' : LinForm ℓ q a' R') (hass : Associated p q) :
    ∃ κ : ℚ, κ ≠ 0 ∧ q = C κ * p ∧ a' = C κ * a ∧ R' = C κ * R := by
  obtain ⟨κ, hκ, hq⟩ := assoc_const hass
  refine ⟨κ, hκ, hq, ?_, ?_⟩
  · rw [← pderiv_linear h', hq, pderiv_mul, pderiv_C, pderiv_linear h]; simp
  · have ha : a' = C κ * a := by
      rw [← pderiv_linear h', hq, pderiv_mul, pderiv_C, pderiv_linear h]; simp
    have : R' = q - a' * X ℓ := by rw [h'.eq]; ring
    rw [this, hq, ha, h.eq]; ring

end SkewRestorationClock.Ribbon
