/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Form.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.Truncated

/-!
# The residue form on the head algebra

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, `eq:form`).

On `R = K[z]/z^(w+1)` the functional is `ρ(x) = [z^w] (W x)` for a series `W`, and the form is
`(x, y) = ρ(x y)`.  A product `x y` enters `ρ` only through its coefficients of degree at most
`w`, so `ρ` is well defined on `R`.  The form is nondegenerate when `W(0) ≠ 0` (the paper has
`W(0) = 1`): `rho_form_nondegenerate`.  It is symmetric (`rho_form_comm`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Finset

variable {K : Type*} [Field K]

/-- `ρ(x) = [z^w] (W x)`. -/
noncomputable def rho (w : ℕ) (W x : K⟦X⟧) : K := coeff w (W * x)

/-- `ρ` of a product depends on the factors only modulo `z^(w+1)`. -/
theorem rho_congr (w : ℕ) (W : K⟦X⟧) {x x' : K⟦X⟧} (h : ∀ k ≤ w, coeff k x = coeff k x') :
    rho w W x = rho w W x' := by
  unfold rho
  have : ∀ n ≤ w, coeff n (W * x) = coeff n (W * x') := fun n hn => by
    rw [coeff_mul, coeff_mul]
    exact Finset.sum_congr rfl fun p hp => by
      rw [mem_antidiagonal] at hp
      rw [h p.2 (by omega)]
  exact this w le_rfl

theorem rho_form_comm (w : ℕ) (W x y : K⟦X⟧) : rho w W (x * y) = rho w W (y * x) := by
  rw [mul_comm x y]

/-- **The form `(x, y) = ρ(x y)` is nondegenerate** when `W(0) ≠ 0`: an element `x` of `R` pairing
to zero with every `y` has vanishing coefficients in degrees `0, …, w`. -/
theorem rho_form_nondegenerate (w : ℕ) {W : K⟦X⟧} (hW : constantCoeff W ≠ 0) {x : K⟦X⟧}
    (hx : ∀ y : K⟦X⟧, rho w W (x * y) = 0) : ∀ k ≤ w, coeff k x = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have h := hx (X ^ (w - k))
    unfold rho at h
    have hle : w - k ≤ w := Nat.sub_le w k
    rw [show W * (x * X ^ (w - k)) = (W * x) * X ^ (w - k) by ring, coeff_mul_X_pow'] at h
    simp only [hle, ↓reduceIte, show w - (w - k) = k by omega] at h
    rw [coeff_mul] at h
    rw [Finset.sum_eq_single (0, k)] at h
    · simp only [coeff_zero_eq_constantCoeff_apply] at h
      exact (mul_eq_zero.mp h).resolve_left hW
    · intro p hp hne
      rw [mem_antidiagonal] at hp
      have : p.2 < k := by
        by_contra hlt
        exact hne (Prod.ext (by omega) (by omega))
      rw [ih p.2 this (by omega), mul_zero]
    · intro h0; exact absurd (mem_antidiagonal.mpr (by simp)) h0

end SkewRestorationClock.Operators
