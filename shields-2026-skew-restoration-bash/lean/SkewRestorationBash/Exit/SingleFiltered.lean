/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleWeightBind
import SkewRestorationBash.Exit.SingleTriangularIndependence

/-!
# The filtered change of coordinates

Let `Γ_i = θ_i H_i + Q_i(H_{<i})` over a field, with `θ_i ≠ 0` and `Q_i` of grid weight at most
`i + 1` when `H_m` has weight `m + 1`.  Then each `H_i` is a polynomial of grid weight at most
`i + 1` in `Γ_0, …, Γ_i`, and the `Γ_i` are algebraically independent.
-/

namespace SkewRestorationBash

namespace Filtered

open MvPolynomial

/-- The grid weight of the `i`-th overlap raw is `i + 1`. -/
def gridWeight {J : ℕ} : Fin J → ℕ := fun m => (m : ℕ) + 1

/-- Each `H_i` is a polynomial of grid weight at most `i + 1` in the kernel coordinates. -/
theorem filtered_inverse {K : Type*} [Field K] {J : ℕ} (θ : Fin J → K) (hθ : ∀ i, θ i ≠ 0)
    (Q : Fin J → MvPolynomial (Fin J) K) (hQv : ∀ i : Fin J, ∀ m ∈ (Q i).vars, m < i)
    (hQw : ∀ i : Fin J, WDeg.LE gridWeight ((i : ℕ) + 1) (Q i)) :
    ∃ P : Fin J → MvPolynomial (Fin J) K,
      (∀ i : Fin J, WDeg.LE gridWeight ((i : ℕ) + 1) (P i)) ∧
      ∀ i : Fin J, aeval (fun m => (C (θ m) * X m + Q m : MvPolynomial (Fin J) K)) (P i) = X i := by
  classical
  set Γ : Fin J → MvPolynomial (Fin J) K := fun m => C (θ m) * X m + Q m with hΓ
  have key : ∀ n : ℕ, ∃ P : Fin J → MvPolynomial (Fin J) K,
      (∀ i : Fin J, WDeg.LE gridWeight ((i : ℕ) + 1) (P i)) ∧
      (∀ i : Fin J, (i : ℕ) < n → aeval Γ (P i) = X i) ∧
      (∀ i : Fin J, n ≤ (i : ℕ) → P i = X i) := by
    intro n
    induction n with
    | zero =>
      refine ⟨X, fun i => ?_, fun i hi => absurd hi (Nat.not_lt_zero _), fun i _ => rfl⟩
      exact WDeg.X i
    | succ n ih =>
      obtain ⟨P, hPw, hPe, hPx⟩ := ih
      by_cases hn : n < J
      · let i : Fin J := ⟨n, hn⟩
        have hbind : WDeg.LE gridWeight ((i : ℕ) + 1) (bind₁ P (Q i)) :=
          WDeg.bind₁ (hQw i) P hPw
        have hPi : WDeg.LE gridWeight ((i : ℕ) + 1)
            (C (θ i)⁻¹ * (X i - bind₁ P (Q i)) : MvPolynomial (Fin J) K) := by
          have h1 := WDeg.mul (WDeg.C (w := gridWeight) (θ i)⁻¹)
            (WDeg.sub (show WDeg.LE gridWeight ((i : ℕ) + 1) (X i : MvPolynomial (Fin J) K) from
              WDeg.X i) hbind)
          simpa using h1
        have hev : aeval Γ (C (θ i)⁻¹ * (X i - bind₁ P (Q i)) : MvPolynomial (Fin J) K) = X i := by
          rw [map_mul, aeval_C, map_sub, aeval_X, aeval_bind₁]
          have hQe : aeval (fun m => aeval Γ (P m)) (Q i) = Q i := by
            conv_rhs => rw [← aeval_X_left_apply (Q i)]
            rw [aeval_def, aeval_def]
            apply eval₂_congr
            intro m c hm hc
            have hmv : m ∈ (Q i).vars :=
              (MvPolynomial.mem_vars_iff_mem_support (i := m)).mpr ⟨c, MvPolynomial.mem_support_iff.mpr hc, hm⟩
            have hlt : m < i := hQv i m hmv
            exact hPe m (by have := Fin.lt_def.mp hlt; simpa [i] using this)
          rw [hQe]
          simp only [hΓ]
          rw [show C (θ i) * X i + Q i - Q i = C (θ i) * X i by ring, ← mul_assoc]
          rw [MvPolynomial.algebraMap_eq, ← C_mul, inv_mul_cancel₀ (hθ i), C_1, one_mul]
        refine ⟨Function.update P i (C (θ i)⁻¹ * (X i - bind₁ P (Q i))), ?_, ?_, ?_⟩
        · intro j
          by_cases hj : j = i
          · subst hj; simpa using hPi
          · simpa [Function.update_of_ne hj] using hPw j
        · intro j hj
          by_cases hji : j = i
          · subst hji; simpa using hev
          · have : (j : ℕ) < n := by
              have : (j : ℕ) ≠ n := fun h => hji (Fin.ext h)
              omega
            simpa [Function.update_of_ne hji] using hPe j this
        · intro j hj
          have hji : j ≠ i := fun h => by have := congrArg Fin.val h; simp [i] at this; omega
          simpa [Function.update_of_ne hji] using hPx j (by omega)
      · exact ⟨P, hPw, fun j hj => hPe j (by have := j.isLt; omega),
          fun j hj => hPx j (by have := j.isLt; omega)⟩
  obtain ⟨P, hPw, hPe, _⟩ := key J
  exact ⟨P, hPw, fun i => hPe i i.isLt⟩

/-- The kernel coordinates are algebraically independent. -/
theorem filtered_algebraicIndependent {K : Type*} [Field K] {J : ℕ} (θ : Fin J → K)
    (hθ : ∀ i, θ i ≠ 0) (Q : Fin J → MvPolynomial (Fin J) K)
    (hQv : ∀ i : Fin J, ∀ m ∈ (Q i).vars, m < i) :
    AlgebraicIndependent K (fun m : Fin J => (C (θ m) * X m + Q m : MvPolynomial (Fin J) K)) := by
  exact Triangular.triangular_algebraicIndependent (ι := (Fin J)ᵒᵈ) θ hθ Q hQv

end Filtered

end SkewRestorationBash
