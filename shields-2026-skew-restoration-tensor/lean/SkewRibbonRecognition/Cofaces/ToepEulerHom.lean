-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepEulerHom.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepEulerHom.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepEulerHom.lean (dependency closure of the cell admission)
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic

/-!
# The Euler relation of a rational function of one variable is its homogeneity relation

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:vanishing`: a quotient `P/Q` of
polynomials in `ϑ` with `ρ ϑ (P/Q)' = w (P/Q)` satisfies the scaling relation
`P(2^ρ ϑ) Q(ϑ) = 2^w P(ϑ) Q(2^ρ ϑ)`.

* `hhom_of_euler`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial

section

/-- The coefficient of `X^(a+b)` in a product of two polynomials vanishing below `a` and below
`b`. -/
theorem coeff_mul_lowest {A B : ℚ[X]} {a b : ℕ} (hA : ∀ i, i < a → A.coeff i = 0)
    (hB : ∀ j, j < b → B.coeff j = 0) : (A * B).coeff (a + b) = A.coeff a * B.coeff b := by
  rw [coeff_mul, Finset.sum_eq_single (a, b)]
  · intro p hp hne
    rw [Finset.mem_antidiagonal] at hp
    rcases lt_trichotomy p.1 a with h | h | h
    · rw [hA _ h, zero_mul]
    · have : p.2 ≠ b := fun e => hne (Prod.ext h e)
      have : p.2 < b := by omega
      rw [hB _ this, mul_zero]
    · have : p.2 < b := by omega
      rw [hB _ this, mul_zero]
  · intro h; exact absurd (Finset.mem_antidiagonal.mpr (rfl : (a, b).1 + (a, b).2 = a + b)) h

/-- The operator `θ = X d/dX`. -/
noncomputable def theta (P : ℚ[X]) : ℚ[X] := X * derivative P

theorem coeff_theta (P : ℚ[X]) (n : ℕ) : (theta P).coeff n = n * P.coeff n := by
  unfold theta
  rcases n with _ | n
  · simp
  · rw [coeff_X_mul, coeff_derivative]; push_cast; ring

theorem theta_X_pow_mul (n : ℕ) (P : ℚ[X]) :
    theta (X ^ n * P) = C (n : ℚ) * (X ^ n * P) + X ^ n * theta P := by
  ext m
  rw [coeff_theta, coeff_add, coeff_C_mul]
  simp only [coeff_X_pow_mul', coeff_theta]
  by_cases h : n ≤ m
  · rw [if_pos h, if_pos h]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]; push_cast; ring
  · rw [if_neg h, if_neg h]; simp

theorem theta_C_mul (a : ℚ) (P : ℚ[X]) : theta (C a * P) = C a * theta P := by
  unfold theta; rw [derivative_C_mul]; ring

theorem theta_sub (A B : ℚ[X]) : theta (A - B) = theta A - theta B := by
  unfold theta; rw [derivative_sub]; ring

/-- **The lowest terms of an Euler pair.**  If `ρ θ(P/Q) = w P/Q` then `w + ρ β = ρ α` for the orders
`α, β` of `P, Q` at `0` and `q X^β P = p X^α Q` for their lowest coefficients. -/
theorem euler_lowest {P Q : ℚ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) {ρ w : ℕ} (hρ : 0 < ρ)
    (hE : C (ρ : ℚ) * (theta P * Q - P * theta Q) = C (w : ℚ) * (P * Q)) :
    ∃ (α β : ℕ) (p q : ℚ), p ≠ 0 ∧ q ≠ 0 ∧ w + ρ * β = ρ * α ∧
      C q * (X ^ β * P) = C p * (X ^ α * Q) := by
  classical
  set α := P.natTrailingDegree with hα
  set β := Q.natTrailingDegree with hβ
  set p := P.coeff α with hp
  set q := Q.coeff β with hq
  have hp0 : p ≠ 0 := by
    have := trailingCoeff_nonzero_iff_nonzero.mpr hP
    exact this
  have hq0 : q ≠ 0 := trailingCoeff_nonzero_iff_nonzero.mpr hQ
  have hPlow : ∀ i, i < α → P.coeff i = 0 := fun i hi => coeff_eq_zero_of_lt_natTrailingDegree hi
  have hQlow : ∀ j, j < β → Q.coeff j = 0 := fun j hj => coeff_eq_zero_of_lt_natTrailingDegree hj
  have hthP : ∀ i, i < α → (theta P).coeff i = 0 := fun i hi => by
    rw [coeff_theta, hPlow i hi, mul_zero]
  have hthQ : ∀ j, j < β → (theta Q).coeff j = 0 := fun j hj => by
    rw [coeff_theta, hQlow j hj, mul_zero]
  -- the exponent relation
  have hw : (w : ℚ) = ρ * (α - β) := by
    have h1 := congrArg (fun A => A.coeff (α + β)) hE
    simp only [coeff_C_mul, coeff_sub] at h1
    rw [coeff_mul_lowest hthP hQlow, coeff_mul_lowest hPlow hthQ, coeff_mul_lowest hPlow hQlow,
      coeff_theta, coeff_theta] at h1
    have hpq : p * q ≠ 0 := mul_ne_zero hp0 hq0
    apply mul_right_cancel₀ hpq
    simp only [hp, hq] at h1 ⊢
    linear_combination -h1
  have hwn : w + ρ * β = ρ * α := by
    have : ((w + ρ * β : ℕ) : ℚ) = ((ρ * α : ℕ) : ℚ) := by push_cast; rw [hw]; ring
    exact_mod_cast this
  -- U and V
  set U := X ^ β * P with hU
  set V := X ^ α * Q with hV
  have hUlow : ∀ i, i < α + β → U.coeff i = 0 := fun i hi => by
    rw [hU, coeff_X_pow_mul']; split_ifs with h
    · exact hPlow _ (by omega)
    · rfl
  have hVlow : ∀ i, i < α + β → V.coeff i = 0 := fun i hi => by
    rw [hV, coeff_X_pow_mul']; split_ifs with h
    · exact hQlow _ (by omega)
    · rfl
  have hUc : U.coeff (α + β) = p := by
    rw [hU, coeff_X_pow_mul', if_pos (by omega)]; congr 1; omega
  have hVc : V.coeff (α + β) = q := by
    rw [hV, coeff_X_pow_mul', if_pos (by omega)]; congr 1; omega
  have hθ : theta U * V = U * theta V := by
    have e1 := theta_X_pow_mul β P
    have e2 := theta_X_pow_mul α Q
    have hCw : (C (w : ℚ) : ℚ[X]) = C (ρ : ℚ) * (C (α : ℚ) - C (β : ℚ)) := by
      rw [hw, ← C_sub, C_mul]
    have hρ0 : (C (ρ : ℚ) : ℚ[X]) ≠ 0 := by
      simpa using (Nat.pos_iff_ne_zero.mp hρ)
    apply mul_left_cancel₀ hρ0
    rw [← hU] at e1; rw [← hV] at e2
    rw [e1, e2]
    linear_combination (X ^ (α + β)) * hE + (X ^ (α + β) * P * Q) * hCw
  -- R = q U - p V vanishes
  set R := C q * U - C p * V with hR
  have hRθ : theta R * V = R * theta V := by
    rw [hR, theta_sub, theta_C_mul, theta_C_mul]
    linear_combination (C q) * hθ
  have hR0 : R = 0 := by
    by_contra hne
    set γ' := R.natTrailingDegree with hγ'
    set r := R.coeff γ' with hr
    have hr0 : r ≠ 0 := trailingCoeff_nonzero_iff_nonzero.mpr hne
    have hRlow : ∀ i, i < γ' → R.coeff i = 0 := fun i hi => coeff_eq_zero_of_lt_natTrailingDegree hi
    have hγ : α + β ≤ γ' := by
      by_contra hlt
      push_neg at hlt
      apply hr0
      rw [hr, hR, coeff_sub, coeff_C_mul, coeff_C_mul, hUlow _ hlt, hVlow _ hlt]; simp
    have hγne : α + β ≠ γ' := by
      intro h
      apply hr0
      rw [hr, ← h, hR, coeff_sub, coeff_C_mul, coeff_C_mul, hUc, hVc]; ring
    have hlt : α + β < γ' := lt_of_le_of_ne hγ hγne
    have hthR : ∀ i, i < γ' → (theta R).coeff i = 0 := fun i hi => by
      rw [coeff_theta, hRlow i hi, mul_zero]
    have hthV : ∀ j, j < α + β → (theta V).coeff j = 0 := fun j hj => by
      rw [coeff_theta, hVlow j hj, mul_zero]
    have h1 := congrArg (fun A => A.coeff (γ' + (α + β))) hRθ
    rw [coeff_mul_lowest hthR hVlow, coeff_mul_lowest hRlow hthV, coeff_theta, coeff_theta, hVc] at h1
    have : ((γ' : ℚ) - (α + β : ℕ)) * (r * q) = 0 := by
      simp only [hr] at h1 ⊢; push_cast at h1 ⊢; linear_combination h1
    rcases mul_eq_zero.mp this with h | h
    · have : (γ' : ℚ) = ((α + β : ℕ) : ℚ) := by linarith
      exact hγne (by exact_mod_cast this.symm)
    · exact mul_ne_zero hr0 hq0 h
  have hmain : C q * (X ^ β * P) = C p * (X ^ α * Q) := by
    have := sub_eq_zero.mp hR0
    exact this
  exact ⟨α, β, p, q, hp0, hq0, hwn, hmain⟩

/-- **The Euler relation gives the homogeneity relation.**  If `ρ ϑ (P/Q)' = w (P/Q)` for nonzero
polynomials `P, Q`, then `P(2^ρ ϑ) Q(ϑ) = 2^w P(ϑ) Q(2^ρ ϑ)`. -/
theorem hhom_of_euler {P Q : ℚ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) {ρ w : ℕ} (hρ : 0 < ρ)
    (hE : C (ρ : ℚ) * (theta P * Q - P * theta Q) = C (w : ℚ) * (P * Q)) :
    P.comp (C ((2 : ℚ) ^ ρ) * X) * Q = C ((2 : ℚ) ^ w) * P * Q.comp (C ((2 : ℚ) ^ ρ) * X) := by
  classical
  obtain ⟨α, β, p, q, hp0, hq0, hwn, hmain⟩ := euler_lowest hP hQ hρ hE
  -- compose with `c X`
  set c : ℚ := (2 : ℚ) ^ ρ with hc
  set Y : ℚ[X] := C c * X with hY
  have hcomp := congrArg (fun A => A.comp Y) hmain
  simp only [mul_comp, C_comp, pow_comp, X_comp] at hcomp
  clear_value Y c
  have hcβ : (C c : ℚ[X]) ^ β * X ^ β = Y ^ β := by rw [hY, mul_pow]
  have hdc : (2 : ℚ) ^ w * c ^ β = c ^ α := by
    rw [hc, ← pow_mul, ← pow_add, ← pow_mul]; congr 1
  have hdc' : (C ((2 : ℚ) ^ w) : ℚ[X]) * C c ^ β = C c ^ α := by
    rw [← C_pow, ← C_pow, ← C_mul, hdc]
  have hc0 : c ≠ 0 := by rw [hc]; positivity
  have hX0 : (C q * (C c ^ β * X ^ β) : ℚ[X]) ≠ 0 := by
    have : (C q * (C c ^ β * X ^ β) : ℚ[X]) = C (q * c ^ β) * X ^ β := by
      rw [map_mul, map_pow]; ring
    rw [this]
    exact mul_ne_zero (by simpa using mul_ne_zero hq0 (pow_ne_zero _ hc0)) (pow_ne_zero _ X_ne_zero)
  have E1 : C q * ((C c * X) ^ β * P.comp Y) = C p * ((C c * X) ^ α * Q.comp Y) := by
    simpa [hY] using hcomp
  apply mul_left_cancel₀ hX0
  linear_combination Q * E1 - (C ((2 : ℚ) ^ w) * C c ^ β * Q.comp Y) * hmain
    - (C p * X ^ α * Q * Q.comp Y) * hdc'

/-- **A positive weight makes the Euler pair a monomial.**  If `ρ θ(P/Q) = w P/Q` with `w > 0`, then
`P = c X^m Q` with `m > 0`. -/
theorem monomial_of_euler {P Q : ℚ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) {ρ w : ℕ} (hρ : 0 < ρ)
    (hw : 0 < w) (hE : C (ρ : ℚ) * (theta P * Q - P * theta Q) = C (w : ℚ) * (P * Q)) :
    ∃ (c : ℚ) (m : ℕ), 0 < m ∧ P = C c * X ^ m * Q := by
  obtain ⟨α, β, p, q, hp0, hq0, hwn, hmain⟩ := euler_lowest hP hQ hρ hE
  have hαβ : β < α := by
    by_contra h
    push_neg at h
    have : ρ * α ≤ ρ * β := Nat.mul_le_mul_left ρ h
    omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hαβ
  refine ⟨p / q, m + 1, Nat.succ_pos m, ?_⟩
  have hXb : (X : ℚ[X]) ^ β ≠ 0 := pow_ne_zero _ X_ne_zero
  apply mul_left_cancel₀ hXb
  have e : C q * (X ^ β * P) = C q * (X ^ β * (C (p / q) * X ^ (m + 1) * Q)) := by
    rw [hmain]
    have : (C (p / q) : ℚ[X]) * C q = C p := by rw [← C_mul, div_mul_cancel₀ _ hq0]
    have hx : (X : ℚ[X]) ^ (β + m + 1) = X ^ β * X ^ (m + 1) := by rw [← pow_add]; congr 1
    rw [hx]
    linear_combination (-(X ^ β * X ^ (m + 1) * Q)) * this
  exact mul_left_cancel₀ (by simpa using hq0) e

end

end SkewRibbonRecognition
