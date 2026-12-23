/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.NoZeroSMulDivisors.Defs

/-!
# The cutoff equations of the row potential

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, the finite endpoint argument
after `ph:row-potential`, case `τ = 0`: cutoffs `1, …, M - 1` of
`∇S_a + J_{a+1} d_0 + J_a d_1 = 0`, `S_a = ∑_{m ≤ a} J_{a+1-m} T_m`, with `J_1 = 0` and `J_2 ≠ 0`.

The system is triangular in `f_m = ∇T_m + [m = 0] d_0 + [m = 1] d_1`: it forces `f_m = 0` for
`m ≤ M - 2`.  So `∇T_0 = -d_0`, `∇T_1 = -d_1` and `∇T_n = 0` for `2 ≤ n ≤ M - 2`.  The equation
`d_0 = 0` is not a consequence: it needs the separate input `∇T_0 = 0`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Cofaces

open Finset

variable {K V : Type*} [CommRing K] [IsDomain K] [AddCommGroup V] [Module K V]
  [NoZeroSMulDivisors K V]

/-- **The triangular solve of the cutoff equations** in terms of `f_m = e_m + [m=0] d₀ + [m=1] d₁`. -/
theorem cutoff_solve (J : ℕ → K) (hJ1 : J 1 = 0) (hJ2 : J 2 ≠ 0) (M : ℕ) (e : ℕ → V) (d₀ d₁ : V)
    (h : ∀ a, 1 ≤ a → a ≤ M - 1 →
      ∑ m ∈ range (a + 1), J (a + 1 - m) • e m + J (a + 1) • d₀ + J a • d₁ = 0) :
    ∀ m, m + 2 ≤ M →
      e m + (if m = 0 then d₀ else 0) + (if m = 1 then d₁ else 0) = 0 := by
  set f : ℕ → V := fun m => e m + (if m = 0 then d₀ else 0) + (if m = 1 then d₁ else 0) with hf
  have key : ∀ a, 1 ≤ a → a ≤ M - 1 → ∑ m ∈ range (a + 1), J (a + 1 - m) • f m = 0 := by
    intro a ha1 haM
    have h0 := h a ha1 haM
    have : ∑ m ∈ range (a + 1), J (a + 1 - m) • f m =
        ∑ m ∈ range (a + 1), J (a + 1 - m) • e m + J (a + 1) • d₀ + J a • d₁ := by
      simp only [hf, smul_add, sum_add_distrib]
      congr 1
      · congr 1
        rw [sum_eq_single 0]
        · simp
        · intro b _ hb; simp [hb]
        · intro hn; exact absurd (mem_range.mpr (by omega)) hn
      · rw [sum_eq_single 1]
        · have : a + 1 - 1 = a := by omega
          simp [this]
        · intro b _ hb; simp [hb]
        · intro hn; exact absurd (mem_range.mpr (by omega)) hn
    rw [this]; exact h0
  show ∀ m, m + 2 ≤ M → f m = 0
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have hk := key (m + 1) (by omega) (by omega)
    rw [sum_range_succ, sum_range_succ] at hk
    have hz : ∑ x ∈ range m, J (m + 1 + 1 - x) • f x = 0 :=
      sum_eq_zero fun x hx => by
        rw [ih x (mem_range.mp hx) (by have := mem_range.mp hx; omega), smul_zero]
    have e2 : m + 1 + 1 - m = 2 := by omega
    have e1 : m + 1 + 1 - (m + 1) = 1 := by omega
    rw [hz, zero_add, e2, e1, hJ1, zero_smul, add_zero] at hk
    exact (smul_eq_zero.mp hk).resolve_left hJ2

/-- The consequences stated in the paper's form. -/
theorem cutoff_values (J : ℕ → K) (hJ1 : J 1 = 0) (hJ2 : J 2 ≠ 0) (M : ℕ) (e : ℕ → V)
    (d₀ d₁ : V)
    (h : ∀ a, 1 ≤ a → a ≤ M - 1 →
      ∑ m ∈ range (a + 1), J (a + 1 - m) • e m + J (a + 1) • d₀ + J a • d₁ = 0) :
    (2 ≤ M → e 0 = -d₀) ∧ (3 ≤ M → e 1 = -d₁) ∧ ∀ n, 2 ≤ n → n + 2 ≤ M → e n = 0 := by
  have s := cutoff_solve J hJ1 hJ2 M e d₀ d₁ h
  refine ⟨fun hM => ?_, fun hM => ?_, fun n hn hnM => ?_⟩
  · have := s 0 (by omega); simp at this; exact eq_neg_of_add_eq_zero_left this
  · have := s 1 (by omega); simp at this; exact eq_neg_of_add_eq_zero_left this
  · have := s n hnM
    simpa [show n ≠ 0 by omega, show n ≠ 1 by omega] using this

end SkewRibbonRecognition.Cofaces
