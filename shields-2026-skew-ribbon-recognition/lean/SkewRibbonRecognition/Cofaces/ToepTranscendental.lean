/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# An element with a nontrivial scaling weight is transcendental

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:vanishing` ("the neutral fine field
contains the transcendental returned clock"): if a ring endomorphism `φ` of a field `K` of
characteristic zero fixes `ℚ` and `φ x = 2^ρ x` with `ρ ≠ 0` and `x ≠ 0`, then `x` is transcendental
over `ℚ`.  If `m(x) = 0` for a nonzero `m`, then every `2^{kρ} x` is a root of `m`, and these are
infinitely many.

* `transcendental_of_scaling`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial

theorem transcendental_of_scaling {K : Type*} [Field K] [CharZero K] (φ : K →+* K) (x : K)
    (hx0 : x ≠ 0) (ρ : ℕ) (hρ : ρ ≠ 0) (hφ : φ x = (2 : K) ^ ρ * x) :
    Transcendental ℚ x := by
  intro hal
  obtain ⟨m, hm0, hm⟩ := hal
  let ψ : K →ₐ[ℚ] K := φ.toRatAlgHom
  have hψ : ∀ y : K, ψ y = φ y := fun y => rfl
  have h2 : ∀ k : ℕ, aeval ((2 : K) ^ (ρ * k) * x) m = 0 := by
    intro k
    induction k with
    | zero => simpa using hm
    | succ k ih =>
      have e : (2 : K) ^ (ρ * (k + 1)) * x = ψ ((2 : K) ^ (ρ * k) * x) := by
        rw [hψ, map_mul, hφ, map_pow, map_ofNat]
        ring
      rw [e, Polynomial.aeval_algHom_apply, ih, map_zero]
  have hinj : Function.Injective (fun k : ℕ => (2 : K) ^ (ρ * k) * x) := by
    intro a b hab
    simp only at hab
    have h3 : (2 : K) ^ (ρ * a) = (2 : K) ^ (ρ * b) := mul_right_cancel₀ hx0 hab
    have h4 : (2 : ℚ) ^ (ρ * a) = (2 : ℚ) ^ (ρ * b) := by exact_mod_cast h3
    have h5 := Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h4 : 2 ^ (ρ * a) = 2 ^ (ρ * b))
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hρ) h5
  have hroots : Set.Infinite {y : K | aeval y m = 0} :=
    Set.infinite_of_injective_forall_mem hinj h2
  apply hm0
  have := Polynomial.eq_zero_of_infinite_isRoot (m.map (algebraMap ℚ K)) (by
    refine Set.Infinite.mono ?_ hroots
    intro y hy
    simp only [Set.mem_setOf_eq] at hy
    simp only [Set.mem_setOf_eq, Polynomial.IsRoot, Polynomial.eval_map]
    rw [← Polynomial.aeval_def]; exact hy)
  exact (Polynomial.map_eq_zero_iff (algebraMap ℚ K).injective).mp this

end SkewRibbonRecognition
