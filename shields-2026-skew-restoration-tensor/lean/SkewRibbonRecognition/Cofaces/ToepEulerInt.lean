-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepEulerInt.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepEulerInt.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepEulerInt.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepEulerHom

/-!
# An Euler pair of integer weight is a monomial

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`: if `ρ θ(P/Q) = w P/Q`
with nonzero polynomials, `ρ > 0` and `w ∈ ℤ` of either sign, then `ρ ∣ w` and `P/Q = c X^m` with
`m = w / ρ ∈ ℤ` and `c ∈ ℚ`.

* `monomial_of_euler_int`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial

/-- **Integer-weight monomial.**  `P X^{m⁻} = c X^{m⁺} Q` with `ρ m = w`. -/
theorem monomial_of_euler_int {P Q : ℚ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) {ρ : ℕ} (hρ : 0 < ρ)
    {w : ℤ} (hE : C (ρ : ℚ) * (theta P * Q - P * theta Q) = C (w : ℚ) * (P * Q)) :
    ∃ (c : ℚ) (m : ℤ), (ρ : ℤ) * m = w ∧ P * X ^ (-m).toNat = C c * X ^ m.toNat * Q := by
  have key : ∀ {P Q : ℚ[X]}, P ≠ 0 → Q ≠ 0 → ∀ {w : ℕ},
      C (ρ : ℚ) * (theta P * Q - P * theta Q) = C (w : ℚ) * (P * Q) →
      ∃ (c : ℚ) (m : ℤ), (ρ : ℤ) * m = w ∧ 0 ≤ m ∧ P = C c * X ^ m.toNat * Q := by
    intro P Q hP hQ w hE
    obtain ⟨α, β, p, q, hp0, hq0, hwn, hmain⟩ := euler_lowest hP hQ hρ hE
    have hαβ : β ≤ α := by
      by_contra h; push_neg at h
      have : ρ * α < ρ * β := Nat.mul_lt_mul_of_pos_left h hρ
      omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hαβ
    refine ⟨p / q, d, ?_, by positivity, ?_⟩
    · have : (ρ : ℤ) * d = w := by
        have h2 : ((w + ρ * β : ℕ) : ℤ) = ((ρ * (β + d) : ℕ) : ℤ) := by rw [hwn]
        push_cast at h2; linarith
      exact this
    · have hXb : (X : ℚ[X]) ^ β ≠ 0 := pow_ne_zero _ X_ne_zero
      apply mul_left_cancel₀ hXb
      have h1 : (C q * C (p / q) : ℚ[X]) = C p := by rw [← C_mul, mul_div_cancel₀ _ hq0]
      have h2 : (X : ℚ[X]) ^ (β + d) = X ^ β * X ^ (d : ℤ).toNat := by
        rw [← pow_add]; simp
      have e : C q * (X ^ β * P) = C q * (X ^ β * (C (p / q) * X ^ (d : ℤ).toNat * Q)) := by
        rw [hmain, h2]
        linear_combination (-(X ^ β * X ^ (d : ℤ).toNat * Q)) * h1
      exact mul_left_cancel₀ (by simpa using hq0) e
  rcases le_or_gt 0 w with hw | hw
  · obtain ⟨c, m, h1, hm, h2⟩ := key hP hQ (w := w.toNat) (by
      rw [show ((w.toNat : ℕ) : ℚ) = (w : ℚ) by exact_mod_cast Int.toNat_of_nonneg hw]; exact hE)
    refine ⟨c, m, by rw [h1]; exact (Int.toNat_of_nonneg hw), ?_⟩
    have : (-m).toNat = 0 := by omega
    rw [this, pow_zero, mul_one, h2]
  · obtain ⟨c, m, h1, hm, h2⟩ := key hQ hP (w := (-w).toNat) (by
      rw [show (((-w).toNat : ℕ) : ℚ) = ((-w : ℤ) : ℚ) by exact_mod_cast Int.toNat_of_nonneg (by omega)]
      rw [Int.cast_neg, map_neg]
      linear_combination (-1 : ℚ[X]) * hE)
    have hc : c ≠ 0 := by
      rintro rfl
      simp at h2; exact hQ h2
    have hn := Int.toNat_of_nonneg (show 0 ≤ -w by omega)
    refine ⟨c⁻¹, -m, by rw [mul_neg, h1]; omega, ?_⟩
    have e1 : (-(-m)).toNat = m.toNat := by simp
    have e2 : (-m).toNat = 0 := by omega
    rw [e1, e2, pow_zero, mul_one, h2]
    have hcc : (C c⁻¹ * C c : ℚ[X]) = 1 := by rw [← C_mul, inv_mul_cancel₀ hc, C_1]
    linear_combination (-(X ^ m.toNat * P)) * hcc

end SkewRibbonRecognition
