/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# Pole orders in the zero-target exchange

In the exchange of the current heads at the two ends, the difference of the responses at one end is
minus the difference at the other.  Both differences have a pole of exact order at the selected
prime, so the orders agree: the head in the context of strictly larger background multiplicity
cannot change.
-/

namespace SkewRestorationBash

namespace Zero

/-- Two quotients with exact poles of orders `m₁`, `m₂` at a prime `g` that cancel have equal
orders. -/
theorem pole_orders_agree {R : Type*} [CommRing R] [IsDomain R] {g X₁ X₂ E₁ E₂ : R}
    (hg : Prime g) (m₁ m₂ : ℕ) (hX₁ : ¬ g ∣ X₁) (hX₂ : ¬ g ∣ X₂) (hE₁ : ¬ g ∣ E₁)
    (hE₂ : ¬ g ∣ E₂) (h : X₁ * (g ^ m₂ * E₂) + X₂ * (g ^ m₁ * E₁) = 0) : m₁ = m₂ := by
  have key : ∀ {a b : ℕ} {Y₁ Y₂ F₁ F₂ : R}, a < b → ¬ g ∣ Y₂ → ¬ g ∣ F₁ →
      Y₁ * (g ^ b * F₂) + Y₂ * (g ^ a * F₁) = 0 → False := by
    intro a b Y₁ Y₂ F₁ F₂ hab hY₂ hF₁ hh
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
    have hga : g ^ a ≠ 0 := pow_ne_zero _ hg.ne_zero
    have h2 : Y₂ * F₁ = -(g * (Y₁ * g ^ k * F₂)) := by
      apply mul_left_cancel₀ hga
      linear_combination hh
    have : g ∣ Y₂ * F₁ := by rw [h2]; exact ⟨-(Y₁ * g ^ k * F₂), by ring⟩
    rcases hg.dvd_or_dvd this with h3 | h3
    · exact hY₂ h3
    · exact hF₁ h3
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key (Y₁ := X₁) (Y₂ := X₂) (F₁ := E₁) (F₂ := E₂) hlt hX₂ hE₁ h
  · exact key (Y₁ := X₂) (Y₂ := X₁) (F₁ := E₂) (F₂ := E₁) hlt hX₁ hE₂ (by linear_combination h)

/-- **The exchange dichotomy.**  Let the change of the response at each end be either zero or a
quotient with an exact pole of order `m` at the prime `g`.  If the two changes cancel, either neither
end changed, or both changed with equal pole orders. -/
theorem exchange_dichotomy {R : Type*} [CommRing R] [IsDomain R] {g : R} (hg : Prime g)
    (c₁ c₂ : Prop) (X₁ X₂ E₁ E₂ : R) (m₁ m₂ : ℕ) (hE₁ : E₁ ≠ 0) (hE₂ : E₂ ≠ 0)
    (h₁ : c₁ → ¬ g ∣ X₁ ∧ ¬ g ∣ E₁) (h₂ : c₂ → ¬ g ∣ X₂ ∧ ¬ g ∣ E₂)
    (h₁' : ¬ c₁ → X₁ = 0) (h₂' : ¬ c₂ → X₂ = 0)
    (h : X₁ * (g ^ m₂ * E₂) + X₂ * (g ^ m₁ * E₁) = 0) :
    (¬ c₁ ∧ ¬ c₂) ∨ (c₁ ∧ c₂ ∧ m₁ = m₂) := by
  have hne : ∀ {X : R}, ¬ g ∣ X → X ≠ 0 := fun hX h0 => hX (h0 ▸ dvd_zero g)
  have hgm : ∀ n : ℕ, (g ^ n : R) ≠ 0 := fun n => pow_ne_zero _ hg.ne_zero
  by_cases c1 : c₁ <;> by_cases c2 : c₂
  · exact Or.inr ⟨c1, c2, pole_orders_agree hg m₁ m₂ (h₁ c1).1 (h₂ c2).1 (h₁ c1).2 (h₂ c2).2 h⟩
  · exfalso
    rw [h₂' c2, zero_mul, add_zero] at h
    exact hne (h₁ c1).1 ((mul_eq_zero.mp h).resolve_right (mul_ne_zero (hgm _) hE₂))
  · exfalso
    rw [h₁' c1, zero_mul, zero_add] at h
    exact hne (h₂ c2).1 ((mul_eq_zero.mp h).resolve_right (mul_ne_zero (hgm _) hE₁))
  · exact Or.inl ⟨c1, c2⟩

end Zero

end SkewRestorationBash
