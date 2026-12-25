/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The two triangle tests

The two identities on a triangle of side `L` used in `subsec:edge-orbit` (`app:cutoffs`).

* `mixed_triangle`: `eq:mixed-triangle`.
* `indicator_triangle`: the second form, with last term `1_{h = 0} β (f u - c₀)`.
-/

namespace SkewExistenceAyb

variable {R : Type*} [CommRing R]

/-- **`eq:mixed-triangle`.**  If `F h + G u + P (L - h - u) + b h (f u - f (u + h)) = 0` on the
triangle `h + u ≤ L`, then `(b 1 - b h) (f (u + h) - f u) = h (F 1 - F 0) - (F h - F 0)`. -/
theorem mixed_triangle {L : ℕ} {F G P b f : ℕ → R}
    (heq : ∀ h u, h + u ≤ L → F h + G u + P (L - h - u) + b h * (f u - f (u + h)) = 0)
    {h u : ℕ} (hu : u + h ≤ L) :
    (b 1 - b h) * (f (u + h) - f u) = h * (F 1 - F 0) - (F h - F 0) := by
  -- subtract the equation at `h = 0`
  have sub : ∀ h u, u + h ≤ L → F h - F 0 + (G u - G (u + h)) = b h * (f (u + h) - f u) := by
    intro h u hu
    have e1 := heq h u (by omega)
    have e0 := heq 0 (u + h) (by omega)
    rw [Nat.sub_zero, add_zero, sub_self, mul_zero, add_zero] at e0
    rw [Nat.sub_sub, add_comm h u] at e1
    linear_combination e1 - e0
  -- telescope the equations at `h = 1`
  have tele : ∀ k, u + k ≤ L → (k : R) * (F 1 - F 0) + (G u - G (u + k))
      = b 1 * (f (u + k) - f u) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have e := sub 1 (u + k) (by omega)
      rw [Nat.add_assoc] at e
      push_cast
      linear_combination e + ih (by omega)
  linear_combination -(tele h hu) + sub h u hu

/-- **The second triangle test.**  If `F h + G u + P (L - h - u) + [h = 0] β (f u - c₀) = 0` on
the triangle `h + u ≤ L` with `β ≠ 0`, then `f` is constant on `[1, L - 1]`. -/
theorem indicator_triangle [NoZeroDivisors R] {L : ℕ} {F G P f : ℕ → R} {β c₀ : R} (hβ : β ≠ 0)
    (heq : ∀ h u, h + u ≤ L →
      F h + G u + P (L - h - u) + (if h = 0 then β * (f u - c₀) else 0) = 0)
    {u v : ℕ} (hu : 1 ≤ u) (huL : u + 1 ≤ L) (hv : 1 ≤ v) (hvL : v + 1 ≤ L) : f u = f v := by
  rcases Nat.lt_or_ge L 2 with hL | hL
  · omega
  have pos : ∀ h u, h ≠ 0 → h + u ≤ L → F h + G u + P (L - h - u) = 0 := by
    intro h u h0 hu
    have e := heq h u hu
    rwa [ite_eq_right h0, add_zero] at e
  set c := F 2 - F 1 with hc
  have dG : ∀ t, t + 2 ≤ L → G (t + 1) = G t + c := by
    intro t ht
    have e1 := pos 1 (t + 1) one_ne_zero (by omega)
    have e2 := pos 2 t two_ne_zero (by omega)
    rw [show L - 1 - (t + 1) = L - 2 - t by omega] at e1
    rw [hc]
    linear_combination e1 - e2
  have dP : ∀ t, t + 2 ≤ L → P (t + 1) = P t + c := by
    intro t ht
    have e1 := pos 1 (L - 2 - t) one_ne_zero (by omega)
    have e2 := pos 2 (L - 2 - t) two_ne_zero (by omega)
    rw [show L - 1 - (L - 2 - t) = t + 1 by omega] at e1
    rw [show L - 2 - (L - 2 - t) = t by omega] at e2
    rw [hc]
    linear_combination e1 - e2
  have lin : ∀ Q : ℕ → R, (∀ t, t + 2 ≤ L → Q (t + 1) = Q t + c) →
      ∀ t, t + 1 ≤ L → Q t = Q 0 + t * c := by
    intro Q hQ t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      rw [hQ t (by omega), ih (by omega)]
      push_cast
      ring
  have val : ∀ t, 1 ≤ t → t + 1 ≤ L → β * (f t - c₀) = -(F 0 + G 0 + P 0 + L * c) := by
    intro t t1 tL
    have e := heq 0 t (by omega)
    rw [ite_eq_left rfl, Nat.sub_zero, lin G dG t tL, lin P dP (L - t) (by omega),
      Nat.cast_sub (by omega : t ≤ L)] at e
    linear_combination e
  have : β * (f u - f v) = 0 := by
    linear_combination val u hu huL - val v hv hvL
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hβ)

end SkewExistenceAyb
