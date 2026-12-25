/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.Singular

/-!
# The singular class: every moving product on the cycle vanishes

`subsec:equal-head`, used again for the layer at `n` in `subsec:shifted-axis`.  The separated form
of `Singular.singular_separated` holds on the window `{0, r, …, (M-1) r}` of the cycle
`r ℤ / M r ℤ`; the list `W_v` has period `M r`.  Passing to `ZMod M` gives the hypothesis of
`Shifted.singular_products_vanish`, so every moving product of the grade `v = n - u₀` with both
positions in the window vanishes.
-/

namespace SkewExistenceAyb.CyclicPass

open Finset

variable {K : Type*} [Field K] [CharZero K]

/-- **`eq:minimum-products` on the singular class.**  `A` is the set of admissible positions.
Taken as hypotheses: the equation on admissible triples (`hmin`; `Shifted.minimum_products`), the
vanishing of every moving product of a higher cost (`hi`; the earlier steps of the descent), the
period `r` of the lists of lower grades (`per`), the period `M r` of `W_v` (`perP`), and that the
third leg cannot move (`third`). -/
theorem singular_window (x W : ℕ → ℕ → K) {n u₀ r M B : ℕ} [NeZero M] (hu₀ : u₀ ≤ n)
    (hru : r ∣ u₀) (refl : Reflect W B)
    (per : ∀ u, u₀ < u → u ≤ n → ∀ b, W (n - u) (b + r) = W (n - u) b)
    (perP : ∀ b, W (n - u₀) (b + M * r) = W (n - u₀) b) (A : ℕ → Prop)
    (hmin : ∀ i j k, A i → A j → A k → i + j + k + n = B → cycSum x W n i j k = 0)
    (hi : ∀ u < u₀, ∀ c b, A c → A b → mv x W n u c b = 0)
    (third : ∀ u, u₀ ≤ u → u ≤ n → ∀ a j, r ∣ a → a < M * r → r ∣ j → j < M * r →
      mv x W n u (B - n - a - j) a = 0)
    (hAwin : ∀ a, r ∣ a → a < M * r → A a)
    (hAk : ∀ a j, r ∣ a → a < M * r → r ∣ j → j < M * r → A (B - n - a - j))
    (hfit : 2 * (M * r) + n ≤ B) :
    ∀ a j, r ∣ a → a < M * r → r ∣ j → j < M * r → mv x W n u₀ a j = 0 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · intro a j _ ha
    simp at ha
  let μ : ZMod M := ((u₀ / r : ℕ) : ZMod M)
  let x' : ZMod M → K := fun α => x u₀ (α.val * r)
  let W' : ZMod M → K := fun α => W (n - u₀) (α.val * r)
  let f' : ZMod M → K := fun α => lowerSum x W n u₀ (α.val * r)
  have cast : ∀ α β : ZMod M,
      W' (β + α + μ) = W (n - u₀) (β.val * r + α.val * r + u₀) := by
    intro α β
    have e1 : β + α + μ = ((β.val + α.val + u₀ / r : ℕ) : ZMod M) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have e2 : (β + α + μ).val = (β.val + α.val + u₀ / r) % M := by
      rw [e1, ZMod.val_natCast]
    have e3 : β.val * r + α.val * r + u₀
        = ((β.val + α.val + u₀ / r) % M) * r + ((β.val + α.val + u₀ / r) / M) * (M * r) := by
      have h : (β.val + α.val + u₀ / r) * r = β.val * r + α.val * r + u₀ := by
        rw [add_mul, add_mul, Nat.div_mul_cancel hru]
      rw [← h]
      conv_lhs => rw [← Nat.mod_add_div (β.val + α.val + u₀ / r) M]
      ring
    change W (n - u₀) ((β + α + μ).val * r) = _
    rw [e2, e3, periodic_mul perP]
  have win : ∀ α : ZMod M, α.val * r < M * r := fun α => by
    have := ZMod.val_lt α
    nlinarith
  have key : ∀ α β : ZMod M,
      x' α * (W' β - W' (β + α + μ)) + x' β * (W' α - W' (α + β + μ))
        = (-f' α) + (-f' β) := by
    intro α β
    have ha := win α
    have hb := win β
    have hk : α.val * r + β.val * r + (B - n - α.val * r - β.val * r) + n = B := by omega
    have h := singular_separated x W hu₀ hk refl (dvd_mul_left r _) (dvd_mul_left r _) per
      (fun u hu => by
        unfold triple
        have h1 := hAwin _ (dvd_mul_left r _) ha
        have h2 := hAwin _ (dvd_mul_left r _) hb
        have h3 := hAk _ _ (dvd_mul_left r _) ha (dvd_mul_left r _) hb
        rw [hi u hu _ _ h1 h2, hi u hu _ _ h2 h3, hi u hu _ _ h3 h1]
        ring)
      (fun u hu hun => third u hu hun _ _ (dvd_mul_left r _) ha (dvd_mul_left r _) hb)
      (hmin _ _ _ (hAwin _ (dvd_mul_left r _) ha) (hAwin _ (dvd_mul_left r _) hb)
        (hAk _ _ (dvd_mul_left r _) ha (dvd_mul_left r _) hb) hk)
    unfold mv at h
    rw [← cast α β, ← cast β α] at h
    simp only [x', W', f']
    linear_combination h
  have vanish := Shifted.singular_products_vanish x' W' (fun α => -f' α) (fun β => -f' β) μ key
  intro a j hra ha hrj hj
  have ha' : a / r < M := by
    rw [Nat.div_lt_iff_lt_mul hr]; exact ha
  have hj' : j / r < M := by
    rw [Nat.div_lt_iff_lt_mul hr]; exact hj
  have va : (((a / r : ℕ) : ZMod M)).val * r = a := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha', Nat.div_mul_cancel hra]
  have vj : (((j / r : ℕ) : ZMod M)).val * r = j := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hj', Nat.div_mul_cancel hrj]
  have := vanish ((a / r : ℕ) : ZMod M) ((j / r : ℕ) : ZMod M)
  have c := cast ((a / r : ℕ) : ZMod M) ((j / r : ℕ) : ZMod M)
  simp only [x', W'] at this c
  rw [c, va, vj] at this
  exact this

end SkewExistenceAyb.CyclicPass
