/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The cutoff for combined births of the opposite marked input and the opposite cap

List model of the source upper bound in the two-window pole birth.  The starts of the placed
prime components of the zero board in one direction are `z 1 ≤ ⋯ ≤ z q`, all in `[0, L]`.  Its
true cap of that direction has `r₀` prime factors: either it keeps every one (`q ≤ r₀`, with
earlier starts prepended), or it deletes exactly the first, which then starts at zero
(`r₀ + 1 = q`, `z 1 = 0`).  The `ℓ`-th start of the cap is `z k` for every index `k ≥ 1` with
`k + r₀ = q + ℓ`.

The `j`-th birth of the first interior marked input of the opposite direction lies at degree
`C - z (q + 1 - j)`, by the literal whole reflection of the starts, where `C = p + w - B` is the
cutoff.  A combination of the `j`-th marked birth with the `ℓ`-th cap start, with
`j + ℓ ≥ r₀ + 1`, therefore has degree at least `C`; with `ℓ = 0` the cap contributes degree zero.

Sorry-free.
-/

namespace SkewRestorationBash

/-- **The combined degree of an admissible marked birth and cap birth is at least the cutoff.** -/
theorem start_cutoff {q r₀ : ℕ} (z c : ℕ → ℤ)
    (hmono : ∀ i j, 1 ≤ i → i ≤ j → j ≤ q → z i ≤ z j)
    (hcap : q ≤ r₀ ∨ (r₀ + 1 = q ∧ z 1 = 0))
    (hc : ∀ ℓ k, 1 ≤ ℓ → ℓ ≤ r₀ → 1 ≤ k → k ≤ q → k + r₀ = q + ℓ → c ℓ = z k)
    (C : ℤ) {j ℓ : ℕ} (hj : 1 ≤ j) (hjq : j ≤ q) (hℓ : ℓ ≤ r₀) (hsum : r₀ + 1 ≤ j + ℓ) :
    C ≤ (C - z (q + 1 - j)) + (if ℓ = 0 then 0 else c ℓ) := by
  by_cases h0 : ℓ = 0
  · subst h0
    simp only [if_true, add_zero]
    rcases hcap with h | ⟨h, hz⟩
    · omega
    · have hjq' : j = q := by omega
      subst hjq'
      have : j + 1 - j = 1 := by omega
      rw [this, hz]
      simp
  · have hℓ1 : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr h0
    rw [if_neg h0]
    have hk := hc ℓ (q + ℓ - r₀) hℓ1 hℓ (by omega) (by omega) (by omega)
    rw [hk]
    have := hmono (q + 1 - j) (q + ℓ - r₀) (by omega) (by omega) (by omega)
    linarith

end SkewRestorationBash
