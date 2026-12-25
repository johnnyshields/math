/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.Grades

/-!
# Which carrier entries can be nonzero

`eq:terminal-weight` and `subsec:equal-head`: `n` is the minimum of `u + w(c + u)` over the nonzero
carrier entries `x_c^u` off `p` with `p ∤ c + u`, where `w(s)` is the least grade whose list is not
invariant under the shift `s`.  Hence a nonzero entry has `L_{n-u} ∣ c + u`, with `L_z` the least
common multiple of the periods of the lists of grades below `z`.  This is the arithmetic behind
"the third position cannot move" and "the other two legs cannot move at the current grade".
-/

namespace SkewExistenceAyb.CyclicPass

variable {K : Type*} [Field K]

/-- `eq:terminal-weight`: every nonzero carrier entry `x_c^u` off `p` (with `p ∤ c + u`) has weight
at least `n`; that is, the lists of the grades below `n - u` are invariant under the shift
`c + u`. -/
def MinWeight (x W : ℕ → ℕ → K) (n p : ℕ) : Prop :=
  ∀ u c, u ≤ n → x u c ≠ 0 → ¬ p ∣ c → ¬ p ∣ c + u →
    ∀ z < n - u, ∀ b, W z (b + (c + u)) = W z b

/-- A nonzero carrier entry has `L_{n-u} ∣ c + u`. -/
theorem carrier_dvd {x W : ℕ → ℕ → K} {n p : ℕ} (hmw : MinWeight x W n p) (L : ℕ → ℕ)
    (hL : ∀ z s, (∀ z' < z, ∀ b, W z' (b + s) = W z' b) → L z ∣ s) {u c : ℕ} (hu : u ≤ n)
    (hx : x u c ≠ 0) (h₁ : ¬ p ∣ c) (h₂ : ¬ p ∣ c + u) : L (n - u) ∣ c + u :=
  hL _ _ (hmw u c hu hx h₁ h₂)

/-- **The current grade.**  If `L_v = r` and `r ∤ c + u₀`, the carrier `c` has no entry at the
cost `u₀ = n - v`. -/
theorem carrier_zero_current {x W : ℕ → ℕ → K} {n p r u₀ : ℕ} (hmw : MinWeight x W n p)
    (L : ℕ → ℕ) (hL : ∀ z s, (∀ z' < z, ∀ b, W z' (b + s) = W z' b) → L z ∣ s)
    (hr : L (n - u₀) = r) (hu₀ : u₀ ≤ n) {c : ℕ} (h₁ : ¬ p ∣ c) (h₂ : ¬ p ∣ c + u₀)
    (hc : ¬ r ∣ c + u₀) : x u₀ c = 0 := by
  by_contra hx
  exact hc (hr ▸ carrier_dvd hmw L hL hu₀ hx h₁ h₂)

/-- **The third position.**  At a positive grade `z = n - u` with `L_z ∣ r`, `z < L_z`, a carrier
`c` with `r ∣ c + n` has no entry. -/
theorem carrier_zero_third {x W : ℕ → ℕ → K} {n p r u : ℕ} (hmw : MinWeight x W n p)
    (L : ℕ → ℕ) (hL : ∀ z s, (∀ z' < z, ∀ b, W z' (b + s) = W z' b) → L z ∣ s)
    (hu : u < n) (hLr : L (n - u) ∣ r) (hLgt : n - u < L (n - u)) {c : ℕ}
    (h₁ : ¬ p ∣ c) (h₂ : ¬ p ∣ c + u) (hc : r ∣ c + n) : x u c = 0 := by
  by_contra hx
  have h := carrier_dvd hmw L hL hu.le hx h₁ h₂
  have h' : L (n - u) ∣ c + n := hLr.trans hc
  have : L (n - u) ∣ n - u := by
    have := (Nat.dvd_sub h' h)
    rwa [show c + n - (c + u) = n - u by omega] at this
  exact absurd (Nat.le_of_dvd (by omega) this) (by omega)

/-- A vanishing carrier entry gives a vanishing moving product. -/
theorem mv_eq_zero_of_x {x W : ℕ → ℕ → K} {n u c : ℕ} (h : x u c = 0) (b : ℕ) :
    mv x W n u c b = 0 := by
  simp [mv, h]

end SkewExistenceAyb.CyclicPass
