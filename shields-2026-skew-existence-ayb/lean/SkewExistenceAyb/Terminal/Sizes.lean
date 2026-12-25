/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# Sizes and the zero band below the projected end

The numerical bounds of `subsec:negative-renewal`, `subsec:no-negative-drop` and
`subsec:negative-return`, and `eq:original-zero-band` of `subsec:original-physical`.
-/

namespace SkewExistenceAyb.Terminal

/-- **`eq:negative-budget`.**  Here `d - δ > 2e + K` comes from `eq:negative-size` with `K ∣ B`,
and `γ + U₀ ≤ e`, `β ≤ e`, `i < U₀ + K`. -/
theorem negative_budget {d δ e K U₀ γ β i L H : ℤ} (size : 2 * e + K < d - δ) (dL : d < L)
    (hγ : γ + U₀ ≤ e) (hβ : β ≤ e) (hi : i < U₀ + K) :
    γ + β + i ≤ 2 * e + K - 1 ∧ 2 * e + K - 1 < d - δ ∧ γ + β + i + δ < d ∧
      H + (γ + β + i) - L < H - δ := by
  omega

/-- The period stop of `subsec:no-negative-drop` is below `d`. -/
theorem drop_stop_lt {d δ e B K U₀ M : ℤ} (size : 2 * e + B < d - δ) (he : 0 ≤ e) (KB : K ≤ B)
    (hU : U₀ ≤ e + δ) (hM : M = U₀ + K) : M ≤ e + δ + K ∧ M < d := by
  omega

/-- **The last site of the smaller period calculation** of `subsec:no-negative-drop`.  With
`δ + 1 ≤ i₁, i₂ ≤ δ + p` and `λ = -δ + s + j`, the site `l = n - λ - i₁ - i₂` satisfies
`δ < l < n`.  The bound uses `2 d ≤ p`, which follows from `d ∣ q < L ∣ p`. -/
theorem drop_last_site {m H n p δ e K d s j i₁ i₂ : ℤ} (hn : n = m + H) (hm : 3 * p ≤ m)
    (hp : 2 * d ≤ p) (hH : d ≤ H) (size : 2 * e + K < d - δ) (hδ : 0 ≤ δ) (hK : 0 < K)
    (hs : s ≤ e) (hs0 : 1 ≤ s) (hj : j < e + δ + K) (hj0 : e + δ < j)
    (h1 : δ + 1 ≤ i₁) (h1' : i₁ ≤ δ + p) (h2 : δ + 1 ≤ i₂) (h2' : i₂ ≤ δ + p) :
    δ < n - (-δ + s + j) - i₁ - i₂ ∧ n - (-δ + s + j) - i₁ - i₂ < n := by
  omega

/-- At `e ≥ b` the bound of `eq:projected-actual-lag` gives `d ≥ 4b`. -/
theorem four_le_of_width {d e δ b : ℤ} (hb : 0 < b) (hbe : b ≤ e) (hδ : 0 ≤ δ)
    (lag : (e + δ) - e % b + 3 * b ≤ d) : 4 * b ≤ d := by
  have h := Int.emod_add_mul_ediv e b
  have q1 : 1 ≤ e / b := (Int.le_ediv_iff_mul_le hb).2 (by omega)
  have := mul_le_mul_of_nonneg_left q1 hb.le
  omega

/-- At `e < b` and `δ > 0` on `b`, `eq:projected-actual-lag` gives `Ω ≥ b + e` and `d ≥ 4b`. -/
theorem four_le_of_short {d e δ b : ℤ} (he : 0 ≤ e) (heb : e < b) (hδ : 0 < δ) (bδ : b ∣ δ)
    (lag : (e + δ) - e % b + 3 * b ≤ d) : b + e ≤ e + δ ∧ 4 * b ≤ d := by
  have := Int.le_of_dvd hδ bδ
  rw [Int.emod_eq_of_lt he heb] at lag
  omega

/-- **`eq:different-ends`.**  The margins `Q` and `m - Q - K_I` are at least `p` and on `p`, and
the interval between them in the box of span `N = m + H + e` has span `H + e + K_I ≥ 4b + e`. -/
theorem different_ends {m H e N Q K_I p b : ℤ} (hN : N = m + H + e) (hm : 2 * Q + p ≤ m)
    (pQ : p ∣ Q) (Q0 : 0 < Q) (pm : p ∣ m) (pK : p ∣ K_I) (hK : K_I ≤ Q)
    (hK0 : 0 ≤ K_I) (hH : 4 * b ≤ H) :
    p ≤ Q ∧ p ≤ m - Q - K_I ∧ p ∣ m - Q - K_I ∧
      N - (m - Q - K_I) - Q = H + e + K_I ∧ 4 * b + e ≤ H + e + K_I := by
  have := Int.le_of_dvd Q0 pQ
  exact ⟨this, by omega, dvd_sub (dvd_sub pm pQ) pK, by omega, by omega⟩

/-- **`eq:original-zero-band`.**  If the pairs of `Y'` with cost below `J` have both exponents on
`E`, with `E ∣ n` and `b ≤ E ≤ J`, then `Y'` vanishes on the totals strictly between `n` and
`n + b`. -/
theorem original_zero_band {R : Type*} [Zero R] {Y : ℕ → ℕ → R} {n E J b : ℕ}
    (grid : ∀ u v, Y u v ≠ 0 → n ≤ u + v → u + v < n + J → E ∣ u ∧ E ∣ v)
    (En : E ∣ n) (bE : b ≤ E) (EJ : E ≤ J) {u v : ℕ} (h1 : n < u + v) (h2 : u + v < n + b) :
    Y u v = 0 := by
  by_contra c
  obtain ⟨hu, hv⟩ := grid u v c h1.le (by omega)
  have h := Nat.dvd_sub (dvd_add hu hv) En
  have := Nat.eq_zero_of_dvd_of_lt h (show u + v - n < E by omega)
  omega

end SkewExistenceAyb.Terminal
