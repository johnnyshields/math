/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# Size bounds at the late stages

The integer inequalities `eq:first-lower-size`, `eq:original-small-square` and
`eq:negative-budget`, the room estimate after `eq:center-size`, and the description of the only
failure of `H + K ≥ 2b` at a first interval of one period.
-/

namespace SkewExistenceAyb.EquationsLate

/-- **`eq:first-lower-size`.**  `K` is the gcd reached at the cost `U₀` and `M = U₀ + K`,
`R = H + a`, `e = a + η`.  The fact `d ∣ K`, supplied by the visible grid, is a hypothesis. -/
theorem first_lower_size {H t L e a η d B K U₀ : ℕ} (hH : 0 < H) (ha : 0 < a) (hae : a + η = e)
    (hηd : η < d) (hdK : d ∣ K) (hK : 0 < K) (hKB : K ∣ B) (hBH : B ∣ H) (hBt : B ∣ t)
    (hBL : B ∣ L) (htL : t + e < L) (hKU : K ∣ U₀) (hUe : U₀ ≤ e)
    (hU0 : K = B → U₀ = 0) :
    U₀ + K ≤ L - t ∧ U₀ + K < H + a ∧ U₀ + K ≤ e + K := by
  have hBH' : B ≤ H := Nat.le_of_dvd hH hBH
  have hKB' : K ≤ B := Nat.le_of_dvd (by
    rcases Nat.eq_zero_or_pos B with h | h
    · rw [h] at hBH; have := Nat.eq_zero_of_zero_dvd hBH; omega
    · exact h) hKB
  have h1 : U₀ + K ≤ L - t := by
    have hlt : U₀ < L - t := by omega
    have hdvd : K ∣ (L - t) - U₀ :=
      Nat.dvd_sub (Nat.dvd_sub (hKB.trans hBL) (hKB.trans hBt)) hKU
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  refine ⟨h1, ?_, by omega⟩
  rcases Nat.eq_zero_or_pos U₀ with h | h
  · omega
  · have hne : K ≠ B := fun hc => by have := hU0 hc; omega
    have h2 : K ≤ B - K :=
      Nat.le_of_dvd (by omega) (Nat.dvd_sub hKB dvd_rfl)
    have hdK' : d ≤ K := Nat.le_of_dvd hK hdK
    have hUlt : U₀ ≤ e := hUe
    omega

/-- **`eq:original-small-square`.**  On the small square `1 ≤ i, j ≤ p`, with `l = n - λ - i - j`,
`n = m + H` and `λ = a + r`, the third position and its two translates stay in range. -/
theorem original_small_square {m n H p Q a e r i j : ℤ} (hH : 0 < H) (hpQ : p ≤ Q)
    (hm : 2 * Q + p ≤ m) (hn : n = m + H) (hae : a ≤ e) (hep : e < p)
    (hrp : r < p) (hi : i ≤ p) (hj : j ≤ p) :
    (p + H - (a + r) ≤ n - (a + r) - i - j ∧ -e < p + H - (a + r)) ∧
    (p + H - r ≤ n - (a + r) - i - j + a ∧ 0 < p + H - r) ∧
    (p + H - a ≤ n - (a + r) - i - j + r ∧ 0 < p + H - a) := by
  omega

/-- **`eq:negative-budget`.**  With `λ = γ + β + i` and `0 ≤ i < S = U₀ + K`, the three bounds
follow from `γ + U₀ ≤ e`, `β ≤ e`, the size bound `eq:negative-size` for a multiple `B₀` of `K`,
and `d < L`.  Here `R = H - δ`. -/
theorem negative_budget {γ β i U₀ K B₀ e δ d L H : ℤ} (hγ : γ + U₀ ≤ e) (hβ : β ≤ e)
    (hi : i < U₀ + K) (hK : K ≤ B₀) (hsize : 2 * e + B₀ < d - δ) (hdL : d < L) :
    γ + β + i ≤ 2 * e + K - 1 ∧ 2 * e + K - 1 < d - δ ∧ γ + β + i + δ < d ∧
      H + (γ + β + i) - L < H - δ := by
  omega

/-- The room estimate after `eq:center-size`: with `f ∣ τ`, `l = J f + w`, `2 τ + f ≤ J f`,
`0 ≤ w < f` and `2 b + c ≤ l`, every common divisor `z` of `f` and `b` satisfies
`b + z ≤ (J - 1) f`. -/
theorem center_room {J f w τ l b c z : ℤ} (hτ : 0 < τ) (hfτ : f ∣ τ)
    (hl : l = J * f + w) (hJ : 2 * τ + f ≤ J * f) (hwf : w < f) (hc : 0 ≤ c)
    (hbl : 2 * b + c ≤ l) (hzf : z ∣ f) (hzb : z ∣ b) : b + z ≤ (J - 1) * f := by
  have hfτ' : f ≤ τ := Int.le_of_dvd hτ hfτ
  have h3 : 3 * f ≤ J * f := by omega
  have hsub : (J - 1) * f = J * f - f := by ring
  have hlt : b < (J - 1) * f := by
    rcases lt_or_ge b (2 * f) with h | h <;> omega
  have hdvd : z ∣ (J - 1) * f - b := dvd_sub (hzf.mul_left _) hzb
  have := Int.le_of_dvd (by omega) hdvd
  omega

/-- At a first interval of one period, failure of `H + K ≥ 2b` requires `H = q = b` and `K = 0`,
given `q ∣ H`, `q ∣ K` and `b ∣ q`. -/
theorem one_period_interval {H K q b : ℕ} (hH : 0 < H) (hq : 0 < q) (hqH : q ∣ H) (hqK : q ∣ K)
    (hbq : b ∣ q) (hfail : H + K < 2 * b) : H = q ∧ q = b ∧ K = 0 := by
  have h1 : b ≤ q := Nat.le_of_dvd hq hbq
  have h2 : q ≤ H := Nat.le_of_dvd hH hqH
  have hK : K = 0 := Nat.eq_zero_of_dvd_of_lt hqK (by omega)
  have hHq : H - q = 0 :=
    Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub hqH dvd_rfl) (by omega)
  have hqb : q - b = 0 :=
    Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub hbq dvd_rfl) (by omega)
  omega

/-- The hypotheses of `first_lower_size` are satisfiable with a positive attaining cost. -/
theorem first_lower_size_witness :
    ∃ H t L e a η d B K U₀ : ℕ, 0 < H ∧ 0 < a ∧ a + η = e ∧ η < d ∧ d ∣ K ∧ 0 < K ∧ K ∣ B ∧
      B ∣ H ∧ B ∣ t ∧ B ∣ L ∧ t + e < L ∧ K ∣ U₀ ∧ U₀ ≤ e ∧ (K = B → U₀ = 0) ∧
      0 < U₀ :=
  ⟨4, 4, 16, 2, 2, 0, 2, 4, 2, 2, by decide⟩

/-- Instances of the hypotheses of `original_small_square`, `negative_budget`, `center_room` and
`one_period_interval`. -/
example :
    (∃ m n H p Q a e r i j : ℤ, 0 < H ∧ p ≤ Q ∧ 2 * Q + p ≤ m ∧ n = m + H ∧ a ≤ e ∧ e < p ∧
      r < p ∧ i ≤ p ∧ j ≤ p) ∧
    (∃ γ β i U₀ K B₀ e δ d L : ℤ, γ + U₀ ≤ e ∧ β ≤ e ∧ i < U₀ + K ∧ K ≤ B₀ ∧
      2 * e + B₀ < d - δ ∧ d < L) ∧
    (∃ J f w τ l b c z : ℤ, 0 < τ ∧ f ∣ τ ∧ l = J * f + w ∧ 2 * τ + f ≤ J * f ∧ w < f ∧ 0 ≤ c ∧
      2 * b + c ≤ l ∧ z ∣ f ∧ z ∣ b) ∧
    ∃ H K q b : ℕ, 0 < H ∧ 0 < q ∧ q ∣ H ∧ q ∣ K ∧ b ∣ q ∧ H + K < 2 * b :=
  ⟨⟨3, 4, 1, 1, 1, 0, 0, 0, 1, 1, by decide⟩, ⟨0, 0, 0, 0, 1, 1, 1, 0, 10, 11, by decide⟩,
    ⟨3, 2, 0, 2, 6, 2, 0, 2, by decide⟩, ⟨1, 0, 1, 1, by decide⟩⟩

end SkewExistenceAyb.EquationsLate
