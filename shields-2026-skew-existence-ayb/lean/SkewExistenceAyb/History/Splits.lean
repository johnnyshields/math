/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# `subsec:cutoff-selection`: the lengths of the regular and mixed lists

At total `k = n + v = R s + t`, with `N = n + e = R s + γ`, the regular split `k = l s + τ + σ`
has `H₀ = l - ⌊(N - σ)/s⌋` and `B = ⌊(N - τ)/s⌋`.  The bounds on these give the lengths of the
lists in `eq:cutoff-sum`, and the only splits of length `R - 1` are those of `eq:short-split`.
Also the reflection step by which the charges at all regular splits give the two remaining ones.
-/

namespace SkewExistenceAyb.History

/-- The data of a regular split: `0 ≤ v < s`, `0 ≤ e < s`, `N = n + e = R s + γ`,
`n + v = l s + τ + σ`, `0 < τ, σ < s`. -/
structure RegularSplit (s n e v l τ σ R γ : ℤ) : Prop where
  s_pos : 0 < s
  v0 : 0 ≤ v
  vs : v < s
  e0 : 0 ≤ e
  es : e < s
  γ0 : 0 ≤ γ
  γs : γ < s
  total : n + e = R * s + γ
  split : n + v = l * s + τ + σ
  τ0 : 0 < τ
  τs : τ < s
  σ0 : 0 < σ
  σs : σ < s

namespace RegularSplit

variable {s n e v l τ σ R γ : ℤ}

theorem symm (h : RegularSplit s n e v l τ σ R γ) : RegularSplit s n e v l σ τ R γ :=
  { h with split := by have := h.split; omega, τ0 := h.σ0, τs := h.σs, σ0 := h.τ0, σs := h.τs }

/-- `s H₀ = v - e - τ + ((N - σ) mod s)`. -/
theorem start_eq (h : RegularSplit s n e v l τ σ R γ) :
    s * (l - (n + e - σ) / s) = v - e - τ + (n + e - σ) % s := by
  have d := Int.emod_add_mul_ediv (n + e - σ) s
  have := h.split
  rw [mul_sub]
  linear_combination -this - d

/-- `-1 ≤ H₀ ≤ 1`. -/
theorem start_bounds (h : RegularSplit s n e v l τ σ R γ) :
    -1 ≤ l - (n + e - σ) / s ∧ l - (n + e - σ) / s ≤ 1 := by
  have e1 := h.start_eq
  have m0 := Int.emod_nonneg (n + e - σ) h.s_pos.ne'
  have m1 := Int.emod_lt_of_pos (n + e - σ) h.s_pos
  have := h.v0; have := h.vs; have := h.e0; have := h.es; have := h.τ0; have := h.τs
  have := h.s_pos
  constructor
  · by_contra c
    have := mul_le_mul_of_nonneg_left (show l - (n + e - σ) / s ≤ -2 by omega) h.s_pos.le
    omega
  · by_contra c
    have := mul_le_mul_of_nonneg_left (show 2 ≤ l - (n + e - σ) / s by omega) h.s_pos.le
    omega

/-- `B - l ≤ 1`. -/
theorem end_bound (h : RegularSplit s n e v l τ σ R γ) : (n + e - τ) / s - l ≤ 1 := by
  have := h.symm.start_bounds.1
  omega

/-- `⌊(N - τ)/s⌋` is `R - 1` below `γ` and `R` from `γ` on. -/
theorem end_eq (h : RegularSplit s n e v l τ σ R γ) :
    (n + e - τ) / s = if τ ≤ γ then R else R - 1 := by
  rw [h.total]
  have := h.γ0; have := h.γs; have := h.τ0; have := h.τs
  split_ifs with c
  · rw [show R * s + γ - τ = (γ - τ) + R * s by ring, Int.add_mul_ediv_right _ _ h.s_pos.ne',
      Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
  · rw [show R * s + γ - τ = (s + γ - τ) + (R - 1) * s by ring,
      Int.add_mul_ediv_right _ _ h.s_pos.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega),
      zero_add]

/-- **The initial length of a regular list is at least `R - 1`**, and a list of length `R - 1`
is a split of `eq:short-split`: `γ < τ, σ < s` and `τ + σ = γ + v - e`. -/
theorem length (h : RegularSplit s n e v l τ σ R γ) :
    R - 1 ≤ (n + e - τ) / s - (l - (n + e - σ) / s) + 1 ∧
      ((n + e - τ) / s - (l - (n + e - σ) / s) + 1 = R - 1 →
        γ < τ ∧ γ < σ ∧ τ + σ = γ + v - e) := by
  have eτ := h.end_eq
  have eσ := h.symm.end_eq
  have hs := h.s_pos
  have key : (R - l) * s = τ + σ + e - γ - v := by
    have := h.total
    have := h.split
    linear_combination this - ‹n + e = R * s + γ›
  have := h.v0; have := h.vs; have := h.e0; have := h.es; have := h.γ0; have := h.γs
  have := h.τ0; have := h.τs; have := h.σ0; have := h.σs
  have lo : -1 ≤ R - l := by
    by_contra c
    have := mul_le_mul_of_nonneg_right (show R - l ≤ -2 by omega) hs.le
    omega
  have hi : R - l ≤ 2 := by
    by_contra c
    have := mul_le_mul_of_nonneg_right (show 3 ≤ R - l by omega) hs.le
    omega
  rw [eτ, eσ]
  have cases : R - l = -1 ∨ R - l = 0 ∨ R - l = 1 ∨ R - l = 2 := by omega
  rcases cases with c | c | c | c <;> rw [c] at key <;> split_ifs <;> omega

/-- A list at a total `k ≤ N` has length at least `R`. -/
theorem length_of_le (h : RegularSplit s n e v l τ σ R γ) (kN : n + v ≤ n + e) :
    R ≤ (n + e - τ) / s - (l - (n + e - σ) / s) + 1 := by
  by_contra c
  have l1 := h.length
  have e1 := l1.2 (by have := l1.1; omega)
  have := h.γ0
  omega

/-- The hypotheses are satisfiable, with a split of length `R - 1`. -/
example : RegularSplit 10 52 1 8 4 9 11 5 3 ∨ RegularSplit 10 52 1 9 4 9 12 5 3 ∨
    RegularSplit 10 52 1 9 5 5 6 5 3 :=
  Or.inr (Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)

end RegularSplit

/-- **The two remaining splits.**  A charge on `ℤ/s` of zero sum, symmetric under `x ↦ c - x`,
which vanishes off `x = 0, c`, vanishes. -/
theorem charge_eq_zero {K : Type*} [Field K] [CharZero K] {s : ℕ} [NeZero s] (f : ZMod s → K)
    (c : ZMod s) (refl : ∀ x, f (c - x) = f x) (mean : ∑ x, f x = 0)
    (off : ∀ x, x ≠ 0 → x ≠ c → f x = 0) : f = 0 := by
  have h0 : f 0 = 0 := by
    by_cases hc : c = 0
    · rw [← mean, Fintype.sum_eq_single 0 fun x hx => off x hx (hc ▸ hx)]
    have two : ∑ x, f x = f 0 + f c :=
      Fintype.sum_eq_add 0 c (Ne.symm hc) fun x hx => off x hx.1 hx.2
    have e : f c = f 0 := by rw [← refl 0, sub_zero]
    rw [mean, e] at two
    exact add_self_eq_zero.1 two.symm
  funext x
  by_cases hx : x = 0
  · rw [hx, h0, Pi.zero_apply]
  by_cases hc : x = c
  · rw [hc, show f c = f 0 by rw [← refl 0, sub_zero], h0, Pi.zero_apply]
  exact off x hx hc

end SkewExistenceAyb.History
