/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedMateHeads
import SkewRestorationBash.TerminalNativeDictionary

/-!
# Words and closed flags of a window, and the half-turn of a window

`mixed_words_iff_closed_flags`: on `[0, span U]` the row word of a connected diagram is one exactly on
`betaX U` and the column word exactly on `betaY U` (the closing row `span U` is a row, the column `0`
is a column).  `mixed_turned_window_words`: the words of the half-turn of a connected diagram of span
`M * p + w` at the window of the pin `M - j` are the reflected words of the window of the pin `j`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod

/-- **Words against closed flags.** -/
theorem mixed_words_iff_closed_flags {U : Diagram} (hU : IsConnectedSkew U) {k : ℕ}
    (hk : k ≤ span U) :
    (Xw U (k : ℤ) = 1 ↔ (k : ℤ) ∈ betaX U) ∧ (Yw U (k : ℤ) = 1 ↔ (k : ℤ) ∈ betaY U) := by
  have hsp := span_pos hU
  constructor
  · rw [mem_betaX_iff_Xw hU]
    by_cases h0 : k = 0
    · subst h0
      simp only [Nat.cast_zero, Xw_zero]
      constructor
      · intro h; omega
      · rintro ⟨h, -⟩; omega
    · constructor
      · intro h
        exact ⟨by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0, by exact_mod_cast hk, h⟩
      · rintro ⟨-, -, h⟩; exact h
  · rw [mem_betaY_iff_Yw hU]
    by_cases hs : k = span U
    · subst hs
      have := Yw_span hsp
      constructor
      · intro h; omega
      · rintro ⟨-, h, -⟩; omega
    · constructor
      · intro h
        exact ⟨by positivity, by exact_mod_cast lt_of_le_of_ne hk hs, h⟩
      · rintro ⟨-, -, h⟩; exact h

/-- **The half-turn of a window.** -/
theorem mixed_turned_window_words {D : Diagram} (hD : IsConnectedSkew D) {M p w j k : ℕ}
    (hsp : span D = M * p + w) (hj : j ≤ M) (hk : k ≤ w) :
    Xw (rotate D) (((M - j) * p + k : ℕ) : ℤ) = Yw D ((j * p + (w - k) : ℕ) : ℤ) ∧
      Yw (rotate D) (((M - j) * p + k : ℕ) : ℤ) = Xw D ((j * p + (w - k) : ℕ) : ℤ) := by
  have hjp : j * p ≤ M * p := Nat.mul_le_mul_right p hj
  have hle : (j * p + (w - k) : ℕ) ≤ span D := by omega
  have h := terminal_closed_words_rotate hD (x := ((j * p + (w - k) : ℕ) : ℤ)) (by positivity)
    (by exact_mod_cast hle)
  have key : (span D : ℤ) - ((j * p + (w - k) : ℕ) : ℤ) = (((M - j) * p + k : ℕ) : ℤ) := by
    have e1 : ((M - j : ℕ) : ℤ) = (M : ℤ) - j := Nat.cast_sub hj
    have e2 : ((w - k : ℕ) : ℤ) = (w : ℤ) - k := Nat.cast_sub hk
    rw [hsp]
    push_cast
    rw [e1, e2]
    ring
  rw [key] at h
  exact h

/-- **The half-turn of a head is the reflected head.**  A connected diagram `D` of span `M * p + w`,
a live pin `j` with window component `U₀` for `D` and the pin `M - j` with window component `U₁` for
`rotate D` (the windows carry the words of the components): the closed flags of the second are the
reflected closed flags of the first, `k ∈ betaX U₁ ↔ w - k ∈ betaY U₀` and
`k ∈ betaY U₁ ↔ w - k ∈ betaX U₀` for `k ≤ w`. -/
theorem mixed_turned_head_flags {D U₀ U₁ : Diagram} (hD : IsConnectedSkew D)
    (hU₀ : IsConnectedSkew U₀) (hU₁ : IsConnectedSkew U₁) {M p w j : ℕ}
    (hsp : span D = M * p + w) (hj : j ≤ M) (hw₀ : span U₀ = w) (hw₁ : span U₁ = w)
    (hword₀ : ∀ k : ℕ, k ≤ w → Xw D ((j * p + k : ℕ) : ℤ) = Xw U₀ (k : ℤ) ∧
      Yw D ((j * p + k : ℕ) : ℤ) = Yw U₀ (k : ℤ))
    (hword₁ : ∀ k : ℕ, k ≤ w → Xw (rotate D) (((M - j) * p + k : ℕ) : ℤ) = Xw U₁ (k : ℤ) ∧
      Yw (rotate D) (((M - j) * p + k : ℕ) : ℤ) = Yw U₁ (k : ℤ)) {k : ℕ} (hk : k ≤ w) :
    ((k : ℤ) ∈ betaX U₁ ↔ ((w - k : ℕ) : ℤ) ∈ betaY U₀) ∧
      ((k : ℤ) ∈ betaY U₁ ↔ ((w - k : ℕ) : ℤ) ∈ betaX U₀) := by
  have hk' : w - k ≤ w := Nat.sub_le _ _
  obtain ⟨t1, t2⟩ := mixed_turned_window_words hD hsp hj hk
  obtain ⟨w1, w2⟩ := hword₁ k hk
  obtain ⟨v1, v2⟩ := hword₀ (w - k) hk'
  have a1 := mixed_words_iff_closed_flags hU₁ (k := k) (by omega)
  have a0 := mixed_words_iff_closed_flags hU₀ (k := w - k) (by omega)
  constructor
  · rw [← a1.1, ← a0.2, ← w1, t1, v2]
  · rw [← a1.2, ← a0.1, ← w2, t2, v1]

end SkewRestorationBash
