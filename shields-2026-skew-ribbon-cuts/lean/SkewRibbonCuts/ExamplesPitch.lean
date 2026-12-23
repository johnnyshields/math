/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.Examples
import SkewRibbonCuts.InsertionDefs

/-!
# `ex:pitch`: the reflected color word

The remark of `ex:pitch` that, at spacing `6`, the reflected color word `i ↦ F_i - F_{18-i}` has period
three: off the `6`-grid it is `γ_{i mod 6}` with `γ = (0, -1, 1, 0, -1, 1)` on `ℤ/6`, odd, of least period
`3` (`pitch_colors_spacing6`), equivalently the odd word `(0, -1, 1)` on `ℤ/3` of least period `3`
(`pitch_hasProfile3`, the profile of `lem:fold` with `d = 3`).  The two words agree off the grid, `F_i = G_i`.
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings Finset

namespace Examples

/-- The reflected color word of `ex:pitch` on `ℤ/6`: `F_i - F_{18-i} = γ_{i mod 6}` for `6 ∤ i`, and
`γ` has period three. -/
def pitchGamma6 : ZMod 6 → ℤ := ![0, -1, 1, 0, -1, 1]

/-- The reflected color word of `ex:pitch` on `ℤ/3`, the odd word of least period three that
`pitchGamma6` repeats. -/
def pitchGamma3 : ZMod 3 → ℤ := ![0, -1, 1]

theorem pitch_colors_spacing6 :
    (∀ i, 0 < i → i < 18 → ¬ 6 ∣ i → (i ∈ pitchF ↔ i ∈ pitchG)) ∧
    (∀ i, 0 < i → i < 18 → ¬ 6 ∣ i →
      bit pitchF i - bit pitchF (18 - i) = pitchGamma6 (i : ZMod 6)) ∧
    (∀ r, pitchGamma6 (r + 3) = pitchGamma6 r) ∧ (∀ r, pitchGamma6 (-r) = - pitchGamma6 r) ∧
    pitchGamma6 0 = 0 ∧ (∀ e : ℕ, 0 < e → e < 3 → ∃ r, pitchGamma6 (r + e) ≠ pitchGamma6 r) := by
  refine ⟨?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  · have h : ∀ i < 18, 0 < i → ¬ 6 ∣ i → (i ∈ pitchF ↔ i ∈ pitchG) := by
      rw [pitch_words.1, pitch_words.2.1]; decide
    exact fun i h0 h1 h2 => h i h1 h0 h2
  · have h : ∀ i < 18, 0 < i → ¬ 6 ∣ i →
        bit pitchF i - bit pitchF (18 - i) = pitchGamma6 (i : ZMod 6) := by
      unfold bit
      rw [pitch_words.1]; decide +kernel
    exact fun i h0 h1 h2 => h i h1 h0 h2
  · intro e h0 h1
    interval_cases e
    · exact ⟨0, by decide +kernel⟩
    · exact ⟨0, by decide +kernel⟩

/-- The reflected color word has period three in the sense of `HasProfile`: the odd word `(0, -1, 1)`
on `ℤ/3` of least period `3` gives `F_i - F_{18-i}` off the `3`-grid. -/
theorem pitch_hasProfile3 : HasProfile 3 18 pitchF := by
  refine ⟨pitchGamma3, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · intro e h0 h1
    interval_cases e
    · exact ⟨0, by decide +kernel⟩
    · exact ⟨0, by decide +kernel⟩
  · have h : ∀ i < 18, 0 < i → ¬ 3 ∣ i →
        bit pitchF i - bit pitchF (18 - i) = pitchGamma3 (i : ZMod 3) := by
      unfold bit
      rw [pitch_words.1]; decide +kernel
    exact fun i h0 h1 h2 => h i h1 h0 h2

end Examples

end SkewRibbonCuts
