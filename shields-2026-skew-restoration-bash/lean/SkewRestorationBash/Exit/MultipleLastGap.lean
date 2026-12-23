/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.TerminalNativeDictionary
import SkewRestorationBash.Exit.MultipleBoardPositions

/-!
# The words of the last period from the half-turned first period

The last period of the mate is the first period of its half-turn.  If the half-turned mate agrees
with the half-turned inner in the first period (the second conclusion of `mate_first_last_words`),
then the mate's words at `(M-1) p + r`, `w < r < p`, are the inner's words at `r`: whole reflection
(`terminal_closed_words_rotate`) exchanges the two closed words and sends the position `x` to
`span - x`, and `span H - ((M-1) p + r) = span E - r = p + w - r` for `span H = M p + w` and
`span E = p + w`.  This is the gap after the last child, which `packed_gap_words_of_positions`
excludes (`j + 1 < span D`).
-/

namespace SkewRestorationBash

open SkewGluing

/-- **Words of the last gap from the half-turned first period.** -/
theorem last_gap_words {H E : Diagram} (hH : IsConnectedSkew H) (hE : IsConnectedSkew E)
    {p w M : ℕ} (hM : 1 ≤ M) (hw : w < p) (hspanH : span H = M * p + w)
    (hspanE : span E = p + w)
    (hlast : ∀ k : ℕ, k < p →
      Xw (rotate H) (k : ℤ) = Xw (rotate E) (k : ℤ) ∧ Yw (rotate H) (k : ℤ) = Yw (rotate E) (k : ℤ))
    (r : ℕ) (hr0 : w < r) (hr1 : r < p) :
    Xw H (((M - 1) * p + r : ℕ) : ℤ) = Xw E (r : ℤ) ∧ Yw H (((M - 1) * p + r : ℕ) : ℤ) = Yw E (r : ℤ) := by
  have hxH : ((M - 1) * p + r : ℕ) ≤ span H := by
    rw [hspanH]; have : (M - 1) * p + p = M * p := by
      obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
      simp [Nat.succ_mul]
    omega
  have hxE : r ≤ span E := by omega
  have hH' := terminal_closed_words_rotate hH (x := (((M - 1) * p + r : ℕ) : ℤ)) (by positivity)
    (by exact_mod_cast hxH)
  have hE' := terminal_closed_words_rotate hE (x := (r : ℤ)) (by positivity)
    (by exact_mod_cast hxE)
  have hMp : (M - 1) * p + p = M * p := by
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    simp [Nat.succ_mul]
  have hk : (span H : ℤ) - (((M - 1) * p + r : ℕ) : ℤ) = ((p + w - r : ℕ) : ℤ) := by
    have h : span H = ((M - 1) * p + r) + (p + w - r) := by omega
    conv_lhs => rw [h]
    rw [Nat.cast_add]; ring
  have hk' : (span E : ℤ) - (r : ℤ) = ((p + w - r : ℕ) : ℤ) := by
    have h : span E = r + (p + w - r) := by omega
    conv_lhs => rw [h]
    rw [Nat.cast_add]; ring
  rw [hk] at hH'
  rw [hk'] at hE'
  have h2 := hlast (p + w - r) (by omega)
  constructor
  · calc Xw H _ = Yw (rotate H) ((p + w - r : ℕ) : ℤ) := hH'.2.symm
      _ = Yw (rotate E) ((p + w - r : ℕ) : ℤ) := h2.2
      _ = Xw E (r : ℤ) := hE'.2
  · calc Yw H _ = Xw (rotate H) ((p + w - r : ℕ) : ℤ) := hH'.1.symm
      _ = Xw (rotate E) ((p + w - r : ℕ) : ℤ) := h2.1
      _ = Yw E (r : ℤ) := hE'.1

end SkewRestorationBash
