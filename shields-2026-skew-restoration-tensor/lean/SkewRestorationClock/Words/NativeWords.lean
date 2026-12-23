/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Words/NativeWords.lean (coherent two-slot recognition dependency)
import SkewRestorationClock.Words.InnerWord

/-!
# The nonvariable positions repeat the inner words

Formalizes `shields-2026-skew-restoration-clock.tex`, «Composition from the closed boundary
words» (`sec:words`, `prop:two-slots`: "All remaining bits repeat the inner bits", used to apply
the recovery theorem to `B` and the constructed inner).

`nativePos p M k` is the position of the inner word that a composite of an outer of span `M`
repeats at the position `k`: `0` at `0`, and `k - p · min ((k - 1) / p, M - 1)` otherwise.
`word_eq_inner_nativePos`: for a closed word of span `N = M p + w` and a position `k ≤ N` whose
residue does not vary for the label `ℓ`, the word at `k` is the inner word at `nativePos p M k`.

Sorry-free.
-/

namespace SkewRestorationClock.Words

variable {N p M w : ℕ} {X Y : ℕ → ℤ}

/-- The position of the inner word repeated at the position `k` (`k - p · min ((k - 1) / p,
M - 1)` for `k ≥ 1`). -/
def nativePos (p M k : ℕ) : ℕ := if k = 0 then 0 else k - p * min ((k - 1) / p) (M - 1)

theorem nativePos_zero (p M : ℕ) : nativePos p M 0 = 0 := by simp [nativePos]

/-- The native position lies in `[1, p + w]` for `1 ≤ k ≤ N` and is congruent to `k` modulo
`p`. -/
theorem nativePos_facts (hp : 0 < p) (hM : 1 ≤ M) (hN : N = M * p + w) (hw : w < p) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ N) :
    1 ≤ nativePos p M k ∧ nativePos p M k ≤ p + w ∧ nativePos p M k % p = k % p := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  simp only [nativePos, show k ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel]
  have hdm := Nat.div_add_mod (k - 1) p
  have hmod := Nat.mod_lt (k - 1) hp
  set a := (k - 1) / p with ha
  set r := (k - 1) % p with hr
  have hkN : k ≤ (m + 1) * p + w := hN ▸ hk
  have e1 : (m + 1) * p = p * m + p := by ring
  by_cases hc : a ≤ m
  · rw [min_eq_left hc]
    have e : k - p * a = r + 1 := by omega
    rw [e]
    refine ⟨by omega, by omega, ?_⟩
    have : k = p * a + (r + 1) := by omega
    rw [this, Nat.mul_add_mod]
  · rw [min_eq_right (by omega)]
    have hpa : p * (m + 1) ≤ p * a := Nat.mul_le_mul_left p (by omega)
    have e1 : (m + 1) * p = p * m + p := by ring
    have e2 : p * (m + 1) = p * m + p := by ring
    refine ⟨by omega, by omega, ?_⟩
    have : k = p * m + (k - p * m) := by omega
    conv_rhs => rw [this]
    rw [Nat.mul_add_mod]

/-- **The nonvariable positions repeat the inner words.**  For a closed word of span
`N = M p + w` and a position `k ≤ N` at which the residue `k % p` does not vary for the label
`ℓ`, the word at `k` is the inner word at `nativePos p M k`. -/
theorem word_eq_inner_nativePos (hp : 2 ≤ p) (hM : 2 ≤ M) (hw : w < p)
    (hN : N = M * p + w) {ℓ : Label} {k : ℕ} (hk : k ≤ N) (hnv : ¬ Varies N p X Y ℓ (k % p)) :
    word X Y ℓ k = word (innerSel p M X) (innerSel p M Y) ℓ (nativePos p M k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · rw [nativePos_zero]
    cases ℓ <;> simp [word, innerSel_lt (by omega : 0 < p)]
  obtain ⟨n1, n2, n3⟩ := nativePos_facts (by omega) (by omega) hN hw hk1 hk
  have hMp : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
  by_cases hlt : nativePos p M k < p
  · have e : word (innerSel p M X) (innerSel p M Y) ℓ (nativePos p M k) =
        word X Y ℓ (nativePos p M k) := by
      cases ℓ <;> simp [word, innerSel_lt hlt]
    rw [e]
    exact not_varies_iff.mp hnv k _ hk (by omega) rfl n3
  · have hge : p ≤ nativePos p M k := not_lt.mp hlt
    have e : word (innerSel p M X) (innerSel p M Y) ℓ (nativePos p M k) =
        word X Y ℓ ((M - 1) * p + nativePos p M k) := by
      cases ℓ <;> simp [word, innerSel_ge hge]
    rw [e]
    have hpos : (M - 1) * p + nativePos p M k ≤ N := by
      obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have : (m + 1) * p = m * p + p := by ring
      omega
    have hmod : ((M - 1) * p + nativePos p M k) % p = k % p := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, n3]
    exact not_varies_iff.mp hnv k _ hk hpos rfl hmod

end SkewRestorationClock.Words
