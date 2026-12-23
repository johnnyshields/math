/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/HHWords.lean (neutral strip)
import SkewRestorationClock.Words.Basic

/-!
# The word facts of a domino with the HH variable slots

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`): when the only varying labeled residues of the closed words are the slots
`(X, s)` and `(Y, t)` (the HH row of `eq:ports`), the first two blocks of the words differ only at
these slots, and the outer bits of the second block are `x₁ = y₁ = 0`, the four word facts
`hY`, `hX`, `hs`, `hz` of `DominoStrip.ofWords` hold with the restored seat `t`.

Sorry-free.
-/

namespace SkewRestorationClock.Words

variable {N p s t : ℕ} {X Y : ℕ → ℤ}

theorem word_Y (i : ℕ) : word X Y .Y i = Y i := by simp [word]
theorem word_X (i : ℕ) : word X Y .X i = X i := by simp [word]

/-- The four word facts for the HH slots. -/
theorem hh_word_facts (hp : 0 < p) (hN : 2 * p ≤ N)
    (hV : ∀ ℓ r, r < p → Varies N p X Y ℓ r → (ℓ = .X ∧ r = s) ∨ (ℓ = .Y ∧ r = t))
    (hY0 : Y 0 = 1) (hy1 : Y (p + t) = 0) (hx1 : X (p + s) = 0) :
    (∀ k, k < 2 * p → Y k = 1 → k ≠ 0 → Y (p + k % p) = 1 ∨ k = t) ∧
    (∀ i, i < p → X (p + i) = 1 → X i = 1) ∧
    Y (p + t) ≠ 1 ∧ (Y p = 1 ∨ t = 0) := by
  have hmod : ∀ i, i < p → i % p = i := fun i hi => Nat.mod_eq_of_lt hi
  have hpm : ∀ i, (p + i) % p = i % p := fun i => by
    rw [Nat.add_comm, Nat.add_mod_right]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk hY hk0
    set r := k % p with hr
    have hrp : r < p := Nat.mod_lt _ hp
    by_cases hv : Varies N p X Y .Y r
    · rcases hV .Y r hrp hv with ⟨h, _⟩ | ⟨_, hrt⟩
      · exact absurd h (by simp)
      · have hq : k / p < 2 := by
          by_contra h
          have : 2 * p ≤ k / p * p := Nat.mul_le_mul_right p (by omega)
          have := Nat.div_add_mod k p
          nlinarith
        have hk' := Nat.div_add_mod k p
        interval_cases hq' : k / p
        · right; omega
        · exfalso
          have : k = p + t := by omega
          rw [this, hy1] at hY; exact absurd hY (by norm_num)
    · left
      have := not_varies_iff.mp hv k (p + r) (by omega) (by omega) hr.symm
        (by rw [hpm, hmod r hrp])
      rw [word_Y, word_Y] at this
      rw [← this]; exact hY
  · intro i hi hx
    by_cases hv : Varies N p X Y .X i
    · rcases hV .X i hi hv with ⟨_, his⟩ | ⟨h, _⟩
      · subst his; rw [hx1] at hx; exact absurd hx (by norm_num)
      · exact absurd h (by simp)
    · have := not_varies_iff.mp hv (p + i) i (by omega) (by omega)
        (by rw [hpm, hmod i hi]) (hmod i hi)
      rw [word_X, word_X] at this
      rw [← this]; exact hx
  · rw [hy1]; norm_num
  · by_cases hv : Varies N p X Y .Y 0
    · rcases hV .Y 0 hp hv with ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd h (by simp)
      · right; exact h.symm
    · left
      have := not_varies_iff.mp hv p 0 (by omega) (by omega) (by simp) (by simp)
      rw [word_Y, word_Y] at this
      rw [this]; exact hY0

end SkewRestorationClock.Words
