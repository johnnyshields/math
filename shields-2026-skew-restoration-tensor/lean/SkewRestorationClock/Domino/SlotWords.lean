/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SlotWords.lean (neutral strip)
import SkewRestorationClock.Domino.HHWords

/-!
# The word facts from the slot conditions

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`): the first two blocks of the closed words agree except at the varying labeled
residues, so the four word facts `hY`, `hX`, `hs`, `hz` of `DominoStrip.ofWords` reduce to a
condition on each varying slot.

`slot_word_facts`: if every varying `(X, r)` satisfies `X_{p+r} = 1 → X_r = 1`, every varying
`(Y, r)` satisfies `Y_r = 1 → Y_{p+r} = 1 ∨ r = s`, `Y_{p+s} ≠ 1` and `Y_0 = 1`, then the four word
facts hold with the seat `s`.  Table of the slot values `(block 0, block 1)` for the domino outer
(block bits `(x₀,y₀) = (0,1)`, `(x₁,y₁) = (e,e)`):

* HH: `X_s: (0,e)`, `Y_t: (1,e)`; VV: `X_t: (0,1-e)`, `Y_s: (1,1-e)`;
* HV: `X_s: (0,e)`, `X_t: (0,1-e)`; VH: `Y_t: (1,e)`, `Y_s: (1,1-e)`.

The condition holds for HH with `e = 0` (seat `t`), VV with `e = 1` (seat `s`) and VH with either
`e` (seat `t` for `e = 0`, `s` for `e = 1`); for the other combinations an `X` slot has
values `(0,1)`.

Sorry-free.
-/

namespace SkewRestorationClock.Words

variable {N p s : ℕ} {X Y : ℕ → ℤ}

theorem slot_word_facts (hp : 0 < p) (hN : 2 * p ≤ N)
    (hX : ∀ r, r < p → Varies N p X Y .X r → X (p + r) = 1 → X r = 1)
    (hY : ∀ r, r < p → Varies N p X Y .Y r → Y r = 1 → Y (p + r) = 1 ∨ r = s)
    (hs : Y (p + s) ≠ 1) (hY0 : Y 0 = 1) :
    (∀ k, k < 2 * p → Y k = 1 → k ≠ 0 → Y (p + k % p) = 1 ∨ k = s) ∧
    (∀ i, i < p → X (p + i) = 1 → X i = 1) ∧
    Y (p + s) ≠ 1 ∧ (Y p = 1 ∨ s = 0) := by
  have hmod : ∀ i, i < p → i % p = i := fun i hi => Nat.mod_eq_of_lt hi
  have hpm : ∀ i, (p + i) % p = i % p := fun i => by
    rw [Nat.add_comm, Nat.add_mod_right]
  refine ⟨?_, ?_, hs, ?_⟩
  · intro k hk hy hk0
    set r := k % p with hr
    have hrp : r < p := Nat.mod_lt _ hp
    by_cases hv : Varies N p X Y .Y r
    · have hq : k / p < 2 := by
        by_contra h
        have : 2 * p ≤ k / p * p := Nat.mul_le_mul_right p (by omega)
        have := Nat.div_add_mod k p
        nlinarith
      have hk' := Nat.div_add_mod k p
      interval_cases hq' : k / p
      · have hkr : k = r := by omega
        rw [hkr] at hy
        rcases hY r hrp hv hy with h | h
        · left; exact h
        · right; omega
      · have hkr : k = p + r := by omega
        left; rw [← hkr]; exact hy
    · left
      have := not_varies_iff.mp hv k (p + r) (by omega) (by omega) hr.symm
        (by rw [hpm, hmod r hrp])
      rw [word_Y, word_Y] at this
      rw [← this]; exact hy
  · intro i hi hx
    by_cases hv : Varies N p X Y .X i
    · exact hX i hi hv hx
    · have := not_varies_iff.mp hv (p + i) i (by omega) (by omega)
        (by rw [hpm, hmod i hi]) (hmod i hi)
      rw [word_X, word_X] at this
      rw [← this]; exact hx
  · by_cases hv : Varies N p X Y .Y 0
    · rcases hY 0 hp hv hY0 with h | h
      · left; exact h
      · right; exact h.symm
    · left
      have := not_varies_iff.mp hv p 0 (by omega) (by omega) (by simp) (by simp)
      rw [word_Y, word_Y] at this
      rw [this]; exact hY0

end SkewRestorationClock.Words

namespace SkewRestorationClock.Words

variable {N p r : ℕ} {X Y : ℕ → ℤ}

/-- **The word facts for an output seat.**  If every varying `(X, r')` satisfies
`X_{p+r'} = 1 → X_{r'} = 1 ∨ r' = r` and every varying `(Y, r')` satisfies
`Y_{r'} = 1 → Y_{p+r'} = 1`, with `Y_0 = 1`, then: `Y_k = 1` (`k < 2p`, `k ≠ 0`) implies
`Y_{p + k mod p} = 1`; `X_{p+i} = 1` and `i ≠ r` imply `X_i = 1`; and `Y_p = 1`. -/
theorem slot_word_facts_out (hp : 0 < p) (hN : 2 * p ≤ N)
    (hX : ∀ r', r' < p → Varies N p X Y .X r' → X (p + r') = 1 → X r' = 1 ∨ r' = r)
    (hY : ∀ r', r' < p → Varies N p X Y .Y r' → Y r' = 1 → Y (p + r') = 1)
    (hY0 : Y 0 = 1) :
    (∀ k, k < 2 * p → Y k = 1 → k ≠ 0 → Y (p + k % p) = 1) ∧
    (∀ i, i < p → X (p + i) = 1 → i ≠ r → X i = 1) ∧ Y p = 1 := by
  have hmod : ∀ i, i < p → i % p = i := fun i hi => Nat.mod_eq_of_lt hi
  have hpm : ∀ i, (p + i) % p = i % p := fun i => by
    rw [Nat.add_comm, Nat.add_mod_right]
  refine ⟨?_, ?_, ?_⟩
  · intro k hk hy hk0
    set r' := k % p with hr
    have hrp : r' < p := Nat.mod_lt _ hp
    by_cases hv : Varies N p X Y .Y r'
    · have hq : k / p < 2 := by
        by_contra h
        have : 2 * p ≤ k / p * p := Nat.mul_le_mul_right p (by omega)
        have := Nat.div_add_mod k p
        nlinarith
      have hk' := Nat.div_add_mod k p
      interval_cases hq' : k / p
      · have hkr : k = r' := by omega
        rw [hkr] at hy
        exact hY r' hrp hv hy
      · have hkr : k = p + r' := by omega
        rw [← hkr]; exact hy
    · have := not_varies_iff.mp hv k (p + r') (by omega) (by omega) hr.symm
        (by rw [hpm, hmod r' hrp])
      rw [word_Y, word_Y] at this
      rw [← this]; exact hy
  · intro i hi hx hir
    by_cases hv : Varies N p X Y .X i
    · rcases hX i hi hv hx with h | h
      · exact h
      · exact absurd h hir
    · have := not_varies_iff.mp hv (p + i) i (by omega) (by omega)
        (by rw [hpm, hmod i hi]) (hmod i hi)
      rw [word_X, word_X] at this
      rw [← this]; exact hx
  · by_cases hv : Varies N p X Y .Y 0
    · exact hY 0 hp hv hY0
    · have := not_varies_iff.mp hv p 0 (by omega) (by omega) (by simp) (by simp)
      rw [word_Y, word_Y] at this
      rw [this]; exact hY0

end SkewRestorationClock.Words
