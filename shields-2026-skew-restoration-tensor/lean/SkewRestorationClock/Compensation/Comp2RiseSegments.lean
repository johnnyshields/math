/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2RiseSegments.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2UnionWalk

/-!
# Segments between consecutive permanent rises

`prop:private-period`: "From each rise to just before the next, the first pair is `11`, total
excess is one and the remainder is weak."

For `W : ℕ → ℤ` with `W 0 = 0`, steps of size at most one, `W (n + d) = W n + M` and `W n ≥ 1` for
`n ≥ 1` (so `M ≥ 1`):

* `exists_rise_level`: every level `ℓ ≥ 0` is the height of a permanent rise;
* `next_rise`: the rise after a rise `k` is the rise at the level `W k + 1`, and no position
  strictly between is a rise;
* `segment_weak`: on the segment from a rise `k` to the next rise `k'` the step at `k` is `+1`, the
  total gain is one, and after the first step the walk stays at or above its level there and returns
  to it at `k'` (the remainder has total excess zero and nonnegative prefixes).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

section Segments

variable {W : ℕ → ℤ} {d : ℕ} {M : ℤ}

/-- Every nonnegative level is the height of a permanent rise. -/
theorem exists_rise_level (hstep : ∀ k, W (k + 1) ≤ W k + 1 ∧ W k - 1 ≤ W (k + 1))
    (hper : ∀ n, W (n + d) = W n + M) (h0 : W 0 = 0) (hpos : ∀ n, 1 ≤ n → 1 ≤ W n) (hd : 0 < d)
    {ℓ : ℤ} (hℓ : 0 ≤ ℓ) : ∃ k, W k = ℓ ∧ IsRise W k := by
  have hM : 1 ≤ M := by
    have := hper 0
    have := hpos d hd
    simp at *
    omega
  have hmul := walk_add_mul (W := W) (d := d) (M := M) hper
  obtain ⟨k, -, hk1, hk2⟩ := exists_lastVisit hstep h0 hℓ (N := (ℓ.toNat + 1) * d) (by
    intro j hj
    have hq : ℓ.toNat + 1 ≤ j / d := (Nat.le_div_iff_mul_le hd).2 hj
    have hr : 0 ≤ W (j % d) := by
      rcases Nat.eq_zero_or_pos (j % d) with h | h
      · rw [h, h0]
      · have := hpos _ h; omega
    have hj' : j = j % d + (j / d) * d := by
      have := Nat.mod_add_div j d
      nlinarith [Nat.mul_comm d (j / d)]
    have hw : W j = W (j % d) + (j / d : ℕ) * M := by
      conv_lhs => rw [hj']
      exact hmul _ _
    have hq' : (ℓ.toNat + 1 : ℤ) ≤ (j / d : ℕ) := by exact_mod_cast hq
    have := Int.self_le_toNat ℓ
    nlinarith)
  exact ⟨k, hk1, hk2⟩

/-- The next permanent rise sits at the level one higher, and no position between is a rise. -/
theorem next_rise (hstep : ∀ k, W (k + 1) ≤ W k + 1 ∧ W k - 1 ≤ W (k + 1))
    (hper : ∀ n, W (n + d) = W n + M) (h0 : W 0 = 0) (hpos : ∀ n, 1 ≤ n → 1 ≤ W n) (hd : 0 < d)
    {k : ℕ} (hk : IsRise W k) :
    ∃ k', k < k' ∧ IsRise W k' ∧ W k' = W k + 1 ∧ ∀ j, k < j → j < k' → ¬ IsRise W j := by
  have hk0 : 0 ≤ W k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, h0]
    · have := hpos _ h; omega
  obtain ⟨k', hk'1, hk'2⟩ := exists_rise_level hstep hper h0 hpos hd (ℓ := W k + 1) (by omega)
  have hlt : k < k' := hk.lt_of_level_lt hk'2 (by omega)
  refine ⟨k', hlt, hk'2, hk'1, ?_⟩
  intro j hj1 hj2 hj
  have h1 := hk j hj1
  have h2 := hj k' hj2
  omega

/-- On the segment from a rise `k` to the next rise `k'`: the first step is `+1`, the total gain is
one, and the remainder starts and ends at the level `W (k + 1)` and never drops below it. -/
theorem segment_weak (hstep : ∀ k, W (k + 1) ≤ W k + 1 ∧ W k - 1 ≤ W (k + 1)) {k k' : ℕ}
    (hk : IsRise W k) (hk' : IsRise W k') (hlev : W k' = W k + 1) :
    W (k + 1) = W k + 1 ∧ W k' = W (k + 1) ∧ k + 1 ≤ k' ∧
      ∀ j, k + 1 ≤ j → W (k + 1) ≤ W j := by
  have h1 := IsRise.step_one hstep hk
  have hlt : k < k' := hk.lt_of_level_lt hk' (by omega)
  exact ⟨h1, by omega, hlt, fun j hj => IsRise.stays hstep hk hj⟩

end Segments

end SkewRestorationClock.Compensation
