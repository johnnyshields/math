/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# Weights of the overlap raws against coarse period differences

For a row position `x` and a column position `y` of a repeated-period board, an entry
`h_{x - y}` with `x - y = n p + w` and `0 ≤ w < p` has filtered weight `n`.  The weight never
exceeds the number of period boundaries between the two positions, and it is strictly smaller
when the row sits below the overlap offset inside its own period.
-/

namespace SkewRestorationBash

namespace PeriodBand

private theorem coarse_gap {p w n x y : ℕ} (hp : 0 < p) (hw : w < p)
    (hxy : x = y + (n * p + w)) :
    (x / p = y / p + n ∧ w ≤ x % p) ∨ (x / p = y / p + n + 1 ∧ x % p < w) := by
  have hx := Nat.div_add_mod x p
  have hy := Nat.div_add_mod y p
  have hxr := Nat.mod_lt x hp
  have hyr := Nat.mod_lt y hp
  set bx := x / p
  set by_ := y / p
  set rx := x % p
  set ry := y % p
  have key : (p : ℤ) * ((bx : ℤ) - by_ - n) = (ry : ℤ) + w - rx := by
    have h1 : (p : ℤ) * bx + rx = (p : ℤ) * by_ + ry + n * p + w := by
      exact_mod_cast (by rw [← hx, ← hy] at hxy; linarith : p * bx + rx = p * by_ + ry + n * p + w)
    linarith
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  have hk : (bx : ℤ) - by_ - n = 0 ∨ (bx : ℤ) - by_ - n = 1 := by
    have hlo : -(p : ℤ) < (ry : ℤ) + w - rx := by
      have : (rx : ℤ) < p := by exact_mod_cast hxr
      omega
    have hhi : (ry : ℤ) + w - rx < 2 * p := by
      have : (ry : ℤ) < p := by exact_mod_cast hyr
      have : (w : ℤ) < p := by exact_mod_cast hw
      omega
    rcases lt_trichotomy ((bx : ℤ) - by_ - n) 0 with h | h | h
    · exfalso
      nlinarith
    · exact Or.inl h
    · by_cases h1 : (bx : ℤ) - by_ - n = 1
      · exact Or.inr h1
      · exfalso
        have h2 : 2 ≤ (bx : ℤ) - by_ - n := by omega
        nlinarith
  rcases hk with h | h
  · left
    refine ⟨by omega, ?_⟩
    rw [h] at key
    omega
  · right
    refine ⟨by omega, ?_⟩
    rw [h] at key
    omega

/-- The weight of `h_{x-y}` is at most the coarse difference. -/
theorem entry_weight_le {p w n x y : ℕ} (hp : 0 < p) (hw : w < p)
    (hxy : x = y + (n * p + w)) : n + y / p ≤ x / p := by
  rcases coarse_gap hp hw hxy with h | h <;> omega

/-- The inequality is strict when the row residue lies below the overlap offset. -/
theorem entry_weight_lt {p w n x y : ℕ} (hp : 0 < p) (hw : w < p)
    (hxy : x = y + (n * p + w)) (hlt : x % p < w) : n + y / p < x / p := by
  rcases coarse_gap hp hw hxy with h | h <;> omega

end PeriodBand

end SkewRestorationBash
