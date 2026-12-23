-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Clock/PrivateHeights.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Clock/PrivateHeights.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Clock/PrivateHeights.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Clock.Synchronization

/-!
# Private positions have the same indicator difference one block `B` up

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "Their private height words agree".

The height `hgtN ρ κ' t` (columns at most `t` minus rows at most `t`) is `g`-periodic above `u`
(`hper`) and equal to one at the singleton positions `u + b g` (`hsing`).  Then it is invariant
under the shift by `k g` for every `t ≥ u` (`hgt_shift`), and so at a private position `q` with
`q + B g` below the top, the difference of the column and row indicators of `q` equals that of
`q + B g` (`priv_iff`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset

section Shift

variable {m : ℕ}

theorem hgt_shift (ρ κ' : Fin m → ℕ) (g u L : ℕ)
    (hper : ∀ t, u < t → t + g < L * g → hgtN ρ κ' (t + g) = hgtN ρ κ' t)
    (hsing : ∀ b < L, hgtN ρ κ' (u + b * g) = 1) :
    ∀ k t, u ≤ t → t + k * g < L * g → hgtN ρ κ' (t + k * g) = hgtN ρ κ' t := by
  intro k t ht h
  rcases eq_or_lt_of_le ht with rfl | hlt
  · have hk : k < L := by
      by_contra hc
      push Not at hc
      have := Nat.mul_le_mul_right g hc
      omega
    rw [hsing k hk]
    have := hsing 0 (by omega)
    simpa using this.symm
  · induction k with
    | zero => simp
    | succ k ih =>
      have h1 : t + k * g < L * g := by
        have : (k + 1) * g = k * g + g := by ring
        omega
      have e : t + (k + 1) * g = (t + k * g) + g := by ring
      rw [e, hper (t + k * g) (by omega) (by omega), ih h1]

theorem priv_iff (ρ κ' : Fin m → ℕ) (hρ : Function.Injective ρ) (hκ : Function.Injective κ')
    {g u L B i d : ℕ} (hi : i + B < L) (hd1 : u < d) (hd2 : d < g)
    (hper : ∀ t, u < t → t + g < L * g → hgtN ρ κ' (t + g) = hgtN ρ κ' t)
    (hsing : ∀ b < L, hgtN ρ κ' (u + b * g) = 1) :
    (((∃ j, κ' j = i * g + d) ∧ ¬ ∃ i', ρ i' = i * g + d) ↔
        ((∃ j, κ' j = (i + B) * g + d) ∧ ¬ ∃ i', ρ i' = (i + B) * g + d)) ∧
      (((∃ i', ρ i' = i * g + d) ∧ ¬ ∃ j, κ' j = i * g + d) ↔
        ((∃ i', ρ i' = (i + B) * g + d) ∧ ¬ ∃ j, κ' j = (i + B) * g + d)) := by
  have hq1 : 1 ≤ i * g + d := by omega
  have e : (i + B) * g + d = (i * g + d) + B * g := by ring
  have hlt : (i * g + d) + B * g < L * g := by
    have h1 : (i + B + 1) * g ≤ L * g := Nat.mul_le_mul_right g hi
    have h2 : (i + B + 1) * g = (i + B) * g + g := by ring
    have h3 : (i + B) * g = i * g + B * g := by ring
    omega
  have s1 := hgt_shift ρ κ' g u L hper hsing B (i * g + d) (by omega) hlt
  have s2 := hgt_shift ρ κ' g u L hper hsing B (i * g + d - 1) (by omega) (by omega)
  have e1 := hgt_step ρ κ' hρ hκ hq1
  have e2 := hgt_step ρ κ' hρ hκ (t := (i + B) * g + d) (by omega)
  have e3 : (i + B) * g + d - 1 = (i * g + d - 1) + B * g := by omega
  rw [e3, s2, e, s1] at e2
  rw [e1] at e2
  rw [e]
  by_cases a : ∃ j, κ' j = i * g + d <;> by_cases b : ∃ i', ρ i' = i * g + d <;>
    by_cases a' : ∃ j, κ' j = i * g + d + B * g <;> by_cases b' : ∃ i', ρ i' = i * g + d + B * g <;>
    simp_all
  all_goals omega

end Shift

end SkewRibbonPeriod
