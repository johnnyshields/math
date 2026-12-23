/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/UniqTotalsCount.lean (dependency closure of the cell admission)
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card

/-!
# The totals on `(0, c)` of the two initial heads from the paper's counts

Formalizes `shields-2026-skew-restoration-clock.tex`, «Heads» (`lem:unique-end`): "No mate initial list can have
`m + 1` starts before `c`, and their total is `2m + 1`. Hence the owning list has `m + 1` and the other `m`."

`totals_of_counts`: let `A` and `B` be the sets of starts of the color in the plain and the turned initial heads
of the mate, within the window `0, …, w`.  If neither contains `0`, none lies beyond `c`, exactly one contains
`c`, the total is `2m + 1`, and each has at most `m` starts strictly between `0` and `c`, the two have the same
number of starts strictly between `0` and `c`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open Finset

/-- **The count of a set of starts, split at `0` and `c`.** -/
theorem card_split_of_le {A : Finset ℕ} {c : ℕ} (hc : 1 ≤ c) (h0 : 0 ∉ A) (hle : ∀ x ∈ A, x ≤ c) :
    A.card = ((Ioo 0 c).filter (· ∈ A)).card + (if c ∈ A then 1 else 0) := by
  classical
  have h1 : A = (Ioo 0 c).filter (· ∈ A) ∪ (if c ∈ A then {c} else ∅) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioo]
    by_cases hcA : c ∈ A
    · simp only [hcA, if_true, Finset.mem_singleton]
      constructor
      · intro hx
        have := hle x hx
        have : x ≠ 0 := fun h => h0 (h ▸ hx)
        by_cases hxc : x = c
        · exact Or.inr hxc
        · exact Or.inl ⟨⟨by omega, by omega⟩, hx⟩
      · rintro (⟨-, hx⟩ | rfl)
        · exact hx
        · exact hcA
    · simp only [hcA, if_false, Finset.notMem_empty, or_false]
      constructor
      · intro hx
        have := hle x hx
        have : x ≠ 0 := fun h => h0 (h ▸ hx)
        have : x ≠ c := fun h => hcA (h ▸ hx)
        exact ⟨⟨by omega, by omega⟩, hx⟩
      · exact fun h => h.2
  conv_lhs => rw [h1]
  rw [Finset.card_union_of_disjoint]
  · by_cases hcA : c ∈ A <;> simp [hcA]
  · by_cases hcA : c ∈ A
    · simp only [hcA, if_true]
      rw [Finset.disjoint_singleton_right]
      simp
    · simp [hcA]

/-- **The plain and the turned initial heads of the mate start a color equally often on `(0, c)`**, from
the total `2m + 1`, the single copy at `c`, and the bound `m` on each side. -/
theorem totals_of_counts {A B : Finset ℕ} {c m : ℕ} (hc : 1 ≤ c) (hA0 : 0 ∉ A) (hB0 : 0 ∉ B)
    (hAle : ∀ x ∈ A, x ≤ c) (hBle : ∀ x ∈ B, x ≤ c)
    (hcAB : (c ∈ A ∧ c ∉ B) ∨ (c ∉ A ∧ c ∈ B)) (hsum : A.card + B.card = 2 * m + 1)
    (hAm : ((Ioo 0 c).filter (· ∈ A)).card ≤ m) (hBm : ((Ioo 0 c).filter (· ∈ B)).card ≤ m) :
    ((Ioo 0 c).filter (· ∈ A)).card = ((Ioo 0 c).filter (· ∈ B)).card := by
  classical
  have hA := card_split_of_le hc hA0 hAle
  have hB := card_split_of_le hc hB0 hBle
  rcases hcAB with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [h1, h2, if_true, if_false] at hA hB
    omega
  · simp only [h1, h2, if_true, if_false] at hA hB
    omega

end SkewRestorationClock.Cell
