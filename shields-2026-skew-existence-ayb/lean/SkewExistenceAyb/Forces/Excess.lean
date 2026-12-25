/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.StepDown

/-!
# The excess of the union of two endings

Two balanced endings `B`, `C` which both contain the seats of a mask `Z` of deficiency one each
differ from `Z` by one seat, so their union (inputs of either, tests of both) has excess at most
one.  This is the bound `#S_i ≤ #P_i + 1` of `ending_masks`.

* `union_excess_le`: the count.
* `ending_excess`: with a head-one homogeneous input on the union, the excess is exactly one.

That the endings are balanced and contain `Z_i` (first-item separation on the capped masks, and
the turns) is not proved.
-/

namespace SkewExistenceAyb.Forces

open Finset

variable {α : Type*} [DecidableEq α]

/-- **The union of two balanced endings over one mask of deficiency one** has excess at most
one.  A mask contains `Z` when it has the inputs of `Z` and no test outside those of `Z`. -/
theorem union_excess_le {SZ PZ SB PB SC PC : Finset α} (deficiency : PZ.card = SZ.card + 1)
    (balB : SB.card = PB.card) (balC : SC.card = PC.card)
    (sB : SZ ⊆ SB) (pB : PB ⊆ PZ) (sC : SZ ⊆ SC) (pC : PC ⊆ PZ) :
    (SB ∪ SC).card ≤ (PB ∩ PC).card + 1 := by
  -- each ending changes exactly one seat of `Z`
  have one : ∀ S P : Finset α, S.card = P.card → SZ ⊆ S → P ⊆ PZ →
      (S \ SZ).card + (PZ \ P).card = 1 := by
    intro S P bal s p
    rw [card_sdiff_of_subset s, card_sdiff_of_subset p]
    have := card_le_card s
    have := card_le_card p
    omega
  have hB := one SB PB balB sB pB
  have hC := one SC PC balC sC pC
  have inputs : (SB ∪ SC).card ≤ SZ.card + (SB \ SZ).card + (SC \ SZ).card := by
    have sub : SB ∪ SC ⊆ SZ ∪ (SB \ SZ) ∪ (SC \ SZ) := by
      intro x hx
      simp only [mem_union, mem_sdiff] at hx ⊢
      by_cases h : x ∈ SZ
      · exact Or.inl (Or.inl h)
      rcases hx with hx | hx
      · exact Or.inl (Or.inr ⟨hx, h⟩)
      · exact Or.inr ⟨hx, h⟩
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    exact Nat.add_le_add_right (card_union_le _ _) _
  have tests : PZ.card ≤ (PB ∩ PC).card + (PZ \ PB).card + (PZ \ PC).card := by
    have sub : PZ ⊆ PB ∩ PC ∪ (PZ \ PB) ∪ (PZ \ PC) := by
      intro x hx
      simp only [mem_union, mem_inter, mem_sdiff]
      by_cases b : x ∈ PB
      · by_cases c : x ∈ PC
        · exact Or.inl (Or.inl ⟨b, c⟩)
        · exact Or.inr ⟨hx, c⟩
      · exact Or.inl (Or.inr ⟨hx, b⟩)
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    exact Nat.add_le_add_right (card_union_le _ _) _
  omega

/-- With a head-one homogeneous input the excess of the union is exactly one. -/
theorem ending_excess {n : ℕ} {SZ PZ SB PB SC PC : Finset (Fin (n + 1))}
    (deficiency : PZ.card = SZ.card + 1) (balB : SB.card = PB.card) (balC : SC.card = PC.card)
    (sB : SZ ⊆ SB) (pB : PB ⊆ PZ) (sC : SZ ⊆ SC) (pC : PC ⊆ PZ)
    {v : Fin (n + 1) → HField} (hv : v ∈ homog (SB ∪ SC) (PB ∩ PC)) (head : v 0 ≠ 0) :
    (SB ∪ SC).card = (PB ∩ PC).card + 1 :=
  excess_one_of_le hv head (union_excess_le deficiency balB balC sB pB sC pC)

/-- The hypotheses of `union_excess_le` with two different endings and excess one. -/
example : ∃ SZ PZ SB PB SC PC : Finset ℕ, PZ.card = SZ.card + 1 ∧ SB.card = PB.card ∧
    SC.card = PC.card ∧ SZ ⊆ SB ∧ PB ⊆ PZ ∧ SZ ⊆ SC ∧ PC ⊆ PZ ∧
    (SB ∪ SC).card = (PB ∩ PC).card + 1 :=
  ⟨∅, {1}, {0}, {1}, ∅, ∅, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩

end SkewExistenceAyb.Forces
