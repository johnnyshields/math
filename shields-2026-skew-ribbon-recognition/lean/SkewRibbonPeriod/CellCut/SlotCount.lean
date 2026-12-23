-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/SlotCount.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Ring.Int.Parity

/-!
# Slot loss at a live cut

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), the subsection "The original unit records and
simultaneous cut signs" (`eq:central-slot-loss`, `eq:all-cut-sign`).

The set `𝒮` of `a` proper cells splits into the part at or below the lower endpoint `b₀`, the part
at or above the upper endpoint `A₀`, and the open middle, since neither endpoint belongs to `𝒮`.
The central ribbon has `c + 1 - |𝒮 ≤ b₀| - |𝒮 ≥ A₀|` rows and its corrected vertex `1 + |𝒮 ∩
(b₀, A₀)|` slots, so `c - a` slots are lost.  A diagonal with `ℓ` positive parts and `e` empty slots
out of `D - r` total has sign `(-1)^{ℓ+e-1} = (-1)^{D-r-1}`.

Sorry-free.
-/

namespace SkewRibbonPeriod

/-- A set avoiding both endpoints splits into below, above, and the open middle. -/
theorem card_split (S : Finset ℕ) {b A : ℕ} (hb : b ∉ S) (hA : A ∉ S) (hbA : b ≤ A) :
    (S.filter (· ≤ b)).card + (S.filter (A ≤ ·)).card +
      (S.filter (fun e => b < e ∧ e < A)).card = S.card := by
  have h1 : S.filter (· ≤ b) = S.filter (· < b) := by
    ext e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨he, hle⟩
      exact ⟨he, lt_of_le_of_ne hle (fun h => hb (h ▸ he))⟩
    · rintro ⟨he, hlt⟩
      exact ⟨he, hlt.le⟩
  have h2 : S.filter (A ≤ ·) = S.filter (A < ·) := by
    ext e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨he, hle⟩
      exact ⟨he, lt_of_le_of_ne hle (fun h => hA (h ▸ he))⟩
    · rintro ⟨he, hlt⟩
      exact ⟨he, hlt.le⟩
  rw [h1, h2]
  have hdis : Disjoint (S.filter (· < b)) (S.filter (fun e => b < e ∧ e < A)) := by
    rw [Finset.disjoint_filter]; intro e _ h h'; omega
  have hdis2 : Disjoint (S.filter (· < b) ∪ S.filter (fun e => b < e ∧ e < A))
      (S.filter (A < ·)) := by
    rw [Finset.disjoint_left]
    intro e he he'
    simp only [Finset.mem_union, Finset.mem_filter] at he he'
    omega
  have hu : S.filter (· < b) ∪ S.filter (fun e => b < e ∧ e < A) ∪ S.filter (A < ·) = S := by
    ext e
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((h | h) | h) <;> exact h.1
    · intro he
      have hb' : e ≠ b := fun h => hb (h ▸ he)
      have hA' : e ≠ A := fun h => hA (h ▸ he)
      rcases lt_or_gt_of_ne hb' with h | h
      · exact Or.inl (Or.inl ⟨he, h⟩)
      rcases lt_or_gt_of_ne hA' with h' | h'
      · exact Or.inl (Or.inr ⟨he, h, h'⟩)
      · exact Or.inr ⟨he, h'⟩
  have := congrArg Finset.card hu
  rw [Finset.card_union_of_disjoint hdis2, Finset.card_union_of_disjoint hdis] at this
  omega

/-- The central ribbon has `c + 1 - x - y` rows and the vertex `1 + z` slots, `x + y + z = a`;
the loss is `c - a = r`. -/
theorem slot_loss {c a x y z : ℕ} (hxyz : x + y + z = a) (hac : a ≤ c) :
    (c + 1 - x - y) - (1 + z) = c - a := by
  omega

/-- A diagonal of `ℓ` positive parts and `e` empty slots, `ℓ + e = D - r` slots in all, carries the
sign `(-1)^(D - r - 1)`. -/
theorem cut_sign {D r ℓ e : ℕ} (h : ℓ + e = D - r) :
    ((-1 : ℤ) ^ (ℓ + e - 1)) = (-1) ^ (D - r - 1) := by
  rw [h]

end SkewRibbonPeriod
