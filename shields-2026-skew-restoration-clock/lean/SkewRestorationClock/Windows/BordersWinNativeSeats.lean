/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Windows.BordersWinNativeFinite

/-!
# The seats of the four heads of a slot table

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:native-pair`, `eq:cap-table`): "The two caps differ in exactly the two descending slots."

For every attachment case, the labeled supports `seats` of `slotHead cs s t R C x y` at the bits
`(x, y) ∈ {0, 1}²` are `T ∪ [x = 0] {σ} ∪ [y = 1] {τ}` with `T` the seats at `(1, 0)` and `σ ≠ τ`
two seats outside `T` (`seats_slotHead`).  So the initial head `(0, 1)` is `T ∪ {σ, τ}` and the two
neutral choices `(0, 0)`, `(1, 1)` are `T ∪ {σ}`, `T ∪ {τ}` (`seats_neutral`); `finite_native`
(`BordersWinNativeFinite`) then applies.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Ribbon

/-- The two descending slots of the table, as seats. -/
def slotSeats : AttachCase → ℕ → ℕ → (ℕ ⊕ ℕ) × (ℕ ⊕ ℕ)
  | .a, s, t => (Sum.inr s, Sum.inl t)
  | .b, s, t => (Sum.inl s, Sum.inr t)
  | .c, s, t => (Sum.inr s, Sum.inr t)
  | .d, s, t => (Sum.inl s, Sum.inl t)

theorem slotSeats_ne (cs : AttachCase) {s t : ℕ} (hst : s ≠ t ∨ ¬ cs.IsMixed) :
    (slotSeats cs s t).1 ≠ (slotSeats cs s t).2 := by
  cases cs <;> simp [slotSeats, AttachCase.IsMixed] at hst ⊢ <;> omega

/-- **The seats of the head at the bits `(x, y)`**: those at `(1, 0)` plus the first slot seat when
`x = 0` and the second when `y = 1`. -/
theorem seats_slotHead (cs : AttachCase) {s t w : ℕ} (hs : s ≤ w) (ht : t ≤ w)
    (hst : s ≠ t ∨ ¬ cs.IsMixed) (R C : Finset ℕ) {x y : ℤ} (hx : x = 0 ∨ x = 1)
    (hy : y = 0 ∨ y = 1) :
    seats w (slotHead cs s t R C x y).1 (slotHead cs s t R C x y).2 =
      seats w (slotHead cs s t R C 1 0).1 (slotHead cs s t R C 1 0).2 ∪
        (if x = 0 then {(slotSeats cs s t).1} else ∅) ∪
        (if y = 1 then {(slotSeats cs s t).2} else ∅) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> ext z <;> rcases z with c | r <;>
    cases cs <;> simp [seats, slotHead, slotSeats, rowSlots, colSlots, rowSlotVal, colSlotVal,
      AttachCase.IsMixed] at hst ⊢ <;> grind

/-- The two slot seats are outside the seats of the terminal head `(1, 0)`. -/
theorem slotSeats_notMem (cs : AttachCase) {s t w : ℕ} (hs : s ≤ w) (ht : t ≤ w)
    (hst : s ≠ t ∨ ¬ cs.IsMixed) (R C : Finset ℕ) :
    (slotSeats cs s t).1 ∉ seats w (slotHead cs s t R C 1 0).1 (slotHead cs s t R C 1 0).2 ∧
      (slotSeats cs s t).2 ∉ seats w (slotHead cs s t R C 1 0).1 (slotHead cs s t R C 1 0).2 := by
  cases cs <;> simp [seats, slotHead, slotSeats, rowSlots, colSlots, rowSlotVal, colSlotVal,
    AttachCase.IsMixed] at hst ⊢ <;> grind

/-- **The cap table in seats**: the two neutral choices are the terminal head plus one of the two
slot seats, and the initial head is the terminal head plus both. -/
theorem seats_neutral (cs : AttachCase) {s t w : ℕ} (hs : s ≤ w) (ht : t ≤ w)
    (hst : s ≠ t ∨ ¬ cs.IsMixed) (R C : Finset ℕ) :
    let T := seats w (slotHead cs s t R C 1 0).1 (slotHead cs s t R C 1 0).2
    seats w (slotHead cs s t R C 0 0).1 (slotHead cs s t R C 0 0).2 =
        insert (slotSeats cs s t).1 T ∧
      seats w (slotHead cs s t R C 1 1).1 (slotHead cs s t R C 1 1).2 =
        insert (slotSeats cs s t).2 T ∧
      seats w (slotHead cs s t R C 0 1).1 (slotHead cs s t R C 0 1).2 \ T =
        {(slotSeats cs s t).1, (slotSeats cs s t).2} := by
  intro T
  obtain ⟨h1, h2⟩ := slotSeats_notMem cs hs ht hst R C
  have a := seats_slotHead cs hs ht hst R C (x := 0) (y := 0) (Or.inl rfl) (Or.inl rfl)
  have b := seats_slotHead cs hs ht hst R C (x := 1) (y := 1) (Or.inr rfl) (Or.inr rfl)
  have c := seats_slotHead cs hs ht hst R C (x := 0) (y := 1) (Or.inl rfl) (Or.inr rfl)
  refine ⟨?_, ?_, ?_⟩
  · rw [a]; simp only [if_true, if_neg (by norm_num : ¬ ((0 : ℤ) = 1)), Finset.union_empty]
    rw [Finset.union_comm, Finset.singleton_union]
  · rw [b]; simp only [if_true, if_neg (by norm_num : ¬ ((1 : ℤ) = 0)), Finset.union_empty,
      Finset.empty_union]
    rw [Finset.union_comm, Finset.singleton_union]
  · rw [c]; simp only [if_true]
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    constructor
    · rintro ⟨(h | h) | h, hz⟩
      · exact absurd h hz
      · exact Or.inl h
      · exact Or.inr h
    · rintro (rfl | rfl)
      · exact ⟨Or.inl (Or.inr rfl), h1⟩
      · exact ⟨Or.inr rfl, h2⟩

/-- **`lem:native-pair`, the finite step on the head lists**: a head whose seats lie between those
of the terminal head `(1, 0)` and the initial head `(0, 1)` of the slot table and which has one more
seat than the terminal head has the seats of one of the two neutral choices. -/
theorem native_of_slot_bounds (cs : AttachCase) {s t w : ℕ} (hs : s ≤ w) (ht : t ≤ w)
    (hst : s ≠ t ∨ ¬ cs.IsMixed) (R C : Finset ℕ) {R' C' : Finset ℕ}
    (hTS : seats w (slotHead cs s t R C 1 0).1 (slotHead cs s t R C 1 0).2 ⊆ seats w R' C')
    (hSI : seats w R' C' ⊆ seats w (slotHead cs s t R C 0 1).1 (slotHead cs s t R C 0 1).2)
    (hcard : (seats w R' C').card =
      (seats w (slotHead cs s t R C 1 0).1 (slotHead cs s t R C 1 0).2).card + 1) :
    seats w R' C' = seats w (slotHead cs s t R C 0 0).1 (slotHead cs s t R C 0 0).2 ∨
      seats w R' C' = seats w (slotHead cs s t R C 1 1).1 (slotHead cs s t R C 1 1).2 := by
  obtain ⟨e0, e1, eI⟩ := seats_neutral cs hs ht hst R C
  rw [e0, e1]
  exact finite_native (slotSeats_ne cs hst) eI hTS hSI hcard

/-- The terminal head has `w` seats as soon as a neutral choice is balanced. -/
theorem card_terminal_of_neutral_balanced (cs : AttachCase) {s t w : ℕ} (hs : s ≤ w) (ht : t ≤ w)
    (hst : s ≠ t ∨ ¬ cs.IsMixed) (R C : Finset ℕ)
    (hR : (slotHead cs s t R C 0 0).1 ⊆ Finset.range (w + 1))
    (hbal : (slotHead cs s t R C 0 0).1.card = (slotHead cs s t R C 0 0).2.card) :
    (seats w (slotHead cs s t R C 1 0).1 (slotHead cs s t R C 1 0).2).card = w := by
  obtain ⟨e0, -, -⟩ := seats_neutral cs hs ht hst R C
  obtain ⟨h1, -⟩ := slotSeats_notMem cs hs ht hst R C
  have := card_seats_of_balanced hR hbal
  rw [e0, Finset.card_insert_of_notMem h1] at this
  omega

end SkewRestorationClock.Windows
