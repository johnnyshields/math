/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsEnds.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Strip.WordsPorts

/-!
# The end heads of a strip against its neutral head

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`eq:cap-table`, `lem:tied`): the head lists of the strip `R ∘_ω E` at the block `0`
(outer bits `(0, 1)`), at the internal blocks (`(0, 0)`, one neutral head) and at the block `N`
(`(1, 0)`) differ only at the variable slots.

`strip_end_lists_initial`: if every slot whose value changes between the bits `(0, 1)` and `(0, 0)`
lies at a phase `≤ d`, the row and column lists of the heads `0` and `1` agree at every position
`≥ d + 1`.  `strip_end_lists_terminal`: if every slot whose value changes between `(0, 0)` and
`(1, 0)` lies at a phase `≥ w - d`, the lists of the heads `N` and `1` agree at every position
`≤ w - d - 1` (`d < w`).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Ribbon

variable {ω : MarkedInner} {s t p : ℕ}

theorem mem_slotHead_rows {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ} {x y : ℤ} {i : ℕ} :
    i ∈ (slotHead cs s t R C x y).1 ↔
      (i ∉ rowSlots cs s t ∧ i ∈ R) ∨ (i ∈ rowSlots cs s t ∧ rowSlotVal cs s x y i = true) := by
  simp only [slotHead, Finset.mem_union, Finset.mem_filter]
  tauto

theorem mem_slotHead_cols {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ} {x y : ℤ} {i : ℕ} :
    i ∈ (slotHead cs s t R C x y).2 ↔
      (i ∉ colSlots cs s t ∧ i ∈ C) ∨ (i ∈ colSlots cs s t ∧ colSlotVal cs t x y i = true) := by
  simp only [slotHead, Finset.mem_union, Finset.mem_filter]
  tauto

/-- Two resets of the slots agree at a position where no slot value changes. -/
theorem slotHead_agree {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ} {x y x' y' : ℤ} {i : ℕ}
    (hr : i ∈ rowSlots cs s t → rowSlotVal cs s x y i = rowSlotVal cs s x' y' i)
    (hc : i ∈ colSlots cs s t → colSlotVal cs t x y i = colSlotVal cs t x' y' i) :
    (i ∈ (slotHead cs s t R C x y).1 ↔ i ∈ (slotHead cs s t R C x' y').1) ∧
      (i ∈ (slotHead cs s t R C x y).2 ↔ i ∈ (slotHead cs s t R C x' y').2) := by
  rw [mem_slotHead_rows, mem_slotHead_rows, mem_slotHead_cols, mem_slotHead_cols]
  constructor
  · by_cases h : i ∈ rowSlots cs s t
    · simp only [h, not_true_eq_false, false_and, true_and, false_or, hr h]
    · simp only [h, not_false_eq_true, true_and, false_and, or_false]
  · by_cases h : i ∈ colSlots cs s t
    · simp only [h, not_true_eq_false, false_and, true_and, false_or, hc h]
    · simp only [h, not_false_eq_true, true_and, false_and, or_false]

/-- **The first head of the strip against its neutral head.** -/
theorem strip_end_lists_initial (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {R : Diagram} (hR : IsConnectedSkew R) {N : ℕ} (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hN : 2 ≤ N) {d : ℕ}
    (hr : ∀ r ∈ rowSlots ω.case s t, r ≤ d ∨
      rowSlotVal ω.case s 0 1 r = rowSlotVal ω.case s 0 0 r)
    (hc : ∀ r ∈ colSlots ω.case s t, r ≤ d ∨
      colSlotVal ω.case t 0 1 r = colSlotVal ω.case t 0 0 r) :
    ∀ i, d + 1 ≤ i →
      ((i ∈ (headLists (wordX (ω.compose R)) (wordY (ω.compose R)) p ω.width 0).1 ↔
          i ∈ (headLists (wordX (ω.compose R)) (wordY (ω.compose R)) p ω.width 1).1) ∧
        (i ∈ (headLists (wordX (ω.compose R)) (wordY (ω.compose R)) p ω.width 0).2 ↔
          i ∈ (headLists (wordX (ω.compose R)) (wordY (ω.compose R)) p ω.width 1).2)) := by
  obtain ⟨Rb, Cb, -, h0, hneut⟩ := strip_heads hω hp hf hph hR hspR hRrow
  intro i hi
  rw [h0, hneut 1 le_rfl (by omega)]
  exact slotHead_agree (fun h => (hr i h).resolve_left (by omega))
    (fun h => (hc i h).resolve_left (by omega))

/-- **The last head of the strip against its neutral head.** -/
theorem strip_end_lists_terminal (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {R : Diagram} (hR : IsConnectedSkew R) {N : ℕ} (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hN : 2 ≤ N) {d : ℕ} (hdw : d < ω.width)
    (hr : ∀ r ∈ rowSlots ω.case s t, ω.width - d ≤ r ∨
      rowSlotVal ω.case s 0 0 r = rowSlotVal ω.case s 1 0 r)
    (hc : ∀ r ∈ colSlots ω.case s t, ω.width - d ≤ r ∨
      colSlotVal ω.case t 0 0 r = colSlotVal ω.case t 1 0 r) :
    ∀ i, i ≤ ω.width - d - 1 →
      ((i ∈ (headLists (wordX (ω.compose R)) (wordY (ω.compose R)) p ω.width N).1 ↔
          i ∈ (headLists (wordX (ω.compose R)) (wordY (ω.compose R)) p ω.width 1).1) ∧
        (i ∈ (headLists (wordX (ω.compose R)) (wordY (ω.compose R)) p ω.width N).2 ↔
          i ∈ (headLists (wordX (ω.compose R)) (wordY (ω.compose R)) p ω.width 1).2)) := by
  obtain ⟨Rb, Cb, -, h0, hneut⟩ := strip_heads hω hp hf hph hR hspR hRrow
  have hM : headLists (wordX (ω.compose R)) (wordY (ω.compose R)) p ω.width N =
      slotHead ω.case s t Rb Cb 1 0 := by
    have := compose_head_eq hω hp hf hph hR (j := N) (by omega)
    have hX := wordX_span hR
    have hY := wordY_span hR
    rw [hspR] at hX hY
    rw [hX, hY, h0, slotHead_slotHead] at this
    exact this
  intro i hi
  rw [hM, hneut 1 le_rfl (by omega)]
  have e := slotHead_agree (cs := ω.case) (s := s) (t := t) (R := Rb) (C := Cb)
    (x := 1) (y := 0) (x' := 0) (y' := 0) (i := i)
    (fun h => ((hr i h).resolve_left (by omega)).symm)
    (fun h => ((hc i h).resolve_left (by omega)).symm)
  exact e

/-- In every attachment case the slots that change between the block-`0` bits `(0, 1)` and the
neutral bits `(0, 0)` are the slot of the phase `t` (`y` port): if `t ≤ d` every slot satisfies the
hypothesis of `strip_end_lists_initial`. -/
theorem slots_initial_of_phase (cs : AttachCase) {s t d : ℕ} (ht : t ≤ d) :
    (∀ r ∈ rowSlots cs s t, r ≤ d ∨ rowSlotVal cs s 0 1 r = rowSlotVal cs s 0 0 r) ∧
      (∀ r ∈ colSlots cs s t, r ≤ d ∨ colSlotVal cs t 0 1 r = colSlotVal cs t 0 0 r) := by
  cases cs <;> refine ⟨fun r hr => ?_, fun r hr => ?_⟩ <;>
    simp only [rowSlots, colSlots, Finset.mem_singleton, Finset.mem_insert,
      Finset.notMem_empty] at hr <;>
    (by_cases hle : r ≤ d
     · exact Or.inl hle
     · right
       have hrt : r ≠ t := by omega
       simp_all [rowSlotVal, colSlotVal])

/-- The slots that change between the neutral bits `(0, 0)` and the block-`N` bits `(1, 0)` are
the slot of the phase `s` (`x` port): if `w - d ≤ s` every slot satisfies the hypothesis of
`strip_end_lists_terminal`. -/
theorem slots_terminal_of_phase (cs : AttachCase) {s t w d : ℕ} (hs : w - d ≤ s) :
    (∀ r ∈ rowSlots cs s t, w - d ≤ r ∨ rowSlotVal cs s 0 0 r = rowSlotVal cs s 1 0 r) ∧
      (∀ r ∈ colSlots cs s t, w - d ≤ r ∨ colSlotVal cs t 0 0 r = colSlotVal cs t 1 0 r) := by
  cases cs <;> refine ⟨fun r hr => ?_, fun r hr => ?_⟩ <;>
    simp only [rowSlots, colSlots, Finset.mem_singleton, Finset.mem_insert,
      Finset.notMem_empty] at hr <;>
    (by_cases hle : w - d ≤ r
     · exact Or.inl hle
     · right
       have hrs : r ≠ s := by omega
       simp_all [rowSlotVal, colSlotVal])

end SkewRestorationClock.Strip
