/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionNeutralPair.lean (dependency closure of the cell admission)
import SkewRestorationClock.Ribbon.CapTable

/-!
# The pair of neutral lists is determined by the two caps

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`eq:flags`) and «Calibration on the pitch grid» (`eq:cap-table`): the two neutral choices of a
marked `K` are the initial list and the terminal list with the variable slots reset.

For a base `(cs, s, t, R, C)` of the cap table, the initial list `I = slotHead cs s t R C 0 1`, the
terminal list `T = slotHead cs s t R C 1 0` and the neutral lists `N₀ = slotHead cs s t R C 0 0`,
`N₁ = slotHead cs s t R C 1 1` satisfy one of three normal forms (`slotNf_a`, `slotNf_b`: one row slot and
one column slot, `slotNf_c`: two row slots, `slotNf_d`: two column slots).  The forms have different
row-cardinality jumps `|T.1| - |I.1| = 1, 2, 0`, so two bases with the same caps `I`, `T` have the
same unordered pair of neutral lists: `neutral_pair_eq`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Ribbon

def SlotNFab (I T N0 N1 : Finset ℕ × Finset ℕ) : Prop :=
  ∃ u v, u ∉ I.1 ∧ T.1 = insert u I.1 ∧ v ∉ T.2 ∧ I.2 = insert v T.2 ∧
    ((N0 = (I.1, T.2) ∧ N1 = (T.1, I.2)) ∨ (N0 = (T.1, I.2) ∧ N1 = (I.1, T.2)))

def SlotNFc (I T N0 N1 : Finset ℕ × Finset ℕ) : Prop :=
  ∃ x y, x ≠ y ∧ x ∉ I.1 ∧ y ∉ I.1 ∧ T.1 = insert x (insert y I.1) ∧ I.2 = T.2 ∧
    ((N0 = (insert x I.1, I.2) ∧ N1 = (insert y I.1, I.2)) ∨
      (N0 = (insert y I.1, I.2) ∧ N1 = (insert x I.1, I.2)))

def SlotNFd (I T N0 N1 : Finset ℕ × Finset ℕ) : Prop :=
  ∃ x y, x ≠ y ∧ x ∉ T.2 ∧ y ∉ T.2 ∧ I.2 = insert x (insert y T.2) ∧ I.1 = T.1 ∧
    ((N0 = (I.1, insert x T.2) ∧ N1 = (I.1, insert y T.2)) ∨
      (N0 = (I.1, insert y T.2) ∧ N1 = (I.1, insert x T.2)))

theorem slotNf_a (s t : ℕ) (R C : Finset ℕ) :
    SlotNFab (slotHead .a s t R C 0 1) (slotHead .a s t R C 1 0) (slotHead .a s t R C 0 0)
      (slotHead .a s t R C 1 1) := by
  refine ⟨s, t, ?_, ?_, ?_, ?_, Or.inl ⟨?_, ?_⟩⟩
  · simp [slotHead, rowSlots, rowSlotVal]
  · ext r; simp [slotHead, rowSlots, rowSlotVal] <;> try tauto
  · simp [slotHead, colSlots, colSlotVal]
  · ext r; simp [slotHead, colSlots, colSlotVal] <;> try tauto
  · refine Prod.ext ?_ ?_
    · ext r; simp [slotHead, rowSlots, rowSlotVal]
    · ext r; simp [slotHead, colSlots, colSlotVal]
  · refine Prod.ext ?_ ?_
    · ext r; simp [slotHead, rowSlots, rowSlotVal]
    · ext r; simp [slotHead, colSlots, colSlotVal]

theorem slotNf_b (s t : ℕ) (R C : Finset ℕ) :
    SlotNFab (slotHead .b s t R C 0 1) (slotHead .b s t R C 1 0) (slotHead .b s t R C 0 0)
      (slotHead .b s t R C 1 1) := by
  refine ⟨t, s, ?_, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩
  · simp [slotHead, rowSlots, rowSlotVal]
  · ext r; simp [slotHead, rowSlots, rowSlotVal] <;> try tauto
  · simp [slotHead, colSlots, colSlotVal]
  · ext r; simp [slotHead, colSlots, colSlotVal] <;> try tauto
  · refine Prod.ext ?_ ?_
    · ext r; simp [slotHead, rowSlots, rowSlotVal]
    · ext r; simp [slotHead, colSlots, colSlotVal]
  · refine Prod.ext ?_ ?_
    · ext r; simp [slotHead, rowSlots, rowSlotVal]
    · ext r; simp [slotHead, colSlots, colSlotVal]

theorem slotNf_c {s t : ℕ} (hst : s ≠ t) (R C : Finset ℕ) :
    SlotNFc (slotHead .c s t R C 0 1) (slotHead .c s t R C 1 0) (slotHead .c s t R C 0 0)
      (slotHead .c s t R C 1 1) := by
  refine ⟨s, t, hst, ?_, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩
  · simp [slotHead, rowSlots, rowSlotVal]
  · simp [slotHead, rowSlots, rowSlotVal]
  · ext r; simp [slotHead, rowSlots, rowSlotVal] <;> try tauto
  · ext r; simp [slotHead, colSlots, colSlotVal]
  · refine Prod.ext ?_ ?_
    · ext r; simp [slotHead, rowSlots, rowSlotVal] <;> by_cases h1 : r = s <;> by_cases h2 : r = t <;> simp_all
    · ext r; simp [slotHead, colSlots, colSlotVal]
  · refine Prod.ext ?_ ?_
    · ext r; simp [slotHead, rowSlots, rowSlotVal] <;> by_cases h1 : r = s <;> by_cases h2 : r = t <;> simp_all
    · ext r; simp [slotHead, colSlots, colSlotVal]

theorem slotNf_d {s t : ℕ} (hst : s ≠ t) (R C : Finset ℕ) :
    SlotNFd (slotHead .d s t R C 0 1) (slotHead .d s t R C 1 0) (slotHead .d s t R C 0 0)
      (slotHead .d s t R C 1 1) := by
  refine ⟨t, s, hst.symm, ?_, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩
  · simp [slotHead, colSlots, colSlotVal]
  · simp [slotHead, colSlots, colSlotVal]
  · ext r; simp [slotHead, colSlots, colSlotVal] <;> try tauto
  · ext r; simp [slotHead, rowSlots, rowSlotVal]
  · refine Prod.ext ?_ ?_
    · ext r; simp [slotHead, rowSlots, rowSlotVal]
    · ext r; simp [slotHead, colSlots, colSlotVal] <;> by_cases h1 : r = s <;> by_cases h2 : r = t <;> simp_all
  · refine Prod.ext ?_ ?_
    · ext r; simp [slotHead, rowSlots, rowSlotVal]
    · ext r; simp [slotHead, colSlots, colSlotVal] <;> by_cases h1 : r = s <;> by_cases h2 : r = t <;> simp_all

theorem SlotNFab.rowcard {I T N0 N1 : Finset ℕ × Finset ℕ} (h : SlotNFab I T N0 N1) :
    T.1.card = I.1.card + 1 := by
  obtain ⟨u, v, hu, hT, -⟩ := h
  rw [hT, Finset.card_insert_of_notMem hu]

theorem SlotNFc.rowcard {I T N0 N1 : Finset ℕ × Finset ℕ} (h : SlotNFc I T N0 N1) :
    T.1.card = I.1.card + 2 := by
  obtain ⟨x, y, hxy, hx, hy, hT, -⟩ := h
  rw [hT, Finset.card_insert_of_notMem (by simp [hxy, hx]), Finset.card_insert_of_notMem hy]

theorem SlotNFd.rowcard {I T N0 N1 : Finset ℕ × Finset ℕ} (h : SlotNFd I T N0 N1) :
    T.1.card = I.1.card := by
  obtain ⟨x, y, -, -, -, -, hrow, -⟩ := h
  rw [hrow]

/-- Two normal forms with the same caps have the same unordered pair of neutral lists. -/
theorem slotNF_unique {I T N0 N1 N0' N1' : Finset ℕ × Finset ℕ}
    (h : SlotNFab I T N0 N1 ∨ SlotNFc I T N0 N1 ∨ SlotNFd I T N0 N1)
    (h' : SlotNFab I T N0' N1' ∨ SlotNFc I T N0' N1' ∨ SlotNFd I T N0' N1') :
    N0' = N0 ∨ N0' = N1 := by
  rcases h with h | h | h <;> rcases h' with h' | h' | h'
  · obtain ⟨-, -, -, -, -, -, h1⟩ := h
    obtain ⟨-, -, -, -, -, -, h1'⟩ := h'
    rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h1' with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      simp [a1, a2, b1, b2]
  · have := h.rowcard; have := h'.rowcard; omega
  · have := h.rowcard; have := h'.rowcard; omega
  · have := h.rowcard; have := h'.rowcard; omega
  · obtain ⟨x, y, hxy, hx, hy, hT, hc, h1⟩ := h
    obtain ⟨x', y', hxy', hx', hy', hT', hc', h1'⟩ := h'
    have hx'T : x' ∈ insert x (insert y I.1) := by rw [← hT, hT']; simp
    have hy'T : y' ∈ insert x (insert y I.1) := by rw [← hT, hT']; simp
    simp only [Finset.mem_insert] at hx'T hy'T
    have hx'' : x' = x ∨ x' = y := by tauto
    have hy'' : y' = x ∨ y' = y := by tauto
    rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h1' with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      rcases hx'' with rfl | rfl <;> rcases hy'' with rfl | rfl <;> simp_all
  · have := h.rowcard; have := h'.rowcard; omega
  · have := h.rowcard; have := h'.rowcard; omega
  · have := h.rowcard; have := h'.rowcard; omega
  · obtain ⟨x, y, hxy, hx, hy, hI, hr, h1⟩ := h
    obtain ⟨x', y', hxy', hx', hy', hI', hr', h1'⟩ := h'
    have hx'T : x' ∈ insert x (insert y T.2) := by rw [← hI, hI']; simp
    have hy'T : y' ∈ insert x (insert y T.2) := by rw [← hI, hI']; simp
    simp only [Finset.mem_insert] at hx'T hy'T
    have hx'' : x' = x ∨ x' = y := by tauto
    have hy'' : y' = x ∨ y' = y := by tauto
    rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h1' with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      rcases hx'' with rfl | rfl <;> rcases hy'' with rfl | rfl <;> simp_all

theorem slotNF_of_slot {cs : AttachCase} {s t : ℕ} (hst : s ≠ t ∨ ¬ cs.IsMixed) (R C : Finset ℕ) :
    SlotNFab (slotHead cs s t R C 0 1) (slotHead cs s t R C 1 0) (slotHead cs s t R C 0 0)
        (slotHead cs s t R C 1 1) ∨
      SlotNFc (slotHead cs s t R C 0 1) (slotHead cs s t R C 1 0) (slotHead cs s t R C 0 0)
        (slotHead cs s t R C 1 1) ∨
      SlotNFd (slotHead cs s t R C 0 1) (slotHead cs s t R C 1 0) (slotHead cs s t R C 0 0)
        (slotHead cs s t R C 1 1) := by
  cases cs
  · exact Or.inl (slotNf_a s t R C)
  · exact Or.inl (slotNf_b s t R C)
  · exact Or.inr (Or.inl (slotNf_c (hst.resolve_right (not_not.2 (Or.inl rfl))) R C))
  · exact Or.inr (Or.inr (slotNf_d (hst.resolve_right (not_not.2 (Or.inr rfl))) R C))

/-- **Two bases of the cap table with the same initial and terminal lists have the same pair of
neutral lists.** -/
theorem neutral_pair_eq {cs cs' : AttachCase} {s t s' t' : ℕ} {R C R' C' : Finset ℕ}
    (hst : s ≠ t ∨ ¬ cs.IsMixed) (hst' : s' ≠ t' ∨ ¬ cs'.IsMixed)
    (h01 : slotHead cs s t R C 0 1 = slotHead cs' s' t' R' C' 0 1)
    (h10 : slotHead cs s t R C 1 0 = slotHead cs' s' t' R' C' 1 0) :
    slotHead cs' s' t' R' C' 0 0 = slotHead cs s t R C 0 0 ∨
      slotHead cs' s' t' R' C' 0 0 = slotHead cs s t R C 1 1 := by
  have h := slotNF_of_slot hst R C
  have h' := slotNF_of_slot hst' R' C'
  rw [← h01, ← h10] at h'
  exact slotNF_unique h h'

end SkewRestorationClock.Grid
