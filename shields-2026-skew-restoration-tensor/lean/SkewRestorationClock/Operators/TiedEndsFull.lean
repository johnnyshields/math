/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/TiedEndsFull.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.TiedEnds

/-!
# The heights of the initial and terminal heads at both ends of the middle

`tied_ends_full` is `tied_ends` with the two further heights `H(w - d - 1) = 1` (initial head) and
`H(M p + d) = 1` (terminal head), the other ends of the middle `[d + 1, w - d - 1]`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Ribbon Finset

/-- A neutral head differs from the initial head in one slot position, in the signed indicator and in
each list. -/
theorem slotL_init (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ) (hmix : s ≠ t ∨ ¬ cs.IsMixed)
    {b : ℤ} (hb : b = 0 ∨ b = 1) :
    ∃ a, (a = s ∨ a = t) ∧ (∀ i, slotD cs s t R C b b i =
      slotD cs s t R C 0 1 i - (if i = a then 1 else 0)) ∧
      ∀ i, i ≠ a → ((i ∈ (slotHead cs s t R C b b).1 ↔ i ∈ (slotHead cs s t R C 0 1).1) ∧
        (i ∈ (slotHead cs s t R C b b).2 ↔ i ∈ (slotHead cs s t R C 0 1).2)) := by
  have hst : cs = .c ∨ cs = .d → s ≠ t := fun h => by
    rcases hmix with h' | h'
    · exact h'
    · exfalso; apply h'; rcases h with rfl | rfl <;> simp [AttachCase.IsMixed]
  rcases hb with rfl | rfl <;> cases cs <;>
  first
  | (refine ⟨s, Or.inl rfl, fun i => ?_, fun i hi => ?_⟩
     all_goals
     simp only [slotD, indZ, slotHead, rowSlots, colSlots, rowSlotVal, colSlotVal,
       Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, Finset.mem_insert]
     all_goals first | (split_ifs <;> simp_all <;> omega; done) | (simp_all <;> omega; done) | (simp_all; done))
  | (refine ⟨t, Or.inr rfl, fun i => ?_, fun i hi => ?_⟩
     all_goals
     simp only [slotD, indZ, slotHead, rowSlots, colSlots, rowSlotVal, colSlotVal,
       Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, Finset.mem_insert]
     all_goals first | (split_ifs <;> simp_all <;> omega; done) | (simp_all <;> omega; done) | (simp_all; done))

/-- The terminal head differs from a neutral head in one slot position, in the signed indicator and
in each list. -/
theorem slotL_term (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ) (hmix : s ≠ t ∨ ¬ cs.IsMixed)
    {b : ℤ} (hb : b = 0 ∨ b = 1) :
    ∃ a, (a = s ∨ a = t) ∧ (∀ i, slotD cs s t R C 1 0 i =
      slotD cs s t R C b b i - (if i = a then 1 else 0)) ∧
      ∀ i, i ≠ a → ((i ∈ (slotHead cs s t R C 1 0).1 ↔ i ∈ (slotHead cs s t R C b b).1) ∧
        (i ∈ (slotHead cs s t R C 1 0).2 ↔ i ∈ (slotHead cs s t R C b b).2)) := by
  have hst : cs = .c ∨ cs = .d → s ≠ t := fun h => by
    rcases hmix with h' | h'
    · exact h'
    · exfalso; apply h'; rcases h with rfl | rfl <;> simp [AttachCase.IsMixed]
  rcases hb with rfl | rfl <;> cases cs <;>
  first
  | (refine ⟨s, Or.inl rfl, fun i => ?_, fun i hi => ?_⟩
     all_goals
     simp only [slotD, indZ, slotHead, rowSlots, colSlots, rowSlotVal, colSlotVal,
       Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, Finset.mem_insert]
     all_goals first | (split_ifs <;> simp_all <;> omega; done) | (simp_all <;> omega; done) | (simp_all; done))
  | (refine ⟨t, Or.inr rfl, fun i => ?_, fun i hi => ?_⟩
     all_goals
     simp only [slotD, indZ, slotHead, rowSlots, colSlots, rowSlotVal, colSlotVal,
       Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, Finset.mem_insert]
     all_goals first | (split_ifs <;> simp_all <;> omega; done) | (simp_all <;> omega; done) | (simp_all; done))

/-- **`tied_ends` with the heights at both ends of the middle of the initial and terminal heads.** -/
theorem tied_ends_full (X Y : ℕ → ℤ) {M p w d : ℕ} (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ)
    (hmix : s ≠ t ∨ ¬ cs.IsMixed) (hp : 1 ≤ p) (hdw : d + 1 ≤ w) (hdw2 : 2 * d + 1 ≤ w) (hM : 2 ≤ M)
    (hbin : ∀ k, k ≤ M * p + w → (X k = 0 ∨ X k = 1) ∧ (Y k = 0 ∨ Y k = 1))
    (hpos : ∀ k, k < M * p + w → 0 < wordHeight X Y k)
    (hcut : ∀ j, j < M → wordHeight X Y ((j + 1) * p - 1) = 1)
    (h0 : headLists X Y p w 0 = slotHead cs s t R C 0 1)
    (hMh : headLists X Y p w M = slotHead cs s t R C 1 0)
    (h1 : headLists X Y p w 1 = slotHead cs s t R C 0 0 ∨ headLists X Y p w 1 = slotHead cs s t R C 1 1)
    (hlead : wordHeight X Y (p + d) = 1) (htrail : wordHeight X Y (p + (w - d - 1)) = 1) :
    wordHeight X Y d = 1 ∧ wordHeight X Y (M * p + w - (d + 1)) = 1 ∧
      wordHeight X Y (w - d - 1) = 1 ∧ wordHeight X Y (M * p + d) = 1 ∧
      (∀ i, d + 1 ≤ i →
        ((i ∈ (headLists X Y p w 0).1 ↔ i ∈ (headLists X Y p w 1).1) ∧
          (i ∈ (headLists X Y p w 0).2 ↔ i ∈ (headLists X Y p w 1).2))) ∧
      (∀ i, i ≤ w - d - 1 →
        ((i ∈ (headLists X Y p w M).1 ↔ i ∈ (headLists X Y p w 1).1) ∧
          (i ∈ (headLists X Y p w M).2 ↔ i ∈ (headLists X Y p w 1).2))) := by
  have hpre1 : wordHeight X Y (1 * p - 1) = 1 := by
    have := hcut 0 (by omega); simpa using this
  have hpreM : wordHeight X Y (M * p - 1) = 1 := by
    have := hcut (M - 1) (by omega)
    rwa [show M - 1 + 1 = M by omega] at this
  have hMp : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
  have hbin1 : ∀ i, i ≤ w → (X (1 * p + i) = 0 ∨ X (1 * p + i) = 1) ∧
      (Y (1 * p + i) = 0 ∨ Y (1 * p + i) = 1) := fun i hi => hbin _ (by omega)
  have hbinM : ∀ i, i ≤ w → (X (M * p + i) = 0 ∨ X (M * p + i) = 1) ∧
      (Y (M * p + i) = 0 ∨ Y (M * p + i) = 1) := fun i hi => hbin _ (by omega)
  have hbin0 : ∀ i, i ≤ w → (X i = 0 ∨ X i = 1) ∧ (Y i = 0 ∨ Y i = 1) :=
    fun i hi => hbin _ (by omega)
  obtain ⟨b, hb, hb1⟩ : ∃ b : ℤ, (b = 0 ∨ b = 1) ∧ headLists X Y p w 1 = slotHead cs s t R C b b := by
    rcases h1 with h | h
    · exact ⟨0, Or.inl rfl, h⟩
    · exact ⟨1, Or.inr rfl, h⟩
  obtain ⟨a, -, ha, haL⟩ := slotL_init cs s t R C hmix hb
  obtain ⟨a', -, ha', ha'L⟩ := slotL_term cs s t R C hmix hb
  have e1 := height_block_lists X Y p w 1 (by simpa using hp) hpre1 hbin1 (r := d) (by omega)
  have e0 := height_block_zero X Y p w hbin0 (r := d) (by omega)
  have eM := height_block_lists X Y p w M (by nlinarith) hpreM hbinM (r := w - d - 1) (by omega)
  have e1' := height_block_lists X Y p w 1 (by simpa using hp) hpre1 hbin1 (r := w - d - 1) (by omega)
  rw [hb1] at e1 e1'
  rw [h0] at e0
  rw [hMh] at eM
  simp only [slotD] at ha ha'
  have hs1 : ∑ i ∈ range (d + 1), (indZ (slotHead cs s t R C b b).2 i -
      indZ (slotHead cs s t R C b b).1 i) = (∑ i ∈ range (d + 1), (indZ (slotHead cs s t R C 0 1).2 i -
      indZ (slotHead cs s t R C 0 1).1 i)) - (if a ≤ d then 1 else 0) := by
    rw [← sum_range_ite_eq d a, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => ha i
  have hs2 : ∑ i ∈ range (w - d - 1 + 1), (indZ (slotHead cs s t R C 1 0).2 i -
      indZ (slotHead cs s t R C 1 0).1 i) = (∑ i ∈ range (w - d - 1 + 1), (indZ (slotHead cs s t R C b b).2 i -
      indZ (slotHead cs s t R C b b).1 i)) - (if a' ≤ w - d - 1 then 1 else 0) := by
    rw [← sum_range_ite_eq (w - d - 1) a', ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => ha' i
  have hNd : M * p + w - (d + 1) = M * p + (w - d - 1) := by omega
  have pd := hpos d (by nlinarith)
  have pN := hpos (M * p + (w - d - 1)) (by omega)
  rw [one_mul, hlead] at e1
  rw [one_mul, htrail] at e1'
  rw [hNd]
  have e0' := height_block_zero X Y p w hbin0 (r := w - d - 1) (by omega)
  have eM' := height_block_lists X Y p w M (by nlinarith) hpreM hbinM (r := d) (by omega)
  have e1d := e1
  rw [h0] at e0'
  rw [hMh] at eM'
  have hs1' : ∑ i ∈ range (w - d - 1 + 1), (indZ (slotHead cs s t R C b b).2 i -
      indZ (slotHead cs s t R C b b).1 i) = (∑ i ∈ range (w - d - 1 + 1),
      (indZ (slotHead cs s t R C 0 1).2 i - indZ (slotHead cs s t R C 0 1).1 i)) -
        (if a ≤ w - d - 1 then 1 else 0) := by
    rw [← sum_range_ite_eq (w - d - 1) a, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => ha i
  have hs2' : ∑ i ∈ range (d + 1), (indZ (slotHead cs s t R C 1 0).2 i -
      indZ (slotHead cs s t R C 1 0).1 i) = (∑ i ∈ range (d + 1), (indZ (slotHead cs s t R C b b).2 i -
      indZ (slotHead cs s t R C b b).1 i)) - (if a' ≤ d then 1 else 0) := by
    rw [← sum_range_ite_eq d a', ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => ha' i
  have e1dd := height_block_lists X Y p w 1 (by simpa using hp) hpre1 hbin1 (r := d) (by omega)
  rw [hb1] at e1dd
  rw [one_mul, hlead] at e1dd
  have pw := hpos (w - d - 1) (by omega)
  have pMd := hpos (M * p + d) (by omega)
  have had : a ≤ d := by
    rw [hs1] at e1; split_ifs at e1 with h <;> omega
  have hnotM : ¬ a' ≤ w - d - 1 := by
    intro h
    have := eM
    rw [hs2, if_pos h] at this
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs1] at e1
    split_ifs at e1 with h <;> omega
  · rw [hs2] at eM
    split_ifs at eM with h <;> omega
  · rw [hs1'] at e1'
    split_ifs at e1' with h <;> omega
  · rw [hs2'] at eM'
    split_ifs at eM' with h <;> omega
  · intro i hi1
    rw [h0, hb1]
    exact ⟨(haL i (by omega)).1.symm, (haL i (by omega)).2.symm⟩
  · intro i hi1
    rw [hMh, hb1]
    exact ha'L i (by omega)

end SkewRestorationClock.Operators
