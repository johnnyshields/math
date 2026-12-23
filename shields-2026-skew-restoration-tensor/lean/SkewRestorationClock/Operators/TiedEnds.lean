/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/TiedEnds.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.TiedWords

/-!
# The heights of the initial and terminal heads from the neutral head

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `eq:cap-table`: "At `a > 0` the weak height increases by one on
`[0, a)` only") and «The end inclusions for ribbon outers» (`sec:heads`, `lem:tied`: "Clipping at one
end only shortens that component").

The lists of the initial head `slotHead 0 1`, the neutral heads `slotHead b b` and the terminal head
`slotHead 1 0` differ in exactly one slot position each (`slotD_init`, `slotD_term`), where the neutral
head has one more row or one fewer column than the initial head, and the terminal head one more row or
one fewer column than the neutral head.  Hence `H(j p + r) = 1 + H(r) - [a ≤ r]` for a neutral block
`j`, and `H(M p + r) = H(p + r) - [a' ≤ r]` for the terminal block.  With the positivity of the heights
of a closed word, the initial and terminal heads have the heights `1` at `d` and at `N - (d + 1)` once
the neutral head has the heights `1` at `p + d` and `p + (w - d - 1)` (`tied_ends`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Ribbon Finset

/-- The indicator of a finite set of phases. -/
def indZ (S : Finset ℕ) (i : ℕ) : ℤ := if i ∈ S then 1 else 0

/-- The signed indicator `[i ∈ C] - [i ∈ R]` of the head `slotHead cs s t R C x y`. -/
def slotD (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ) (x y : ℤ) (i : ℕ) : ℤ :=
  indZ (slotHead cs s t R C x y).2 i - indZ (slotHead cs s t R C x y).1 i

/-- A neutral head differs from the initial head in one slot position. -/
theorem slotD_init (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ) (hmix : s ≠ t ∨ ¬ cs.IsMixed)
    {b : ℤ} (hb : b = 0 ∨ b = 1) :
    ∃ a, (a = s ∨ a = t) ∧ ∀ i, slotD cs s t R C b b i =
      slotD cs s t R C 0 1 i - (if i = a then 1 else 0) := by
  have hst : cs = .c ∨ cs = .d → s ≠ t := fun h => by
    rcases hmix with h' | h'
    · exact h'
    · exfalso; apply h'; rcases h with rfl | rfl <;> simp [AttachCase.IsMixed]
  rcases hb with rfl | rfl <;> cases cs <;>
  first
  | (refine ⟨s, Or.inl rfl, fun i => ?_⟩
     simp only [slotD, indZ, slotHead, rowSlots, colSlots, rowSlotVal, colSlotVal,
       Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, Finset.mem_insert]
     split_ifs <;> simp_all <;> omega)
  | (refine ⟨t, Or.inr rfl, fun i => ?_⟩
     simp only [slotD, indZ, slotHead, rowSlots, colSlots, rowSlotVal, colSlotVal,
       Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, Finset.mem_insert]
     split_ifs <;> simp_all <;> omega)

/-- The terminal head differs from a neutral head in one slot position. -/
theorem slotD_term (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ) (hmix : s ≠ t ∨ ¬ cs.IsMixed)
    {b : ℤ} (hb : b = 0 ∨ b = 1) :
    ∃ a, (a = s ∨ a = t) ∧ ∀ i, slotD cs s t R C 1 0 i =
      slotD cs s t R C b b i - (if i = a then 1 else 0) := by
  have hst : cs = .c ∨ cs = .d → s ≠ t := fun h => by
    rcases hmix with h' | h'
    · exact h'
    · exfalso; apply h'; rcases h with rfl | rfl <;> simp [AttachCase.IsMixed]
  rcases hb with rfl | rfl <;> cases cs <;>
  first
  | (refine ⟨s, Or.inl rfl, fun i => ?_⟩
     simp only [slotD, indZ, slotHead, rowSlots, colSlots, rowSlotVal, colSlotVal,
       Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, Finset.mem_insert]
     split_ifs <;> simp_all <;> omega)
  | (refine ⟨t, Or.inr rfl, fun i => ?_⟩
     simp only [slotD, indZ, slotHead, rowSlots, colSlots, rowSlotVal, colSlotVal,
       Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, Finset.mem_insert]
     split_ifs <;> simp_all <;> omega)

/-- The bits of a block are the indicators of its head lists. -/
theorem bit_eq_indZ (X Y : ℕ → ℤ) (p w j : ℕ) {i : ℕ} (hi : i ≤ w)
    (hbX : X (j * p + i) = 0 ∨ X (j * p + i) = 1) (hbY : Y (j * p + i) = 0 ∨ Y (j * p + i) = 1) :
    X (j * p + i) = indZ (headLists X Y p w j).1 i ∧ Y (j * p + i) = indZ (headLists X Y p w j).2 i := by
  simp only [headLists, indZ, Finset.mem_filter, Finset.mem_range]
  constructor <;> split_ifs with h <;> [skip; skip; skip; skip] <;> first | omega | (exfalso; omega)

/-- The height of the block `j` at the phase `r`, from its head lists and the height before it. -/
theorem height_block_lists (X Y : ℕ → ℤ) (p w j : ℕ) (hj : 1 ≤ j * p)
    (hpre : wordHeight X Y (j * p - 1) = 1)
    (hbin : ∀ i, i ≤ w → (X (j * p + i) = 0 ∨ X (j * p + i) = 1) ∧
      (Y (j * p + i) = 0 ∨ Y (j * p + i) = 1)) {r : ℕ} (hr : r ≤ w) :
    wordHeight X Y (j * p + r) = 1 + ∑ i ∈ range (r + 1),
      (indZ (headLists X Y p w j).2 i - indZ (headLists X Y p w j).1 i) := by
  rw [wordHeight_block X Y (j * p) r hj, hpre]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiw : i ≤ w := by have := Finset.mem_range.mp hi; omega
  obtain ⟨h1, h2⟩ := bit_eq_indZ X Y p w j hiw (hbin i hiw).1 (hbin i hiw).2
  rw [h1, h2]

/-- The height of the initial block. -/
theorem height_block_zero (X Y : ℕ → ℤ) (p w : ℕ)
    (hbin : ∀ i, i ≤ w → (X i = 0 ∨ X i = 1) ∧ (Y i = 0 ∨ Y i = 1)) {r : ℕ} (hr : r ≤ w) :
    wordHeight X Y r = ∑ i ∈ range (r + 1),
      (indZ (headLists X Y p w 0).2 i - indZ (headLists X Y p w 0).1 i) := by
  unfold wordHeight
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiw : i ≤ w := by have := Finset.mem_range.mp hi; omega
  have := bit_eq_indZ X Y p w 0 hiw (by simpa using (hbin i hiw).1) (by simpa using (hbin i hiw).2)
  simp only [zero_mul, zero_add] at this
  rw [this.1, this.2]

theorem sum_range_ite_eq (r a : ℕ) :
    ∑ i ∈ range (r + 1), (if i = a then (1 : ℤ) else 0) = if a ≤ r then 1 else 0 := by
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_range]
  by_cases h : a ≤ r
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h]

/-- **The initial and terminal heads have the cuts after the leading component and before the
terminal component.**  If the head `1` is a neutral head with the heights `1` at `p + d` and
`p + (w - d - 1)`, the initial head is `slotHead 0 1`, the terminal head `slotHead 1 0`, the heights
before the blocks are `1`, and the heights of the closed word are positive, then `H(d) = 1` and
`H(N - (d + 1)) = 1`, `N = M p + w`. -/
theorem tied_ends (X Y : ℕ → ℤ) {M p w d : ℕ} (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ)
    (hmix : s ≠ t ∨ ¬ cs.IsMixed) (hp : 1 ≤ p) (hdw : d + 1 ≤ w) (hM : 2 ≤ M)
    (hbin : ∀ k, k ≤ M * p + w → (X k = 0 ∨ X k = 1) ∧ (Y k = 0 ∨ Y k = 1))
    (hpos : ∀ k, k < M * p + w → 0 < wordHeight X Y k)
    (hcut : ∀ j, j < M → wordHeight X Y ((j + 1) * p - 1) = 1)
    (h0 : headLists X Y p w 0 = slotHead cs s t R C 0 1)
    (hMh : headLists X Y p w M = slotHead cs s t R C 1 0)
    (h1 : headLists X Y p w 1 = slotHead cs s t R C 0 0 ∨ headLists X Y p w 1 = slotHead cs s t R C 1 1)
    (hlead : wordHeight X Y (p + d) = 1) (htrail : wordHeight X Y (p + (w - d - 1)) = 1) :
    wordHeight X Y d = 1 ∧ wordHeight X Y (M * p + w - (d + 1)) = 1 := by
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
  obtain ⟨a, -, ha⟩ := slotD_init cs s t R C hmix hb
  obtain ⟨a', -, ha'⟩ := slotD_term cs s t R C hmix hb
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
  constructor
  · rw [hs1] at e1
    split_ifs at e1 with h <;> omega
  · rw [hs2] at eM
    split_ifs at eM with h <;> omega

end SkewRestorationClock.Operators
