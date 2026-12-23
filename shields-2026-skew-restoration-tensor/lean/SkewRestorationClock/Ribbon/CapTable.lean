/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/CapTable.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Words.Signals
import SkewRestorationClock.Words.PropTwoSlots

/-!
# The four head lists

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, «The actual end counts», `eq:cap-table`).

For the words `(X, Y)` of a diagram of span `N = M p + w` the head of the block `j` is the pair
`headLists` of the row set `{r ≤ w : X (j p + r) = 1}` and the column set
`{r ≤ w : Y (j p + r) = 1}`.  `slotHead cs s t R C x y` is the pair `(R, C)` with the variable
slots of the type `cs` at the phases `(s, t)` reset as `eq:ports` prescribes for the outer bits
`(x, y)`.

* `blockHead_eq`: if the entries at the nonslot phases repeat on every block and the ports read
  the outer bits `(x_j, y_j)`, the head of the block `j` is `slotHead` of the head of the block 0
  at `(x_j, y_j)`.
* `capTable_HH`, `capTable_VV`, `capTable_HV`, `capTable_VH`: the table `eq:cap-table`, with
  `(R, C)` the head at the outer bits `(1, 1)`, `Z_0`, `Z_1` the neutral heads at `(0, 0)`,
  `(1, 1)`, the initial proper head `I` the head at `(0, 1)` without the column `0`, and the
  terminal proper head `T` the head at `(1, 0)` without the row `w`.
* `capTable_of_chart`: the same for the heads `I`, `T` of the words of a diagram with the
  two-slot structure of `prop_two_slots`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Words

/-- The row set and column set of the head `[j p, j p + w]` of a pair of words. -/
def headLists (X Y : ℕ → ℤ) (p w j : ℕ) : Finset ℕ × Finset ℕ :=
  ((Finset.range (w + 1)).filter fun r => X (j * p + r) = 1,
    (Finset.range (w + 1)).filter fun r => Y (j * p + r) = 1)

/-- The phases of the variable slots in the row list. -/
def rowSlots : AttachCase → ℕ → ℕ → Finset ℕ
  | .a, s, _ => {s}
  | .b, _, t => {t}
  | .c, s, t => {s, t}
  | .d, _, _ => ∅

/-- The phases of the variable slots in the column list. -/
def colSlots : AttachCase → ℕ → ℕ → Finset ℕ
  | .a, _, t => {t}
  | .b, s, _ => {s}
  | .c, _, _ => ∅
  | .d, s, t => {t, s}

/-- Whether the row slot `r` is present for the outer bits `(x, y)`
(`X_s = x`, `X_t = 1 - y`). -/
def rowSlotVal (cs : AttachCase) (s : ℕ) (x y : ℤ) (r : ℕ) : Bool :=
  match cs with
  | .a => decide (x = 1)
  | .b => decide (y = 0)
  | .c => if r = s then decide (x = 1) else decide (y = 0)
  | .d => false

/-- Whether the column slot `r` is present for the outer bits `(x, y)`
(`Y_t = y`, `Y_s = 1 - x`). -/
def colSlotVal (cs : AttachCase) (t : ℕ) (x y : ℤ) (r : ℕ) : Bool :=
  match cs with
  | .a => decide (y = 1)
  | .b => decide (x = 0)
  | .c => false
  | .d => if r = t then decide (y = 1) else decide (x = 0)

/-- The lists `(R, C)` with the variable slots reset to the outer bits `(x, y)`. -/
def slotHead (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ) (x y : ℤ) : Finset ℕ × Finset ℕ :=
  (R.filter (fun r => r ∉ rowSlots cs s t) ∪
      (rowSlots cs s t).filter (fun r => rowSlotVal cs s x y r = true),
    C.filter (fun r => r ∉ colSlots cs s t) ∪
      (colSlots cs s t).filter (fun r => colSlotVal cs t x y r = true))

theorem slotHead_slotHead (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ) (x y x' y' : ℤ) :
    slotHead cs s t (slotHead cs s t R C x y).1 (slotHead cs s t R C x y).2 x' y' =
      slotHead cs s t R C x' y' := by
  unfold slotHead
  refine Prod.ext ?_ ?_
  · ext r; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  · ext r; simp only [Finset.mem_union, Finset.mem_filter]; tauto

variable {X Y : ℕ → ℤ} {p w M : ℕ} {cs : AttachCase} {s t : ℕ}

/-- The slot value read from the equations of `eq:ports`. -/
theorem portEquations_val {x y : ℤ} {j : ℕ} (hs : s ≠ t ∨ ¬ cs.IsMixed)
    (h : PortEquations cs X Y p s t j x y) :
    (∀ r ∈ rowSlots cs s t, (X (j * p + r) = 1 ↔ rowSlotVal cs s x y r = true)) ∧
    (∀ r ∈ colSlots cs s t, (Y (j * p + r) = 1 ↔ colSlotVal cs t x y r = true)) := by
  cases cs
  · obtain ⟨h1, h2⟩ := h
    simp only [rowSlots, colSlots, Finset.mem_singleton, forall_eq, rowSlotVal, colSlotVal,
      decide_eq_true_eq]
    omega
  · obtain ⟨h1, h2⟩ := h
    simp only [rowSlots, colSlots, Finset.mem_singleton, forall_eq, rowSlotVal, colSlotVal,
      decide_eq_true_eq]
    omega
  · obtain ⟨h1, h2⟩ := h
    have hst : s ≠ t := by simpa [AttachCase.IsMixed] using hs
    simp only [rowSlots, colSlots, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, rowSlotVal, colSlotVal, ↓reduceIte,
      ite_eq_right_iff.mpr (fun h => absurd h hst.symm), decide_eq_true_eq,
      Finset.notMem_empty, false_imp_iff, imp_true_iff, and_true]
    omega
  · obtain ⟨h1, h2⟩ := h
    have hst : s ≠ t := by simpa [AttachCase.IsMixed] using hs
    simp only [rowSlots, colSlots, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, rowSlotVal, colSlotVal, ↓reduceIte,
      ite_eq_right_iff.mpr (fun h => absurd h hst), decide_eq_true_eq,
      Finset.notMem_empty, false_imp_iff, imp_true_iff, true_and]
    omega

theorem rowSlots_le (hs : s ≤ w) (ht : t ≤ w) {r : ℕ} (h : r ∈ rowSlots cs s t) : r ≤ w := by
  cases cs <;> simp [rowSlots] at h <;> omega

theorem colSlots_le (hs : s ≤ w) (ht : t ≤ w) {r : ℕ} (h : r ∈ colSlots cs s t) : r ≤ w := by
  cases cs <;> simp [colSlots] at h <;> omega

/-- **The head of a block.**  If the entries at the nonslot phases of the block `j` repeat those
of the block `0` and the ports read the outer bits `(x, y)`, the head of the block `j` is the
head of the block `0` with the slots reset to `(x, y)`. -/
theorem blockHead_eq {j : ℕ} {x y : ℤ} (hs : s ≤ w) (ht : t ≤ w) (hst : s ≠ t ∨ ¬ cs.IsMixed)
    (hrep : ∀ r, r ≤ w → (r ∉ rowSlots cs s t → X (j * p + r) = X r) ∧
      (r ∉ colSlots cs s t → Y (j * p + r) = Y r))
    (hp : PortEquations cs X Y p s t j x y) :
    headLists X Y p w j = slotHead cs s t (headLists X Y p w 0).1 (headLists X Y p w 0).2 x y := by
  obtain ⟨hrow, hcol⟩ := portEquations_val (cs := cs) (s := s) (t := t) hst hp
  unfold headLists slotHead
  refine Prod.ext ?_ ?_
  · ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, zero_mul, zero_add]
    by_cases hr : r ∈ rowSlots cs s t
    · have := rowSlots_le hs ht hr
      have h1 := hrow r hr
      constructor
      · rintro ⟨-, h2⟩; exact Or.inr ⟨hr, h1.mp h2⟩
      · rintro (⟨⟨-, h2⟩, h3⟩ | ⟨-, h2⟩)
        · exact absurd hr h3
        · exact ⟨by omega, h1.mpr h2⟩
    · constructor
      · rintro ⟨h1, h2⟩; exact Or.inl ⟨⟨h1, by rw [← (hrep r (by omega)).1 hr]; exact h2⟩, hr⟩
      · rintro (⟨⟨h1, h2⟩, -⟩ | ⟨h1, -⟩)
        · exact ⟨h1, by rw [(hrep r (by omega)).1 hr]; exact h2⟩
        · exact absurd h1 hr
  · ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, zero_mul, zero_add]
    by_cases hr : r ∈ colSlots cs s t
    · have := colSlots_le hs ht hr
      have h1 := hcol r hr
      constructor
      · rintro ⟨-, h2⟩; exact Or.inr ⟨hr, h1.mp h2⟩
      · rintro (⟨⟨-, h2⟩, h3⟩ | ⟨-, h2⟩)
        · exact absurd hr h3
        · exact ⟨by omega, h1.mpr h2⟩
    · constructor
      · rintro ⟨h1, h2⟩; exact Or.inl ⟨⟨h1, by rw [← (hrep r (by omega)).2 hr]; exact h2⟩, hr⟩
      · rintro (⟨⟨h1, h2⟩, -⟩ | ⟨h1, -⟩)
        · exact ⟨h1, by rw [(hrep r (by omega)).2 hr]; exact h2⟩
        · exact absurd h1 hr

/-! ## The table -/

section Table

variable {R C : Finset ℕ}

/-- `eq:cap-table`, HH: `I = (R - s, C - 0)`, `Z_0 = (R - s, C - t)`, `Z_1 = (R, C)`,
`T = (R - w, C - t)`, with `(R, C)` the head at the outer bits `(1, 1)` (`s ∈ R`, `t ∈ C`). -/
theorem capTable_HH (hs : s ∈ R) (ht : t ∈ C) :
    slotHead .a s t R C 0 1 = (R.erase s, C) ∧ slotHead .a s t R C 0 0 = (R.erase s, C.erase t) ∧
    slotHead .a s t R C 1 1 = (R, C) ∧ slotHead .a s t R C 1 0 = (R, C.erase t) := by
  unfold slotHead
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine Prod.ext ?_ ?_ <;> ext r <;>
    simp [rowSlots, colSlots, rowSlotVal, colSlotVal] <;> grind

/-- `eq:cap-table`, VV: `I = (R, (C + s) - 0)`, `Z_0 = (R + t, C + s)`, `Z_1 = (R, C)`,
`T = ((R + t) - w, C)` (`t ∉ R`, `s ∉ C`). -/
theorem capTable_VV (ht : t ∉ R) (hs : s ∉ C) :
    slotHead .b s t R C 0 1 = (R, insert s C) ∧
    slotHead .b s t R C 0 0 = (insert t R, insert s C) ∧
    slotHead .b s t R C 1 1 = (R, C) ∧ slotHead .b s t R C 1 0 = (insert t R, C) := by
  unfold slotHead
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine Prod.ext ?_ ?_ <;> ext r <;>
    simp [rowSlots, colSlots, rowSlotVal, colSlotVal] <;> grind

/-- `eq:cap-table`, HV: `I = (R - s, C - 0)`, `Z_0 = ((R - s) + t, C)`, `Z_1 = (R, C)`,
`T = ((R + t) - w, C)` (`s ∈ R`, `t ∉ R`, `s ≠ t`). -/
theorem capTable_HV (hs : s ∈ R) (ht : t ∉ R) :
    slotHead .c s t R C 0 1 = (R.erase s, C) ∧
    slotHead .c s t R C 0 0 = (insert t (R.erase s), C) ∧
    slotHead .c s t R C 1 1 = (R, C) ∧ slotHead .c s t R C 1 0 = (insert t R, C) := by
  have hst : s ≠ t := fun h => ht (h ▸ hs)
  unfold slotHead
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine Prod.ext ?_ ?_ <;> ext r <;>
    simp [rowSlots, colSlots, rowSlotVal, colSlotVal] <;> grind

/-- `eq:cap-table`, VH: `I = (R, (C + s) - 0)`, `Z_0 = (R, (C - t) + s)`, `Z_1 = (R, C)`,
`T = (R - w, C - t)` (`t ∈ C`, `s ∉ C`, `s ≠ t`). -/
theorem capTable_VH (ht : t ∈ C) (hs : s ∉ C) :
    slotHead .d s t R C 0 1 = (R, insert s C) ∧
    slotHead .d s t R C 0 0 = (R, insert s (C.erase t)) ∧
    slotHead .d s t R C 1 1 = (R, C) ∧ slotHead .d s t R C 1 0 = (R, C.erase t) := by
  have hst : s ≠ t := fun h => hs (h ▸ ht)
  unfold slotHead
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine Prod.ext ?_ ?_ <;> ext r <;>
    simp [rowSlots, colSlots, rowSlotVal, colSlotVal] <;> grind

end Table

/-- The base lists `(R, C)` have the slots as at the outer bits `(1, 1)`. -/
def IsBase (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ) : Prop :=
  match cs with
  | .a => s ∈ R ∧ t ∈ C
  | .b => t ∉ R ∧ s ∉ C
  | .c => s ∈ R ∧ t ∉ R
  | .d => t ∈ C ∧ s ∉ C

theorem isBase_slotHead {R₀ C₀ : Finset ℕ} (cs : AttachCase) (s t : ℕ)
    (hst : s ≠ t ∨ ¬ cs.IsMixed) :
    IsBase cs s t (slotHead cs s t R₀ C₀ 1 1).1 (slotHead cs s t R₀ C₀ 1 1).2 := by
  have hst' : cs.IsMixed → s ≠ t := fun h => hst.resolve_right (by simpa using h)
  cases cs
  · simp [IsBase, slotHead, rowSlots, colSlots, rowSlotVal, colSlotVal]
  · simp [IsBase, slotHead, rowSlots, colSlots, rowSlotVal, colSlotVal]
  · have := hst' (Or.inl rfl)
    simp [IsBase, slotHead, rowSlots, colSlots, rowSlotVal, colSlotVal, this, Ne.symm this]
  · have := hst' (Or.inr rfl)
    simp [IsBase, slotHead, rowSlots, colSlots, rowSlotVal, colSlotVal, this, Ne.symm this]

/-- **The end heads of a chart as slot resets.**  Suppose the nonslot entries repeat on the blocks
`0` and `M` and the ports read the outer bits `(0, 1)` at the block `0` and `(1, 0)` at the block
`M`.  Then with `(R, C)` the head of the block `0` at the outer bits `(1, 1)` the heads of the
blocks `0` and `M` are the heads at `(0, 1)` and `(1, 0)`. -/
theorem endHeads_eq (hs : s ≤ w) (ht : t ≤ w) (hst : s ≠ t ∨ ¬ cs.IsMixed)
    (hrep : ∀ j, (j = 0 ∨ j = M) → ∀ r, r ≤ w → (r ∉ rowSlots cs s t → X (j * p + r) = X r) ∧
      (r ∉ colSlots cs s t → Y (j * p + r) = Y r))
    (h0 : PortEquations cs X Y p s t 0 0 1) (hM : PortEquations cs X Y p s t M 1 0) :
    let R := (slotHead cs s t (headLists X Y p w 0).1 (headLists X Y p w 0).2 1 1).1
    let C := (slotHead cs s t (headLists X Y p w 0).1 (headLists X Y p w 0).2 1 1).2
    IsBase cs s t R C ∧ headLists X Y p w 0 = slotHead cs s t R C 0 1 ∧
      headLists X Y p w M = slotHead cs s t R C 1 0 := by
  intro R C
  have hRC : slotHead cs s t R C = slotHead cs s t (headLists X Y p w 0).1
      (headLists X Y p w 0).2 := by
    funext x y
    exact slotHead_slotHead cs s t _ _ 1 1 x y
  refine ⟨isBase_slotHead cs s t hst, ?_, ?_⟩
  · rw [hRC]
    exact blockHead_eq hs ht hst (hrep 0 (Or.inl rfl)) h0
  · rw [hRC]
    exact blockHead_eq hs ht hst (hrep M (Or.inr rfl)) hM

theorem mem_rowSlots_iff (cs : AttachCase) (s t r : ℕ) :
    r ∈ rowSlots cs s t ↔ (Label.X, r) ∈ portSlots cs s t := by
  cases cs <;> simp [rowSlots, portSlots]

theorem mem_colSlots_iff (cs : AttachCase) (s t r : ℕ) :
    r ∈ colSlots cs s t ↔ (Label.Y, r) ∈ portSlots cs s t := by
  cases cs <;> simp [colSlots, portSlots]

/-- **`eq:cap-table`.**  For a connected `B` of span `M p + w`, `p, M ≥ 2`, with at most two
varying labeled residues modulo `p`, there are the type `cs` and phases `(s, t)` of its chart
and head lists `(R, C)` (the head at the outer bits `(1, 1)`) with `IsBase`, such that the initial
proper head `I` (the head of the block `0` without the column `0`) and the terminal proper head
`T` (the head of the block `M` without the row `w`) are the entries of the table:
HH `I = (R - s, C - 0)`, `T = (R - w, C - t)`; VV `I = (R, (C + s) - 0)`,
`T = ((R + t) - w, C)`; HV `I = (R - s, C - 0)`, `T = ((R + t) - w, C)`; VH
`I = (R, (C + s) - 0)`, `T = (R - w, C - t)`.  The neutral heads `Z_0`, `Z_1` are `slotHead` at
`(0, 0)`, `(1, 1)` and are given in `capTable_HH`, `capTable_VV`, `capTable_HV`, `capTable_VH`. -/
theorem capTable_of_diagram {B : Diagram} (hB : IsConnectedSkew B) {p M w : ℕ} (hp : 2 ≤ p)
    (hM : 2 ≤ M) (hw : w < p) (hN : span B = M * p + w)
    (hV : (diagramVariesSet B p).card ≤ 2) :
    ∃ (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ), s ≤ w ∧ t ≤ w ∧ IsBase cs s t R C ∧
      diagramVariesSet B p = portSlots cs s t ∧
      ((cs = .a → ((headLists (wordX B) (wordY B) p w 0).1,
            (headLists (wordX B) (wordY B) p w 0).2.erase 0) = (R.erase s, C.erase 0) ∧
          ((headLists (wordX B) (wordY B) p w M).1.erase w,
            (headLists (wordX B) (wordY B) p w M).2) = (R.erase w, C.erase t)) ∧
        (cs = .b → ((headLists (wordX B) (wordY B) p w 0).1,
            (headLists (wordX B) (wordY B) p w 0).2.erase 0) = (R, (insert s C).erase 0) ∧
          ((headLists (wordX B) (wordY B) p w M).1.erase w,
            (headLists (wordX B) (wordY B) p w M).2) = ((insert t R).erase w, C)) ∧
        (cs = .c → ((headLists (wordX B) (wordY B) p w 0).1,
            (headLists (wordX B) (wordY B) p w 0).2.erase 0) = (R.erase s, C.erase 0) ∧
          ((headLists (wordX B) (wordY B) p w M).1.erase w,
            (headLists (wordX B) (wordY B) p w M).2) = ((insert t R).erase w, C)) ∧
        (cs = .d → ((headLists (wordX B) (wordY B) p w 0).1,
            (headLists (wordX B) (wordY B) p w 0).2.erase 0) = (R, (insert s C).erase 0) ∧
          ((headLists (wordX B) (wordY B) p w M).1.erase w,
            (headLists (wordX B) (wordY B) p w M).2) = (R.erase w, C.erase t))) := by
  obtain ⟨-, χ, h1, h2, h3, h4, hDM, -, -, -, -, -, -, -, s, t, hph, hs, ht, hset, hports⟩ :=
    prop_two_slots hB hp hM hw hN hV
  have hcw := closedWord_wordX_wordY hB
  have hmix : s ≠ t ∨ ¬ χ.ω.case.IsMixed := by
    obtain ⟨⟨-, -, -, -⟩, -, -, hm, -, -⟩ := MarkedInner.HasPhases.facts h1.2.2.2 hph
    by_cases hc : χ.ω.case.IsMixed
    · exact Or.inl (by have := hm hc; omega)
    · exact Or.inr hc
  have hpb : ∀ j, j ≤ M → j * p + w ≤ span B := fun j hj => by
    have : j * p ≤ M * p := Nat.mul_le_mul_right p hj
    omega
  have hrep : ∀ j, j ≤ M → ∀ r, r ≤ w →
      (r ∉ rowSlots χ.ω.case s t → wordX B (j * p + r) = wordX B r) ∧
      (r ∉ colSlots χ.ω.case s t → wordY B (j * p + r) = wordY B r) := by
    intro j hj r hr
    have hmod : (j * p + r) % p = r := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have key : ∀ ℓ : Label, (ℓ, r) ∉ portSlots χ.ω.case s t →
        word (wordX B) (wordY B) ℓ (j * p + r) = word (wordX B) (wordY B) ℓ r := by
      intro ℓ hℓ
      have hnv : ¬ Varies (span B) p (wordX B) (wordY B) ℓ r := fun hv => hℓ (by
        rw [← hset]; exact mem_variesSet.mpr ⟨by omega, hv⟩)
      exact not_varies_iff.mp hnv (j * p + r) r (by have := hpb j hj; omega) (by omega) hmod
        (Nat.mod_eq_of_lt (by omega))
    exact ⟨fun h => key .X (by rwa [← mem_rowSlots_iff]), fun h => key .Y (by
      rwa [← mem_colSlots_iff])⟩
  have h0 : PortEquations χ.ω.case (wordX B) (wordY B) p s t 0 0 1 := by
    have := hports 0 (by omega)
    simpa [wordX_zero, wordY_zero] using this
  have hMp : PortEquations χ.ω.case (wordX B) (wordY B) p s t M 1 0 := by
    have := hports M (by omega)
    have e1 := wordX_span h1.1
    have e2 := wordY_span h1.1
    rw [hDM] at e1 e2
    rwa [e1, e2] at this
  obtain ⟨hb, hI, hT⟩ := endHeads_eq (cs := χ.ω.case) (M := M) hs ht hmix
    (fun j hj r hr => hrep j (by rcases hj with rfl | rfl <;> omega) r hr) h0 hMp
  set R := (slotHead χ.ω.case s t (headLists (wordX B) (wordY B) p w 0).1
    (headLists (wordX B) (wordY B) p w 0).2 1 1).1
  set C := (slotHead χ.ω.case s t (headLists (wordX B) (wordY B) p w 0).1
    (headLists (wordX B) (wordY B) p w 0).2 1 1).2
  refine ⟨χ.ω.case, s, t, R, C, hs, ht, hb, hset, ?_, ?_, ?_, ?_⟩ <;> intro hc <;>
    rw [hI, hT] <;> simp only [hc] at hb ⊢
  · have hb' : s ∈ R ∧ t ∈ C := hb
    obtain ⟨e1, -, -, e4⟩ := capTable_HH hb'.1 hb'.2
    rw [e1, e4]; exact ⟨rfl, rfl⟩
  · have hb' : t ∉ R ∧ s ∉ C := hb
    obtain ⟨e1, -, -, e4⟩ := capTable_VV hb'.1 hb'.2
    rw [e1, e4]; exact ⟨rfl, rfl⟩
  · have hb' : s ∈ R ∧ t ∉ R := hb
    obtain ⟨e1, -, -, e4⟩ := capTable_HV hb'.1 hb'.2
    rw [e1, e4]; exact ⟨rfl, rfl⟩
  · have hb' : t ∈ C ∧ s ∉ C := hb
    obtain ⟨e1, -, -, e4⟩ := capTable_VH hb'.1 hb'.2
    rw [e1, e4]; exact ⟨rfl, rfl⟩

/-! ## Non-vacuity

The chart figure `domino ∘_ω E` (span `8`, pitch `3`, width `2`) has the structure of
`capTable_of_diagram`. -/

example : ∃ (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ), s ≤ 2 ∧ t ≤ 2 ∧ IsBase cs s t R C := by
  have hB : IsConnectedSkew (MarkedInner.compose domino chartFigureInner) := by decide +kernel
  have hN : span (MarkedInner.compose domino chartFigureInner) = 2 * 3 + 2 := by decide +kernel
  have hV : (diagramVariesSet (MarkedInner.compose domino chartFigureInner) 3).card ≤ 2 := by
    decide +kernel
  obtain ⟨cs, s, t, R, C, h1, h2, h3, -⟩ := capTable_of_diagram hB (p := 3) (M := 2) (w := 2)
    (by norm_num) le_rfl (by norm_num) hN hV
  exact ⟨cs, s, t, R, C, h1, h2, h3⟩

end SkewRestorationClock.Ribbon
