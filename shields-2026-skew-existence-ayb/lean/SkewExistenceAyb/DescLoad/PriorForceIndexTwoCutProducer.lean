/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.PriorForceIndexTwoSingleton

/-! # Actual base cuts at a selected ending

The selected least measured row has a real before-cut by the one-gain bound.
A second predecessor cut requires an actual balanced boundary letter. -/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.ForceInputs SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Forces SkewExistenceAyb.ClosingColumn SkewExistenceAyb.ClosingInternal
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Slab SkewExistenceAyb.LastCol
open PowerSeries (coeff)

variable {X : Diagram} {N : ℕ}

/-- A prefix excess-one mass of an actual word is precisely its physical cut. -/
theorem cut_of_initial_prefix_mass (hX : IsConnectedSkew X) {L a : ℕ} (a0 : 0 < a)
    (aL : a ≤ L) (spanFit : a - 1 < span X)
    (mass : ((gapS X 0 L).filter fun x => x.val < a).card =
      ((gapP X 0 L).filter fun x => x.val < a).card + 1) : IsCut X (a - 1) := by
  apply (isCut_iff_window hX (M := L) (c := a - 1) (by omega) spanFit).2
  rw [card_window _ (by omega : 0 + (a - 1) ≤ L),
    card_window _ (by omega : 0 + (a - 1) ≤ L)]
  simp only [zero_le, zero_add, true_and]
  have eq (T : Finset (Fin (L + 1))) :
      T.filter (fun x => x.val ≤ a - 1) = T.filter (fun x => x.val < a) := by
    apply Finset.filter_congr
    intro x hx
    omega
  rw [eq, eq]
  exact mass

/-- The true measured least row of a two-row physical head has the before-cut
required as the singleton's base. This follows from the actual one-gain mass,
not from an assumed cut at the selected row. -/
theorem selected_measured_row_before_cut (hX : IsConnectedSkew X) (hN : span X = N)
    {G C a : ℕ} (col : Fin (C + 1)) (a0 : 0 < a) (ac : a < col.val)
    (room : col.val - a < a)
    (headCap : CutGap X G col.val) (initialCap : IsCut X col.val)
    (visible : ∀ i j : Fin (col.val + 1), i ≤ j → i ≠ 0 → j ≠ Fin.last col.val →
      kernelEntry hX hN (G + i.val) (G + j.val) = kernelEntry hX hN i.val j.val)
    (activeA : columnDifference hX hN G C col a ≠ 0)
    (least : ∀ y < a, columnDifference hX hN G C col y = 0)
    (chain : ∀ y, a ≤ y → y ≤ col.val → y ≠ a → y ≠ col.val →
      columnDifference hX hN G C col y = 0) : IsCut X (a - 1) := by
  let r : ℕ → ℕ := fun i => if i = 0 then 0 else col.val - a
  have r0 : r 0 = 0 := by simp [r]
  have r1 : r 1 = col.val - a := by simp [r]
  have mono : ∀ h, 0 ≤ h → h ≤ 1 → r h ≤ r 1 := by
    intro h _ _
    by_cases h0 : h = 0 <;> simp [r, h0]
  have inj : ∀ h i, 0 ≤ h → h ≤ 1 → 0 ≤ i → i ≤ 1 → r h = r i → h = i := by
    intro h i _ hi _ ii eq
    by_cases h0 : h = 0 <;> by_cases i0 : i = 0 <;>
      simp_all only [r, ite_true, ite_false] <;> omega
  have read (y : ℕ) (hy : y ≤ col.val) :
      columnDifference hX hN G col.val (Fin.last col.val) y = columnDifference hX hN G C col y := by
    rw [columnDifference, columnDifference, ite_eq_left hy,
      ite_eq_left (hy.trans (Nat.lt_succ_iff.1 col.isLt)), Fin.val_last]
  have lead : columnDifference hX hN G col.val (Fin.last col.val) (col.val - r 1) ≠ 0 := by
    rw [r1, Nat.sub_sub_self (by omega : a ≤ col.val), read a (by omega)]
    exact activeA
  have least' : ∀ y < col.val - r 1,
      columnDifference hX hN G col.val (Fin.last col.val) y = 0 := by
    intro y hy
    rw [read y (by rw [r1] at hy; omega)]
    apply least
    rw [r1, Nat.sub_sub_self (by omega : a ≤ col.val)] at hy
    exact hy
  have chain' : ∀ y, col.val - r 1 ≤ y → y ≤ col.val →
      (∀ h, 0 ≤ h → h ≤ 1 → col.val - r h ≠ y) →
      columnDifference hX hN G col.val (Fin.last col.val) y = 0 := by
    intro y low high no
    rw [read y high]
    apply chain y (by rw [r1, Nat.sub_sub_self (by omega : a ≤ col.val)] at low; exact low) high
    · have e := no 1 (by omega) (by omega)
      simpa only [r1, Nat.sub_sub_self (by omega : a ≤ col.val)] using Ne.symm e
    · have e := no 0 (by omega) (by omega)
      simpa only [r0, Nat.sub_zero] using Ne.symm e
  obtain ⟨E, ES, EP⟩ := ending_of_placed_column hX hN headCap initialCap (j := 0) (k := 1) r
    mono inj (by simpa only [r1, Nat.sub_sub_self (by omega : a ≤ col.val)] using room)
    visible lead least' chain'
  have total := initial_window hX initialCap
  have gain := gain_of_column_differences hX hN headCap.pos headCap.before headCap.after
    (hN ▸ headCap.after.1) initialCap (Fin.last col.val) visible
  have one : (window (gapS X 0 col.val ∪ gapS X G col.val) (col.val - r 1) (r 1)).card =
      (window (gapP X 0 col.val ∩ gapP X G col.val) (col.val - r 1) (r 1)).card + 1 := by
    rw [← ES, ← EP]
    exact E.excess
  have mass := (cut_before_top total.2.2 total.1 total.2.1 gain
    (by simpa only [r1, Nat.sub_sub_self (by omega : a ≤ col.val)] using room) one).1
  have mass' : ((gapS X 0 col.val).filter fun x => x.val < a).card =
      ((gapP X 0 col.val).filter fun x => x.val < a).card + 1 := by
    simpa only [r1, Nat.sub_sub_self (by omega : a ≤ col.val)] using mass
  exact cut_of_initial_prefix_mass hX a0 (by omega) (by have := initialCap.1; omega) mass'

/-- Given the real cut after a site, the predecessor is a cut exactly when the
actual X and Y letters at that site balance. -/
theorem predecessor_cut_iff_balanced {s : ℕ} (s0 : 0 < s) (after : IsCut X s) :
    IsCut X (s - 1) ↔ wordX X s = wordY X s := by
  have step := wordHeight_succ (wordX X) (wordY X) (s - 1)
  rw [show s - 1 + 1 = s by omega] at step
  have after' : wordHeight (wordX X) (wordY X) s = 1 := after.2
  rw [after'] at step
  constructor
  · intro before
    have h : wordHeight (wordX X) (wordY X) (s - 1) = 1 := before.2
    rw [h] at step
    omega
  · exact cut_before_balanced_letter s0 after

/-- The exact physical alternative after a genuine base cut. The predecessor is
a cut precisely for a vacancy or a simultaneous balanced pair. -/
theorem predecessor_cut_iff_neutral (hX : IsConnectedSkew X) {s : ℕ} (s0 : 0 < s)
    (after : IsCut X s) :
    IsCut X (s - 1) ↔
      (wordX X s = 0 ∧ wordY X s = 0) ∨ (wordX X s = 1 ∧ wordY X s = 1) := by
  rw [predecessor_cut_iff_balanced s0 after]
  have bits := (closedWord_wordX_wordY hX).binary_le (show s ≤ span X by have := after.1; omega)
  constructor
  · intro eq
    rcases bits.1 with x0 | x1
    · exact Or.inl ⟨x0, eq.symm.trans x0⟩
    · exact Or.inr ⟨x1, eq.symm.trans x1⟩
  · rintro (⟨x, y⟩ | ⟨x, y⟩) <;> rw [x, y]

/-- At a genuine cut, a present Y/input letter is automatically balanced:
an unmatched rise would force the preceding height below one. -/
theorem input_at_cut_is_balanced (hX : IsConnectedSkew X) {s : ℕ} (s0 : 0 < s)
    (after : IsCut X s) (input : s ∈ boundaryY X) : wordX X s = wordY X s := by
  have y : wordY X s = 1 := (mem_filter.1 input).2
  have bits := (closedWord_wordX_wordY hX).binary_le (show s ≤ span X by have := after.1; omega)
  have before := (closedWord_wordX_wordY hX).height_pos (s - 1) (by have := after.1; omega)
  have step := wordHeight_succ (wordX X) (wordY X) (s - 1)
  rw [show s - 1 + 1 = s by omega] at step
  have aft : wordHeight (wordX X) (wordY X) s = 1 := after.2
  rw [aft, y] at step
  rcases bits.1 with x0 | x1
  · rw [x0] at step
    omega
  · rw [x1, y]

/-- A nonzero actual initial-unit coefficient at a real cut produces the
predecessor cut without any separate letter hypothesis. -/
theorem predecessor_cut_of_nonzero_unit (hX : IsConnectedSkew X) {s : ℕ} (s0 : 0 < s)
    (after : IsCut X s) (unit : uA hX s ≠ 0) : IsCut X (s - 1) := by
  have input := (initial_unit_bit_at_cut hX after).2 unit
  exact cut_before_balanced_letter s0 after (input_at_cut_is_balanced hX s0 after input)

/-- One side of the actual shortest singleton: the moving base cut comes from
the measured two-row ending, the reference base cut from its genuine gap.
The predecessor cuts are equivalent to the two physical neutral-letter tests. -/
theorem selected_head_and_reference_singleton_cuts (hX : IsConnectedSkew X) (hN : span X = N)
    {G C a B M : ℕ} (col : Fin (C + 1)) (a0 : 1 < a) (ac : a < col.val)
    (room : col.val - a < a) (B0 : 1 < B)
    (headCap : CutGap X G col.val) (initialCap : IsCut X col.val)
    (visible : ∀ i j : Fin (col.val + 1), i ≤ j → i ≠ 0 → j ≠ Fin.last col.val →
      kernelEntry hX hN (G + i.val) (G + j.val) = kernelEntry hX hN i.val j.val)
    (activeA : columnDifference hX hN G C col a ≠ 0)
    (least : ∀ y < a, columnDifference hX hN G C col y = 0)
    (chain : ∀ y, a ≤ y → y ≤ col.val → y ≠ a → y ≠ col.val →
      columnDifference hX hN G C col y = 0)
    (reference : CutGap X B M) :
    IsCut X (a - 1) ∧ IsCut X (B - 1) ∧
    (IsCut X (a - 2) ↔
      (wordX X (a - 1) = 0 ∧ wordY X (a - 1) = 0) ∨
        (wordX X (a - 1) = 1 ∧ wordY X (a - 1) = 1)) ∧
    (IsCut X (B - 2) ↔
      (wordX X (B - 1) = 0 ∧ wordY X (B - 1) = 0) ∨
        (wordX X (B - 1) = 1 ∧ wordY X (B - 1) = 1)) := by
  have baseA := selected_measured_row_before_cut hX hN col (by omega) ac room
    headCap initialCap visible activeA least chain
  have baseB := reference.before
  refine ⟨baseA, baseB, ?_, ?_⟩
  · simpa only [show a - 1 - 1 = a - 2 by omega] using
      (predecessor_cut_iff_neutral hX (s := a - 1) (by omega) baseA)
  · simpa only [show B - 1 - 1 = B - 2 by omega] using
      (predecessor_cut_iff_neutral hX (s := B - 1) (by omega) baseB)

/-- Physical two-row selected-head data on one actual word. The reference is a
genuine cut gap, not an artificial zero-width singleton. -/
structure SelectedBaseHead (hX : IsConnectedSkew X) (hN : span X = N) (a B : ℕ) : Prop where
  data : ∃ (G C M : ℕ) (col : Fin (C + 1)),
    a < col.val ∧ col.val - a < a ∧
    CutGap X G col.val ∧ IsCut X col.val ∧ CutGap X B M ∧
    (∀ i j : Fin (col.val + 1), i ≤ j → i ≠ 0 → j ≠ Fin.last col.val →
      kernelEntry hX hN (G + i.val) (G + j.val) = kernelEntry hX hN i.val j.val) ∧
    columnDifference hX hN G C col a ≠ 0 ∧
    (∀ y < a, columnDifference hX hN G C col y = 0) ∧
    (∀ y, a ≤ y → y ≤ col.val → y ≠ a → y ≠ col.val →
      columnDifference hX hN G C col y = 0)

/-- Both actual words receive their base cuts from their own measured heads and
reference gaps. Their predecessor cuts remain equivalent to four independent
physical balanced-letter tests. -/
theorem paired_selected_base_cuts {F G : Diagram} (H : Coequal F G N) {a B : ℕ}
    (a0 : 1 < a) (B0 : 1 < B)
    (right : SelectedBaseHead H.right H.span_right a B)
    (left : SelectedBaseHead H.left H.span_left a B) :
    (IsCut G (a - 1) ∧ IsCut G (B - 1)) ∧
    (IsCut F (a - 1) ∧ IsCut F (B - 1)) ∧
    (IsCut G (a - 2) ↔ wordX G (a - 1) = wordY G (a - 1)) ∧
    (IsCut G (B - 2) ↔ wordX G (B - 1) = wordY G (B - 1)) ∧
    (IsCut F (a - 2) ↔ wordX F (a - 1) = wordY F (a - 1)) ∧
    (IsCut F (B - 2) ↔ wordX F (B - 1) = wordY F (B - 1)) := by
  obtain ⟨g, C, M, col, ac, room, head, initial, ref, visible, active, least, chain⟩ := right.data
  obtain ⟨g', C', M', col', ac', room', head', initial', ref', visible', active', least', chain'⟩ := left.data
  have gCut := selected_measured_row_before_cut H.right H.span_right col (by omega) ac room
    head initial visible active least chain
  have fCut := selected_measured_row_before_cut H.left H.span_left col' (by omega) ac' room'
    head' initial' visible' active' least' chain'
  have gRef := ref.before
  have fRef := ref'.before
  refine ⟨⟨gCut, gRef⟩, ⟨fCut, fRef⟩, ?_, ?_, ?_, ?_⟩
  · simpa only [show a - 1 - 1 = a - 2 by omega] using
      (predecessor_cut_iff_balanced (s := a - 1) (by omega) gCut)
  · simpa only [show B - 1 - 1 = B - 2 by omega] using
      (predecessor_cut_iff_balanced (s := B - 1) (by omega) gRef)
  · simpa only [show a - 1 - 1 = a - 2 by omega] using
      (predecessor_cut_iff_balanced (s := a - 1) (by omega) fCut)
  · simpa only [show B - 1 - 1 = B - 2 by omega] using
      (predecessor_cut_iff_balanced (s := B - 1) (by omega) fRef)

/-- On the nonzero-input branch on each heading, the actual selected heads and
reference gaps produce all four singleton cuts and both input-bit matches from
two genuine nonzero-scaled unit readings. -/
theorem paired_selected_nonzero_singletons {F G : Diagram} (H : Coequal F G N) {a B : ℕ}
    (a0 : 1 < a) (B0 : 1 < B)
    (right : SelectedBaseHead H.right H.span_right a B)
    (left : SelectedBaseHead H.left H.span_left a B)
    (κG κF : HField) (κG0 : κG ≠ 0) (κF0 : κF ≠ 0)
    (unitGB : uA H.right (B - 1) ≠ 0) (unitFB : uA H.left (B - 1) ≠ 0)
    (readG : uA H.right (a - 1) = κG * uA H.right (B - 1))
    (readF : uA H.left (a - 1) = κF * uA H.left (B - 1)) :
    (IsCut G (a - 1) ∧ IsCut G (B - 1) ∧ IsCut G (a - 2) ∧ IsCut G (B - 2) ∧
      a - 1 ∈ boundaryY G ∧ B - 1 ∈ boundaryY G ∧
      gapS G (a - 1) 0 = gapS G (B - 1) 0 ∧ gapP G (a - 1) 0 = gapP G (B - 1) 0) ∧
    (IsCut F (a - 1) ∧ IsCut F (B - 1) ∧ IsCut F (a - 2) ∧ IsCut F (B - 2) ∧
      a - 1 ∈ boundaryY F ∧ B - 1 ∈ boundaryY F ∧
      gapS F (a - 1) 0 = gapS F (B - 1) 0 ∧ gapP F (a - 1) 0 = gapP F (B - 1) 0) := by
  have cuts := paired_selected_base_cuts H a0 B0 right left
  have unitGA : uA H.right (a - 1) ≠ 0 := by rw [readG]; exact mul_ne_zero κG0 unitGB
  have unitFA : uA H.left (a - 1) ≠ 0 := by rw [readF]; exact mul_ne_zero κF0 unitFB
  have bitGA := (initial_unit_bit_at_cut H.right cuts.1.1).2 unitGA
  have bitGB := (initial_unit_bit_at_cut H.right cuts.1.2).2 unitGB
  have bitFA := (initial_unit_bit_at_cut H.left cuts.2.1.1).2 unitFA
  have bitFB := (initial_unit_bit_at_cut H.left cuts.2.1.2).2 unitFB
  have balGA := input_at_cut_is_balanced H.right (by omega) cuts.1.1 bitGA
  have balGB := input_at_cut_is_balanced H.right (by omega) cuts.1.2 bitGB
  have balFA := input_at_cut_is_balanced H.left (by omega) cuts.2.1.1 bitFA
  have balFB := input_at_cut_is_balanced H.left (by omega) cuts.2.1.2 bitFB
  have pair := paired_physical_singletons H a0 B0 cuts.1.1 cuts.1.2 cuts.2.1.1 cuts.2.1.2
    balGA balGB balFA balFB κG κF κG0 κF0 readG readF
  exact ⟨⟨cuts.1.1, cuts.1.2, pair.1.1, pair.1.2.1, bitGA, bitGB, pair.1.2.2.2⟩,
    ⟨cuts.2.1.1, cuts.2.1.2, pair.2.1, pair.2.2.1, bitFA, bitFB, pair.2.2.2.2⟩⟩

end SkewExistenceAyb.DescLoad
