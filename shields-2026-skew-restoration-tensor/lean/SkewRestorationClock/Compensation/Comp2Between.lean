/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2Between.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Ribbon.CapTable

/-!
# A balanced head between the two caps is a neutral head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`sec:compensation`, `lem:native-pair`, first sentence): "Consequently the actual spanning support
lies between the two real caps of `K` by the evaluated coframes in both directions.  These caps
differ in exactly the two descending slots.  The weak height balance requires one of the two neutral
choices."

Reading of "between" used by the formalization (the reading of `Cell.FirstHeadBetween`: the
inclusion of `lem:include` at the initial window and the terminal inclusion).  For lists `(R, C)`
of rows and columns, `X` lies between the initial cap `I` and the terminal cap `T`
(`BetweenCaps`) when `I.rows ⊆ X.rows ⊆ T.rows` and `T.cols ⊆ X.cols ⊆ I.cols`.  The caps are the
lists `slotHead cs s t R C 0 1` (initial) and `slotHead cs s t R C 1 0` (terminal) of
`eq:cap-table` with the column `0` and the row `w` restored, which absorbs the exceptions of the
head inclusions (column `0` of the initial inclusion, row `w` of the terminal one).  The neutral
lists are not contained in the initial cap as sets (HH: `I = (R - s, C)`, `Z_1 = (R, C)`): the
sandwich is inclusion of rows from the initial cap up to the terminal cap and of columns from the
terminal cap up to the initial cap.  This reading contains both neutral heads (`neutral_between`)
and, with equal numbers of rows and columns (the balance of a weak square), nothing else
(`between_balanced_neutral`).

`SpanningSupportBetween` is the board-level input: the lists of an actual spanning head lie between
the caps.  It is not derived here.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Ribbon

/-- `X` lies between the initial cap `I` and the terminal cap `T`: rows from `I` up to `T`,
columns from `T` up to `I`. -/
def BetweenCaps (I T X : Finset ℕ × Finset ℕ) : Prop :=
  I.1 ⊆ X.1 ∧ X.1 ⊆ T.1 ∧ T.2 ⊆ X.2 ∧ X.2 ⊆ I.2

/-- **The board-level input** of `lem:native-pair`, first sentence: the lists of the actual
spanning member of a doubly free pair lie between the two real caps (by the evaluated coframes in
both directions). -/
def SpanningSupportBetween (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ)
    (X : Finset ℕ × Finset ℕ) : Prop :=
  BetweenCaps (slotHead cs s t R C 0 1) (slotHead cs s t R C 1 0) X

/-- Two elements between `B.erase x` and `B`: one of the two. -/
theorem between_one {A B X : Finset ℕ} {x : ℕ} (hx : x ∈ B) (hA : A = B.erase x) (h1 : A ⊆ X)
    (h2 : X ⊆ B) : X = A ∨ X = B := by
  subst hA
  by_cases hxX : x ∈ X
  · right
    exact Finset.Subset.antisymm h2 (fun y hy => by
      by_cases hyx : y = x
      · rw [hyx]; exact hxX
      · exact h1 (Finset.mem_erase.mpr ⟨hyx, hy⟩))
  · left
    exact Finset.Subset.antisymm (fun y hy => Finset.mem_erase.mpr
      ⟨fun h => hxX (h ▸ hy), h2 hy⟩) h1

/-- **Both neutral heads lie between the caps.** -/
theorem neutral_between {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ}
    (hbase : IsBase cs s t R C) :
    SpanningSupportBetween cs s t R C (slotHead cs s t R C 0 0) ∧
      SpanningSupportBetween cs s t R C (slotHead cs s t R C 1 1) := by
  unfold SpanningSupportBetween BetweenCaps
  cases cs with
  | a =>
    obtain ⟨hs, ht⟩ := hbase
    obtain ⟨h01, h00, h11, h10⟩ := capTable_HH (s := s) (t := t) hs ht
    rw [h01, h00, h11, h10]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
      simp only [Finset.subset_iff, Finset.mem_erase, Finset.mem_insert] <;> grind
  | b =>
    obtain ⟨ht, hs⟩ := hbase
    obtain ⟨h01, h00, h11, h10⟩ := capTable_VV (s := s) (t := t) ht hs
    rw [h01, h00, h11, h10]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
      simp only [Finset.subset_iff, Finset.mem_erase, Finset.mem_insert] <;> grind
  | c =>
    obtain ⟨hs, ht⟩ := hbase
    obtain ⟨h01, h00, h11, h10⟩ := capTable_HV (s := s) (t := t) (C := C) hs ht
    rw [h01, h00, h11, h10]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
      simp only [Finset.subset_iff, Finset.mem_erase, Finset.mem_insert] <;> grind
  | d =>
    obtain ⟨ht, hs⟩ := hbase
    obtain ⟨h01, h00, h11, h10⟩ := capTable_VH (s := s) (t := t) (R := R) ht hs
    rw [h01, h00, h11, h10]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
      simp only [Finset.subset_iff, Finset.mem_erase, Finset.mem_insert] <;> grind

/-- Four candidates between `A` and `A ∪ {x, y}`. -/
theorem between_two {A X : Finset ℕ} {x y : ℕ} (h1 : A ⊆ X) (h2 : X ⊆ insert y (insert x A)) :
    X = A ∨ X = insert x A ∨ X = insert y A ∨ X = insert y (insert x A) := by
  by_cases hx : x ∈ X <;> by_cases hy : y ∈ X
  · right; right; right
    refine Finset.Subset.antisymm h2 ?_
    intro z hz
    simp only [Finset.mem_insert] at hz
    rcases hz with rfl | rfl | hz
    exacts [hy, hx, h1 hz]
  · right; left
    refine Finset.Subset.antisymm ?_ ?_
    · intro z hz
      have := h2 hz
      simp only [Finset.mem_insert] at this ⊢
      rcases this with rfl | rfl | h
      · exact absurd hz hy
      · exact Or.inl rfl
      · exact Or.inr h
    · intro z hz
      simp only [Finset.mem_insert] at hz
      rcases hz with rfl | hz
      exacts [hx, h1 hz]
  · right; right; left
    refine Finset.Subset.antisymm ?_ ?_
    · intro z hz
      have := h2 hz
      simp only [Finset.mem_insert] at this ⊢
      rcases this with rfl | rfl | h
      · exact Or.inl rfl
      · exact absurd hz hx
      · exact Or.inr h
    · intro z hz
      simp only [Finset.mem_insert] at hz
      rcases hz with rfl | hz
      exacts [hy, h1 hz]
  · left
    refine Finset.Subset.antisymm ?_ h1
    intro z hz
    have := h2 hz
    simp only [Finset.mem_insert] at this
    rcases this with rfl | rfl | h
    · exact absurd hz hy
    · exact absurd hz hx
    · exact h

/-- **A balanced head between the caps is a neutral head.**  If `X` lies between the caps of a
base `(R, C)` with equal numbers of rows and columns (`|R| = |C|`) and has equal numbers of rows and
columns, then `X` is one of the two neutral heads `Z_0`, `Z_1` of `eq:cap-table`. -/
theorem between_balanced_neutral {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ}
    (hbase : IsBase cs s t R C) (hbal : R.card = C.card) {X : Finset ℕ × Finset ℕ}
    (hX : SpanningSupportBetween cs s t R C X) (hXb : X.1.card = X.2.card) :
    X = slotHead cs s t R C 0 0 ∨ X = slotHead cs s t R C 1 1 := by
  unfold SpanningSupportBetween BetweenCaps at hX
  obtain ⟨hI1, hT1, hT2, hI2⟩ := hX
  obtain ⟨X1, X2⟩ := X
  simp only at hXb hI1 hT1 hT2 hI2
  cases cs with
  | a =>
    obtain ⟨hs, ht⟩ := hbase
    obtain ⟨h01, h00, h11, h10⟩ := capTable_HH (s := s) (t := t) hs ht
    rw [h01] at hI1 hI2
    rw [h10] at hT1 hT2
    rw [h00, h11]
    simp only at hI1 hI2 hT1 hT2
    have r1 := Finset.card_erase_add_one hs
    have c1 := Finset.card_erase_add_one ht
    rcases between_one hs rfl hI1 hT1 with e1 | e1 <;>
      rcases between_one ht rfl hT2 hI2 with e2 | e2 <;>
      first | (exfalso; rw [e1, e2] at hXb; omega) | simp [e1, e2]
  | b =>
    obtain ⟨ht, hs⟩ := hbase
    obtain ⟨h01, h00, h11, h10⟩ := capTable_VV (s := s) (t := t) ht hs
    rw [h01] at hI1 hI2
    rw [h10] at hT1 hT2
    rw [h00, h11]
    simp only at hI1 hI2 hT1 hT2
    have r1 := Finset.card_insert_of_notMem ht
    have c1 := Finset.card_insert_of_notMem hs
    rcases between_one (Finset.mem_insert_self t R) (Finset.erase_insert ht).symm hI1 hT1 with e1 | e1 <;>
      rcases between_one (Finset.mem_insert_self s C) (Finset.erase_insert hs).symm hT2 hI2 with e2 | e2 <;>
      first | (exfalso; rw [e1, e2] at hXb; omega) | simp [e1, e2]
  | c =>
    obtain ⟨hs, ht⟩ := hbase
    obtain ⟨h01, h00, h11, h10⟩ := capTable_HV (s := s) (t := t) (C := C) hs ht
    rw [h01] at hI1 hI2
    rw [h10] at hT1 hT2
    rw [h00, h11]
    simp only at hI1 hI2 hT1 hT2
    have hX2 : X2 = C := Finset.Subset.antisymm hI2 hT2
    have hts : t ∉ R.erase s := fun h => ht (Finset.mem_of_mem_erase h)
    have hss : s ∉ R.erase s := Finset.notMem_erase s R
    have hB : insert t R = insert t (insert s (R.erase s)) := by rw [Finset.insert_erase hs]
    rw [hB] at hT1
    have c1 := Finset.card_erase_add_one hs
    have c2 := Finset.card_insert_of_notMem hts
    have c3 := Finset.card_insert_of_notMem hss
    have c4 : (insert t (insert s (R.erase s))).card = (insert s (R.erase s)).card + 1 :=
      Finset.card_insert_of_notMem (by rw [Finset.insert_erase hs]; exact ht)
    rw [hX2] at hXb ⊢
    rcases between_two hI1 hT1 with e | e | e | e <;>
      first | (exfalso; rw [e] at hXb; omega) | simp [e, Finset.insert_erase hs]
  | d =>
    obtain ⟨ht, hs⟩ := hbase
    obtain ⟨h01, h00, h11, h10⟩ := capTable_VH (s := s) (t := t) (R := R) ht hs
    rw [h01] at hI1 hI2
    rw [h10] at hT1 hT2
    rw [h00, h11]
    simp only at hI1 hI2 hT1 hT2
    have hX1 : X1 = R := Finset.Subset.antisymm hT1 hI1
    have hts : s ∉ C.erase t := fun h => hs (Finset.mem_of_mem_erase h)
    have hss : t ∉ C.erase t := Finset.notMem_erase t C
    have hB : insert s C = insert s (insert t (C.erase t)) := by rw [Finset.insert_erase ht]
    rw [hB] at hI2
    have c1 := Finset.card_erase_add_one ht
    have c2 := Finset.card_insert_of_notMem hts
    have c3 := Finset.card_insert_of_notMem hss
    have c4 : (insert s (insert t (C.erase t))).card = (insert t (C.erase t)).card + 1 :=
      Finset.card_insert_of_notMem (by rw [Finset.insert_erase ht]; exact hs)
    rw [hX1] at hXb ⊢
    rcases between_two hT2 hI2 with e | e | e | e <;>
      first | (exfalso; rw [e] at hXb; omega) | simp [e, Finset.insert_erase ht]

end SkewRestorationClock.Compensation
