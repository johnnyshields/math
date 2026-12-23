/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/NativeBoards.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionPieces
import SkewRestorationClock.Compensation.Comp2Between

/-!
# The two neutral boards of a cap table

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers» (`eq:cap-table`) and
«The nonspanning reference on a free pair» (`lem:native-pair`): the two neutral choices are padded inverses of the
same matrix.

`slotHead_feasible`: let `(R, C)` be a base `IsBase cs s t R C` whose initial cap `I = slotHead cs s t R C 0 1`
(the head of the initial window, with the column `0` restored) has one more column than rows and
`#(rows ∩ [0, x]) + 1 ≤ #(cols ∩ [0, x])` at every `x` (the padded inverse of the initial window: its columns
are the proper columns together with `0`).  Then each of the two neutral lists `slotHead cs s t R C 0 0`,
`slotHead cs s t R C 1 1` has equal numbers of rows and columns and `#(rows ∩ [0, x]) ≤ #(cols ∩ [0, x])` at
every `x`.  `exists_native_padded`: padded inverses `L₀`, `L₁` of `mulMat w jtSeries` with the flags of the two
neutral lists exist.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Compensation PowerSeries

/-- The prefix count of a list. -/
def prefixCount (S : Finset ℕ) (x : ℕ) : ℕ := (S.filter fun r => r ≤ x).card

theorem prefixCount_erase_le (S : Finset ℕ) (a x : ℕ) : prefixCount (S.erase a) x ≤ prefixCount S x :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))

theorem prefixCount_le_erase (S : Finset ℕ) (a x : ℕ) : prefixCount S x ≤ prefixCount (S.erase a) x + 1 := by
  unfold prefixCount
  have : S.filter (fun r => r ≤ x) ⊆ insert a ((S.erase a).filter fun r => r ≤ x) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase] at hy ⊢
    by_cases h : y = a
    · exact Or.inl h
    · exact Or.inr ⟨⟨h, hy.1⟩, hy.2⟩
  exact (Finset.card_le_card this).trans (Finset.card_insert_le _ _)

theorem prefixCount_insert_le (S : Finset ℕ) (a x : ℕ) : prefixCount (insert a S) x ≤ prefixCount S x + 1 := by
  unfold prefixCount
  have : (insert a S).filter (fun r => r ≤ x) ⊆ insert a (S.filter fun r => r ≤ x) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_insert] at hy ⊢
    rcases hy.1 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hy.2⟩
  exact (Finset.card_le_card this).trans (Finset.card_insert_le _ _)

theorem prefixCount_le_insert (S : Finset ℕ) (a x : ℕ) : prefixCount S x ≤ prefixCount (insert a S) x :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))

theorem slotHead_feasible {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ} (hb : IsBase cs s t R C)
    (hcI : (slotHead cs s t R C 0 1).2.card = (slotHead cs s t R C 0 1).1.card + 1)
    (hfI : ∀ x, prefixCount (slotHead cs s t R C 0 1).1 x + 1 ≤ prefixCount (slotHead cs s t R C 0 1).2 x) :
    ((slotHead cs s t R C 0 0).2.card = (slotHead cs s t R C 0 0).1.card ∧
      ∀ x, prefixCount (slotHead cs s t R C 0 0).1 x ≤ prefixCount (slotHead cs s t R C 0 0).2 x) ∧
    ((slotHead cs s t R C 1 1).2.card = (slotHead cs s t R C 1 1).1.card ∧
      ∀ x, prefixCount (slotHead cs s t R C 1 1).1 x ≤ prefixCount (slotHead cs s t R C 1 1).2 x) := by
  cases cs with
  | a =>
    obtain ⟨hs, ht⟩ := hb
    obtain ⟨h01, h00, h11, -⟩ := capTable_HH (s := s) (t := t) hs ht
    rw [h01] at hcI hfI
    rw [h00, h11]
    simp only at hcI hfI ⊢
    have c1 := Finset.card_erase_of_mem hs
    have c2 := Finset.card_erase_of_mem ht
    have c3 := Finset.card_pos.2 ⟨s, hs⟩
    refine ⟨⟨by omega, fun x => ?_⟩, ⟨by omega, fun x => ?_⟩⟩
    · have := prefixCount_le_erase C t x; have := hfI x; omega
    · have := prefixCount_le_erase R s x; have := hfI x; omega
  | b =>
    obtain ⟨ht, hs⟩ := hb
    obtain ⟨h01, h00, h11, -⟩ := capTable_VV (s := s) (t := t) ht hs
    rw [h01] at hcI hfI
    rw [h00, h11]
    simp only at hcI hfI ⊢
    have c1 := Finset.card_insert_of_notMem ht
    have c2 := Finset.card_insert_of_notMem hs
    refine ⟨⟨by omega, fun x => ?_⟩, ⟨by omega, fun x => ?_⟩⟩
    · have := prefixCount_insert_le R t x; have := hfI x; omega
    · have := prefixCount_insert_le C s x; have := prefixCount_le_insert C s x; have := hfI x; omega
  | c =>
    obtain ⟨hs, ht⟩ := hb
    obtain ⟨h01, h00, h11, -⟩ := capTable_HV (s := s) (t := t) (C := C) hs ht
    rw [h01] at hcI hfI
    rw [h00, h11]
    simp only at hcI hfI ⊢
    have c1 := Finset.card_erase_of_mem hs
    have hts : t ∉ R.erase s := fun h => ht (Finset.mem_of_mem_erase h)
    have c2 := Finset.card_insert_of_notMem hts
    have c3 := Finset.card_pos.2 ⟨s, hs⟩
    refine ⟨⟨by omega, fun x => ?_⟩, ⟨by omega, fun x => ?_⟩⟩
    · have := prefixCount_insert_le (R.erase s) t x; have := hfI x; omega
    · have := prefixCount_le_erase R s x; have := hfI x; omega
  | d =>
    obtain ⟨ht, hs⟩ := hb
    obtain ⟨h01, h00, h11, -⟩ := capTable_VH (s := s) (t := t) (R := R) ht hs
    rw [h01] at hcI hfI
    rw [h00, h11]
    simp only at hcI hfI ⊢
    have c1 := Finset.card_insert_of_notMem hs
    have hst : s ∉ C.erase t := fun h => hs (Finset.mem_of_mem_erase h)
    have c2 := Finset.card_insert_of_notMem hst
    have c3 := Finset.card_erase_of_mem ht
    have c4 := Finset.card_pos.2 ⟨t, ht⟩
    refine ⟨⟨by omega, fun x => ?_⟩, ⟨by omega, fun x => ?_⟩⟩
    · have := prefixCount_le_erase (insert s C) t x
      have := fun a : ℕ => prefixCount_le_insert (C.erase t) s a
      have h3 := prefixCount_insert_le (C.erase t) s x
      have h4 : prefixCount (insert s C) x ≤ prefixCount (insert s (C.erase t)) x + 1 := by
        have : insert s (C.erase t) = (insert s C).erase t := by
          ext y; simp only [Finset.mem_insert, Finset.mem_erase]
          have : t ≠ s := fun h => hs (h ▸ ht)
          constructor
          · rintro (h | ⟨h1, h2⟩)
            · exact ⟨by omega, Or.inl h⟩
            · exact ⟨h1, Or.inr h2⟩
          · rintro ⟨h1, h2 | h2⟩
            · exact Or.inl h2
            · exact Or.inr ⟨h1, h2⟩
        rw [this]; exact prefixCount_le_erase _ t x
      have := hfI x; omega
    · have := prefixCount_insert_le C s x; have := hfI x; omega

theorem slotHead_lt {cs : AttachCase} {s t w : ℕ} {R C : Finset ℕ} (hR : ∀ r ∈ R, r < w + 1)
    (hC : ∀ c ∈ C, c < w + 1) (hs : s < w + 1) (ht : t < w + 1) (x y : ℤ) :
    (∀ r ∈ (slotHead cs s t R C x y).1, r < w + 1) ∧ (∀ c ∈ (slotHead cs s t R C x y).2, c < w + 1) := by
  unfold slotHead
  constructor
  · intro r hr
    simp only [Finset.mem_union, Finset.mem_filter] at hr
    rcases hr with ⟨h, -⟩ | ⟨h, -⟩
    · exact hR r h
    · cases cs <;> simp [rowSlots] at h <;> omega
  · intro r hr
    simp only [Finset.mem_union, Finset.mem_filter] at hr
    rcases hr with ⟨h, -⟩ | ⟨h, -⟩
    · exact hC r h
    · cases cs <;> simp [colSlots] at h <;> omega

/-- **The two neutral boards exist** (item (i) of the nativeness of a free head): padded inverses of
`mulMat w jtSeries` with the flags of `slotHead … 0 0` and of `slotHead … 1 1`. -/
theorem exists_native_padded {w : ℕ} {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ}
    (hb : IsBase cs s t R C) (hR : ∀ r ∈ R, r < w + 1) (hC : ∀ c ∈ C, c < w + 1) (hs : s < w + 1)
    (ht : t < w + 1)
    (hcI : (slotHead cs s t R C 0 1).2.card = (slotHead cs s t R C 0 1).1.card + 1)
    (hfI : ∀ x, prefixCount (slotHead cs s t R C 0 1).1 x + 1 ≤ prefixCount (slotHead cs s t R C 0 1).2 x) :
    (∃ L₀ : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField,
      IsPaddedInverse (mulMat w jtSeries) L₀
        (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s t R C 0 0).2)
        (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s t R C 0 0).1)) ∧
    (∃ L₁ : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField,
      IsPaddedInverse (mulMat w jtSeries) L₁
        (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s t R C 1 1).2)
        (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s t R C 1 1).1)) := by
  obtain ⟨⟨c0, f0⟩, ⟨c1, f1⟩⟩ := slotHead_feasible hb hcI hfI
  obtain ⟨b0r, b0c⟩ := slotHead_lt (cs := cs) (x := 0) (y := 0) hR hC hs ht
  obtain ⟨b1r, b1c⟩ := slotHead_lt (cs := cs) (x := 1) (y := 1) hR hC hs ht
  exact ⟨exists_padded_of_lists b0r b0c c0 f0, exists_padded_of_lists b1r b1c c1 f1⟩

end SkewRestorationClock.Grid
