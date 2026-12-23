-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Clock/SpliceBoard.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Clock/SpliceBoard.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Clock/SpliceBoard.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Clock.SpliceCramer
import SkewRibbonPeriod.Coincident.Clock.Spec

/-!
# Nonzero coframe entries from a nonzero exchanged board

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "The possible common cap-normalization factor is
nonzero and identical on both cofaces."

For the label sets `rowsH`, `colsH` of a parent, the left coframe at a row `ρ ≠ N` of `rowsH` is
nonzero as soon as the sorted board of `rowsH` with `ρ` removed and `colsH` with `0` removed is
nonzero, and the right coframe at a column `t ≠ 0` of `colsH` is nonzero as soon as the sorted
board of `rowsH` with `N` removed and `colsH` with `t` removed is nonzero.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset Contacts Response HahnSeries Matrix

theorem image_update_exch {n : ℕ} (f : Fin n → ℤ) (hf : Function.Injective f) (k : Fin n) (N : ℤ)
    (hN : N ∉ univ.image f) :
    univ.image (Function.update f k N) = insert N ((univ.image f).erase (f k)) := by
  ext x
  simp only [mem_image, mem_univ, true_and, mem_insert, mem_erase, Function.update_apply]
  constructor
  · rintro ⟨a, ha⟩
    by_cases hak : a = k
    · subst hak; simp at ha; exact Or.inl ha.symm
    · rw [if_neg hak] at ha
      refine Or.inr ⟨?_, a, ha⟩
      rw [← ha]; exact fun h => hak (hf h)
  · rintro (rfl | ⟨hne, a, rfl⟩)
    · exact ⟨k, by simp⟩
    · have : a ≠ k := fun h => hne (by rw [h])
      exact ⟨a, by rw [if_neg this]⟩

theorem image_update_exch_col {n : ℕ} (f : Fin n → ℤ) (hf : Function.Injective f) (k : Fin n)
    (z : ℤ) (hz : z ∉ univ.image f) :
    univ.image (Function.update f k z) = insert z ((univ.image f).erase (f k)) :=
  image_update_exch f hf k z hz

variable {rowsH colsH : Finset ℤ} {N : ℤ} (hr : ℤ → ℝ)
  (hc : (colsH.erase 0).card = (rowsH.erase N).card)

include hc in
/-- The left coframe of the parent is nonzero at a row whose exchanged board is nonzero. -/
theorem Lh_ne_zero (hN : N ∈ rowsH) (hdet : (lMat (desc (rowsH.erase N) rfl)
      (desc (colsH.erase 0) hc) (hSeries hr)).det ≠ 0) {ρ : ℤ} (hρ : ρ ∈ rowsH) (hρN : ρ ≠ N)
    (hs : sdet hr (rowsH.erase ρ) (colsH.erase 0) ≠ 0) : Lh hr hc ρ ≠ 0 := by
  classical
  have hρe : ρ ∈ rowsH.erase N := mem_erase.mpr ⟨hρN, hρ⟩
  obtain ⟨k, rfl⟩ := exists_desc_eq (rfl : (rowsH.erase N).card = _) hρe
  have hIf := I_facts (rowsH := rowsH) (N := N)
  have hCf := C_facts hc
  unfold Lh
  rw [coframeL_I _ hIf.1 hIf.2, neg_ne_zero]
  intro h0
  have hm := lV_mul_det (I := desc (rowsH.erase N) rfl) (C := desc (colsH.erase 0) hc) (N := N)
    (hSeries hr) hdet k
  rw [h0, zero_mul] at hm
  have hnot : N ∉ univ.image (desc (rowsH.erase N) rfl) := by
    rw [image_desc]; simp
  refine det_ne_zero_of_sdet hr (R := Function.update (desc (rowsH.erase N) rfl) k N)
    (C := desc (colsH.erase 0) hc) ?_ hCf.1 (c := 1) one_ne_zero
    ((lMat (desc (rowsH.erase N) rfl) (desc (colsH.erase 0) hc) (hSeries hr)).updateRow k
      (fun j => hSeries hr (N - desc (colsH.erase 0) hc j))) ?_ ?_ hm.symm
  · intro a b hab
    by_cases ha : a = k <;> by_cases hb : b = k
    · rw [ha, hb]
    · subst ha
      simp only [Function.update_self, Function.update_of_ne hb] at hab
      exact absurd hab.symm (by
        have := hIf.2 b; exact this)
    · subst hb
      simp only [Function.update_self, Function.update_of_ne ha] at hab
      exact absurd hab (hIf.2 a)
    · simp only [Function.update_of_ne ha, Function.update_of_ne hb] at hab
      exact hIf.1 hab
  · intro a b
    by_cases ha : a = k
    · subst ha; simp [Matrix.updateRow_self]
    · simp [Matrix.updateRow_ne ha, lMat, Function.update_of_ne ha]
  · rw [image_update_exch _ hIf.1 k N hnot, image_desc, image_desc]
    convert hs using 2
    ext x
    simp only [mem_insert, mem_erase]
    constructor
    · rintro (rfl | ⟨h1, h2, h3⟩)
      · exact ⟨hρN.symm, hN⟩
      · exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩
      by_cases hxN : x = N
      · exact Or.inl hxN
      · exact Or.inr ⟨h1, hxN, h2⟩

include hc in
/-- The right coframe of the parent is nonzero at a column whose exchanged board is nonzero. -/
theorem Rh_ne_zero (h0 : 0 ∈ colsH) (hdet : (lMat (desc (rowsH.erase N) rfl)
      (desc (colsH.erase 0) hc) (hSeries hr)).det ≠ 0) {t : ℤ} (ht : t ∈ colsH) (ht0 : t ≠ 0)
    (hs : sdet hr (rowsH.erase N) (colsH.erase t) ≠ 0) : Rh hr hc t ≠ 0 := by
  classical
  have hte : t ∈ colsH.erase 0 := mem_erase.mpr ⟨ht0, ht⟩
  obtain ⟨k, rfl⟩ := exists_desc_eq hc hte
  have hIf := I_facts (rowsH := rowsH) (N := N)
  have hCf := C_facts hc
  unfold Rh
  rw [coframeR_C _ hCf.1 hCf.2, neg_ne_zero]
  intro h0'
  have hm := lU_mul_det (I := desc (rowsH.erase N) rfl) (C := desc (colsH.erase 0) hc)
    (hSeries hr) hdet k
  rw [h0', zero_mul] at hm
  have hnot : (0 : ℤ) ∉ univ.image (desc (colsH.erase 0) hc) := by
    rw [image_desc]; simp
  refine det_ne_zero_of_sdet hr (R := desc (rowsH.erase N) rfl)
    (C := Function.update (desc (colsH.erase 0) hc) k 0) hIf.1 ?_ (c := 1) one_ne_zero
    ((lMat (desc (rowsH.erase N) rfl) (desc (colsH.erase 0) hc) (hSeries hr)).updateCol k
      (fun i => hSeries hr (desc (rowsH.erase N) rfl i))) ?_ ?_ hm.symm
  · intro a b hab
    by_cases ha : a = k <;> by_cases hb : b = k
    · rw [ha, hb]
    · subst ha
      simp only [Function.update_self, Function.update_of_ne hb] at hab
      exact absurd hab.symm (hCf.2 b)
    · subst hb
      simp only [Function.update_self, Function.update_of_ne ha] at hab
      exact absurd hab (hCf.2 a)
    · simp only [Function.update_of_ne ha, Function.update_of_ne hb] at hab
      exact hCf.1 hab
  · intro a b
    by_cases hb : b = k
    · subst hb; simp [Matrix.updateCol_self]
    · simp [Matrix.updateCol_ne hb, lMat, Function.update_of_ne hb]
  · rw [image_update_exch _ hCf.1 k 0 hnot, image_desc, image_desc]
    convert hs using 2
    ext x
    simp only [mem_insert, mem_erase]
    constructor
    · rintro (rfl | ⟨h1, h2, h3⟩)
      · exact ⟨ht0.symm, h0⟩
      · exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · exact Or.inr ⟨h1, hx0, h2⟩

end SkewRibbonPeriod
