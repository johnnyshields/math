/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.Gap
import SkewExistenceAyb.Boundary.Words

/-!
# The width statement of the gaps as a statement about items

A cut of the gap word in `[s + w, s + b)` exists exactly when no positive item opening in
`[s, s + w]` reaches `s + b`.  The bound on those openings (`eq:negative-start-width` with
leading alignment) is a property of the comparison and is not proved here.

* `cut_of_item_widths`, `item_width_of_cut`: the two directions.
* `gapMask_stopFrom_lt_of_widths`: the touched whole of the gap mask ends before `b`.
-/

namespace SkewExistenceAyb.Forces

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.LastColumn
  SkewExistenceAyb.LastColumn.WeakMask

variable {A : Diagram} {s w b n : ℕ}

/-- **A cut from the widths of the openings.**  If every positive item opening in `[s, s + w]`
closes before `s + b`, there is a cut in `[s + w, s + b)`. -/
theorem cut_of_item_widths (hA : IsConnectedSkew A) (s0 : 0 < s) (cut₀ : IsCut A (s - 1))
    (wb : w < b) (bN : s + b ≤ span A)
    (widths : ∀ a c, s ≤ a → a ≤ s + w → IsPositiveItem (wordX A) (wordY A) a c → c < s + b) :
    ∃ k, w ≤ k ∧ k < b ∧ IsCut A (s + k) := by
  have hcw := closedWord_wordX_wordY hA
  set H := (Finset.Icc (s - 1) (s + w)).filter
    (fun p => wordHeight (wordX A) (wordY A) p = 1) with hH
  have ne : H.Nonempty :=
    ⟨s - 1, mem_filter.2 ⟨mem_Icc.2 ⟨le_rfl, by omega⟩, cut₀.2⟩⟩
  obtain ⟨c, hc, top⟩ := H.exists_max_image id ne
  obtain ⟨hcI, hc1⟩ := mem_filter.1 hc
  rw [mem_Icc] at hcI
  have later : ∀ p, c < p → p ≤ s + w → wordHeight (wordX A) (wordY A) p ≠ 1 := by
    intro p cp pw h
    have : p ≤ c := top p (mem_filter.2 ⟨mem_Icc.2 ⟨by omega, pw⟩, h⟩)
    omega
  rcases eq_or_lt_of_le hcI.2 with e | e
  · refine ⟨w, le_rfl, wb, by omega, ?_⟩
    rw [← e]
    exact hc1
  have item := exists_item_of_cut hcw (a := c + 1) (by omega) (by omega)
    (by rwa [Nat.add_sub_cancel])
  rcases item with neutral | ⟨d, dN, hd⟩
  · exact absurd neutral.2.2 (later (c + 1) (by omega) (by omega))
  have dw : s + w < d := by
    by_contra h
    have := hd.lt
    exact later d (by omega) (by omega) hd.ret
  have db := widths (c + 1) d (by omega) (by omega) hd
  have e' : s + (d - s) = d := by omega
  refine ⟨d - s, by omega, by omega, by omega, ?_⟩
  rw [e']
  exact hd.ret

/-- A cut in `[s + w, s + b)` bounds every positive item opening in `[s, s + w]`. -/
theorem item_width_of_cut {k a c : ℕ} (wk : w ≤ k) (kb : k < b) (cut : IsCut A (s + k))
    (aw : a ≤ s + w) (item : IsPositiveItem (wordX A) (wordY A) a c) : c < s + b := by
  by_contra h
  have h1 : 1 < wordHeight (wordX A) (wordY A) (s + k) :=
    item.above (s + k) (by omega) (by omega)
  have h2 : wordHeight (wordX A) (wordY A) (s + k) = 1 := cut.2
  omega

/-- **The touched whole of a gap ends before `b`** when the openings through `w` are short. -/
theorem gapMask_stopFrom_lt_of_widths (hA : IsConnectedSkew A) (s0 : 0 < s)
    (cut₀ : IsCut A (s - 1)) (cut₁ : IsCut A (s + n)) (w : Fin (n + 1)) (wb : w.val < b)
    (bN : s + b ≤ span A)
    (widths : ∀ a c, s ≤ a → a ≤ s + w.val → IsPositiveItem (wordX A) (wordY A) a c →
      c < s + b) : ((gapMask hA s0 cut₀ cut₁).stopFrom w).val < b := by
  obtain ⟨k, wk, kb, cut⟩ := cut_of_item_widths hA s0 cut₀ wb bN widths
  have N := cut₁.1
  by_cases kn : k ≤ n
  · exact gapMask_stopFrom_lt hA s0 cut₀ cut₁ w ⟨k, by omega⟩ wk (b := b) kb cut
  · exact lt_of_le_of_lt (Nat.le_of_lt_succ ((gapMask hA s0 cut₀ cut₁).stopFrom w).isLt)
      (by omega)

end SkewExistenceAyb.Forces
