/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionNestWords.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionCellRegular
import SkewRestorationClock.Strip.WordsGrid

/-!
# The selections of a board are read off its words

Formalizes `shields-2026-skew-restoration-clock.tex`, «Composition from the closed boundary words»
(`sec:words`): the proper rows and columns of the board of a connected diagram `B` are the positions
where the words are `1`.

`mem_image_properCol_word`, `mem_image_properRow_word`: for `k` in the board of `B`,
`k` is a selected column iff `1 ≤ k` and `wordY B k = 1`; a selected row iff `1 ≤ k < span B` and
`wordX B k = 1`.  `nesting_of_words`: if the words of `ω ∘ R` agree with those of `ω ∘ A` on `[1, S]`
except that the strip has the column `cs` (`wordY`) and the row `S`, the selections have the nesting
of `cellChild`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Strip SkewRestorationClock.Domino PowerSeries

theorem mem_image_properCol_word {B : Diagram} (hB : IsConnectedSkew B)
    (k : Fin (Prof.span (cellProfile B).2 + 1)) :
    k ∈ Finset.univ.image (Prof.properCol (cellProfile B).2) ↔
      1 ≤ k.val ∧ wordY B k.val = 1 := by
  rw [mem_image_col]
  have hmem : ColAt (cellProfile B).2 k.val ↔ k.val ∈ profCols (cellProfile B).2 :=
    (Windows.mem_profCols_iff _ _).symm
  rw [hmem]
  constructor
  · intro h
    have hp := cols_pos _ h
    exact ⟨hp, by rw [wordY_cellProfile hB, ← mem_profCols_iff_word _ hp]; exact h⟩
  · rintro ⟨hp, hw⟩
    exact (mem_profCols_iff_word _ hp).2 (by rw [← wordY_cellProfile hB]; exact hw)

theorem mem_image_properRow_word {B : Diagram} (hB : IsConnectedSkew B)
    (k : Fin (Prof.span (cellProfile B).2 + 1)) :
    k ∈ Finset.univ.image (Prof.properRow (cellProfile B).2) ↔
      1 ≤ k.val ∧ k.val < Prof.span (cellProfile B).2 ∧ wordX B k.val = 1 := by
  rw [mem_image_row]
  have hmem : RowAt (cellProfile B).2 k.val ↔ k.val ∈ profRows (cellProfile B).2 :=
    (Windows.mem_profRows_iff _ _).symm
  rw [hmem]
  constructor
  · intro h
    have hlt := rows_lt_span _ h
    have hp : 1 ≤ k.val := by
      obtain ⟨j, hj⟩ := (Windows.mem_profRows_iff _ _).1 h
      have := (cellProfile B).2.xi_pos j.succ
      have h2 : ((Prof.properRow (cellProfile B).2 j : Fin _) : ℕ) =
          (((cellProfile B).2.xi j.succ).toNat) := rfl
      omega
    exact ⟨hp, hlt, by rw [wordX_cellProfile hB, ← mem_profRows_iff_word _ hp hlt]; exact h⟩
  · rintro ⟨hp, hlt, hw⟩
    exact (mem_profRows_iff_word _ hp hlt).2 (by rw [← wordX_cellProfile hB]; exact hw)

set_option maxHeartbeats 1000000 in
/-- **The nesting of `cellChild` from the words.** -/
theorem nesting_of_words {BA BR : Diagram} (hCA : IsConnectedSkew BA) (hCR : IsConnectedSkew BR)
    (hSm : Prof.span (cellProfile (BA)).2 ≤ Prof.span (cellProfile (BR)).2)
    (cs r : Fin (Prof.span (cellProfile (BR)).2 + 1))
    (hcs1 : 1 ≤ cs.val) (hcsS : cs.val ≤ Prof.span (cellProfile (BA)).2)
    (hrS : r.val = Prof.span (cellProfile (BA)).2)
    (hcsA : wordY (BA) cs.val ≠ 1)
    (hY : ∀ k, 1 ≤ k → k ≤ Prof.span (cellProfile (BA)).2 →
      (wordY (BR) k = 1 ↔ (k = cs.val ∨ wordY (BA) k = 1)))
    (hX : ∀ k, 1 ≤ k → k ≤ Prof.span (cellProfile (BA)).2 →
      ((k < Prof.span (cellProfile (BR)).2 ∧ wordX (BR) k = 1) ↔
        (k = Prof.span (cellProfile (BA)).2 ∨
          (k < Prof.span (cellProfile (BA)).2 ∧ wordX (BA) k = 1)))) :
    cs ∉ (Finset.univ.image (Prof.properCol (cellProfile (BA)).2)).map (castE hSm) ∧
    r ∉ (Finset.univ.image (Prof.properRow (cellProfile (BA)).2)).map (castE hSm) ∧
    (Finset.univ.image (Prof.properCol (cellProfile (BR)).2)).filter
        (fun c => c.val ≤ Prof.span (cellProfile (BA)).2) =
      insert cs ((Finset.univ.image (Prof.properCol (cellProfile (BA)).2)).map
        (castE hSm)) ∧
    (Finset.univ.image (Prof.properRow (cellProfile (BR)).2)).filter
        (fun i => i.val ≤ Prof.span (cellProfile (BA)).2) =
      insert r ((Finset.univ.image (Prof.properRow (cellProfile (BA)).2)).map
        (castE hSm)) := by
  set S := Prof.span (cellProfile (BA)).2 with hS
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨y, hy, hyc⟩ := Finset.mem_map.1 h
    have h1 := (mem_image_properCol_word hCA y).1 hy
    have : y.val = cs.val := by simpa [castE_val] using congrArg Fin.val hyc
    exact hcsA (this ▸ h1.2)
  · intro h
    obtain ⟨y, hy, hyc⟩ := Finset.mem_map.1 h
    have h1 := (mem_image_properRow_word hCA y).1 hy
    have : y.val = r.val := by simpa [castE_val] using congrArg Fin.val hyc
    omega
  · ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_map, mem_image_properCol_word hCR,
      mem_image_properCol_word hCA]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases (hY x.val h1 h3).1 h2 with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr ⟨⟨x.val, by omega⟩, ⟨h1, h⟩, Fin.ext rfl⟩
    · rintro (hx | ⟨y, ⟨h1, h2⟩, hyx⟩)
      · subst hx
        exact ⟨⟨hcs1, (hY x.val hcs1 hcsS).2 (Or.inl rfl)⟩, hcsS⟩
      · have hv : y.val = x.val := by simpa [castE_val] using congrArg Fin.val hyx
        have hxS : x.val ≤ S := by have := y.2; omega
        exact ⟨⟨by omega, (hY x.val (by omega) hxS).2 (Or.inr (by rw [← hv]; exact h2))⟩, hxS⟩
  · ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_map, mem_image_properRow_word hCR,
      mem_image_properRow_word hCA]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      rcases (hX x.val h1 h4).1 ⟨h2, h3⟩ with h | ⟨h, h'⟩
      · exact Or.inl (Fin.ext (by omega))
      · exact Or.inr ⟨⟨x.val, by omega⟩, ⟨h1, h, h'⟩, Fin.ext rfl⟩
    · rintro (hx | ⟨y, ⟨h1, h2, h3⟩, hyx⟩)
      · subst hx
        have := (hX x.val (by omega) (by omega)).2 (Or.inl hrS)
        exact ⟨⟨by omega, this.1, this.2⟩, by omega⟩
      · have hv : y.val = x.val := by simpa [castE_val] using congrArg Fin.val hyx
        have hxS : x.val ≤ S := by have := y.2; omega
        have := (hX x.val (by omega) hxS).2 (Or.inr ⟨by omega, by rw [← hv]; exact h3⟩)
        exact ⟨⟨by omega, this.1, this.2⟩, hxS⟩

end SkewRestorationClock.Grid
