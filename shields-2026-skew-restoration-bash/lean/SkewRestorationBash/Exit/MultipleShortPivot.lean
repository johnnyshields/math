/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.TerminalRealization

/-!
# The blind-window classification from its three tests (`rs:short-pivot`)

On the square band `[S-p+1, S]` the physical argument establishes three facts about the actual
weak flags `(R, C')` against the native central forest `(I, C)` (positions relative to the band, the
terminal coordinate `w`): every native central column is present (`C ⊆ C'`), every actual row is a
native row or the terminal row (`R ⊆ insert w I`), and the band is square (`|R| = |C'|`, as is the
native forest).  This module proves that these three give exactly the three alternatives of the
paper: the native forest with a vacant head, one extra column `c` and the row `S`, or one native row
replaced by `S`.  That is `TerminalEdit`, the literal edit of a proper terminal board.
-/

namespace SkewRestorationBash

/-- **The three alternatives of the blind window.** -/
theorem short_pivot_classification {w : ℤ} {I C R C' : Finset ℤ}
    (hIw : ∀ i ∈ I, i < w)
    (hR : R ⊆ insert w I) (hC : C ⊆ C') (hC'range : ∀ c ∈ C', 0 ≤ c ∧ c ≤ w)
    (hsq : R.card = C'.card) (hsqn : I.card = C.card) :
    TerminalEdit w I C R C' := by
  classical
  have hwI : w ∉ I := fun h => lt_irrefl _ (hIw w h)
  by_cases hwR : w ∈ R
  · have hsub : R.erase w ⊆ I := by
      intro x hx
      have := hR (Finset.mem_of_mem_erase hx)
      rcases Finset.mem_insert.mp this with h | h
      · exact absurd h (Finset.ne_of_mem_erase hx)
      · exact h
    have hcard : (R.erase w).card + 1 = R.card := Finset.card_erase_add_one hwR
    have hle : (R.erase w).card ≤ I.card := Finset.card_le_card hsub
    have hCC : C.card ≤ C'.card := Finset.card_le_card hC
    by_cases heq : (R.erase w).card = I.card
    · have hRe : R.erase w = I := Finset.eq_of_subset_of_card_le hsub (le_of_eq heq.symm)
      have hRI : R = insert w I := by
        rw [← hRe, Finset.insert_erase hwR]
      have hc1 : C'.card = C.card + 1 := by omega
      obtain ⟨c, hcC', hcC⟩ : ∃ c ∈ C', c ∉ C := by
        by_contra hne
        push_neg at hne
        have : C' ⊆ C := hne
        have := Finset.card_le_card this
        omega
      have hCe : C' = insert c C := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | h
          · exact hcC'
          · exact hC h
        · rw [Finset.card_insert_of_notMem hcC]; omega
      rw [hRI, hCe]
      exact TerminalEdit.add c hcC (hC'range c hcC').1 (hC'range c hcC').2
    · have hlt : (R.erase w).card + 1 = I.card := by
        have : C.card ≤ C'.card := hCC
        omega
      obtain ⟨i, hiI, hiR⟩ : ∃ i ∈ I, i ∉ R.erase w := by
        by_contra hne
        push_neg at hne
        have : I ⊆ R.erase w := hne
        have := Finset.card_le_card this
        omega
      have hRe : R.erase w = I.erase i := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          refine Finset.mem_erase.mpr ⟨?_, hsub hx⟩
          rintro rfl
          exact hiR hx
        · rw [Finset.card_erase_of_mem hiI]; omega
      have hRI : R = insert w (I.erase i) := by
        rw [← hRe, Finset.insert_erase hwR]
      have hC'C : C' = C := by
        symm
        apply Finset.eq_of_subset_of_card_le hC
        omega
      rw [hRI, hC'C]
      exact TerminalEdit.replace i hiI
  · have hsub : R ⊆ I := by
      intro x hx
      rcases Finset.mem_insert.mp (hR hx) with h | h
      · exact absurd (h ▸ hx) hwR
      · exact h
    have hRC : C'.card ≤ C.card := by
      have := Finset.card_le_card hsub
      omega
    have hCC : C.card ≤ C'.card := Finset.card_le_card hC
    have hC'C : C' = C := by
      symm
      exact Finset.eq_of_subset_of_card_le hC hRC
    have hRI : R = I := by
      apply Finset.eq_of_subset_of_card_le hsub
      omega
    rw [hRI, hC'C]
    exact TerminalEdit.unchanged

end SkewRestorationBash
