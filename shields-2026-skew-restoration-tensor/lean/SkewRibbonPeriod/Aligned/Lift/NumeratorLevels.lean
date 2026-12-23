-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Lift/NumeratorLevels.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Lift/NumeratorLevels.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Lift/NumeratorLevels.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Lift.NumeratorCounts

/-!
# Transfer of label counts from a block to a numerator

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`): "These are
singleton cuts in the full source lists, including every common beta."

A numerator keeps the rows and columns of the proper matrix between two blocks, minus one row and
one column.  Its label count at an absolute level agrees with that of an adjacent block whenever
the rows and columns it adds all lie on the far side of the level:

* `labelCount_lower` (the block `G'` below the numerator, level below the top row of `G'`): the
  added rows lie above the top row of `G'` and the added columns above every row of `G'`
  (separation), so nothing is counted that the block does not count.
* `labelCount_upper` (the block `G` above the numerator, level at least the bottom column of `G`):
  the added rows and columns all lie below the bottom column of `G`, so each is counted, and the
  removed column of `G` and the removed row cancel against the interval lengths.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- **Lower transfer.**  Let `G' = (s', e')` be the block ending the numerator's window, with rows
`[s' + 1, e' + 1]` and columns `[s', e']`.  Rows `[a₀, e' + 1] \ {s' + 1}` and columns
`[b₀, e'] \ {dc}` (`dc < s'` or `e' < dc`) with `a₀ ≤ s' + 1`, `b₀ ≤ s'` have the same label count
as the block at every level below the top row of `G'`. -/
theorem labelCount_lower {n : ℕ} (P : Profile n) {s' e' a₀ b₀ dc : ℕ}
    (hsep : SeparatedAt (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s') (he' : e' + 1 ≤ n)
    (ha₀ : a₀ ≤ s' + 1) (hb₀ : b₀ ≤ s') (hdc : dc < s' ∨ e' < dc) (hs'e : s' ≤ e') {L : ℤ}
    (hL : L < xN P (s' + 1)) :
    labelCount P ((Finset.Icc a₀ (e' + 1)).erase (s' + 1)) ((Finset.Icc b₀ e').erase dc) L =
      labelCount P (Finset.Icc (s' + 1) (e' + 1)) (Finset.Icc s' e') L := by
  refine labelCount_congr P L (fun a ha => ?_) (fun b hb => ?_)
  · simp only [Finset.mem_erase, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, h3⟩
      by_contra hlt
      have := xN_lt P (show a < s' + 1 by omega) (by omega)
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨?_, by omega, by omega⟩
      rintro rfl
      omega
  · simp only [Finset.mem_erase, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, by omega⟩
      by_contra hlt
      have := xN_lt_zN_of_sep P hsep (a := s' + 1) (b := b) (by omega) le_rfl (by omega)
      omega
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, by omega, by omega⟩

/-- **Upper transfer.**  Let `G = (s, e)` be the block opening the numerator's window, with rows
`[s + 1, e + 1]` and columns `[s, e]`, and suppose its last column is counted at the level `L`.  The
numerator keeps rows `[s + 1, c + 1] \ {d}` and columns `[s, c] \ {e}`, where `e + 2 ≤ d ≤ c + 1`.
Every added row lies below the last column of `G` and every added column below its last column, so
all are counted, and the numerator's label count at `L` is that of `G`. -/
theorem labelCount_upper {n : ℕ} (P : Profile n) {s e c d : ℕ}
    (hsep : SeparatedAt (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) (e + 1)) (hc : c + 1 ≤ n + 1)
    (hse : s ≤ e) (hec : e ≤ c) (hd1 : e + 2 ≤ d) (hd2 : d ≤ c + 1)
    (hdn : c + 1 ≤ n ∨ d = c + 1) {L : ℤ}
    (hL : zN P e ≤ L) :
    labelCount P ((Finset.Icc (s + 1) (c + 1)).erase d) ((Finset.Icc s c).erase e) L =
      labelCount P (Finset.Icc (s + 1) (e + 1)) (Finset.Icc s e) L := by
  have hrow : ∀ a, e + 2 ≤ a → a ≤ n → xN P a ≤ L := fun a ha han => by
    have := xN_lt_zN_of_sep P hsep (a := a) (b := e) (by omega) ha han
    omega
  have hcol : ∀ b, e < b → b ≤ n → zN P b ≤ L := fun b hb hbn => by
    have := zN_lt P hb hbn
    omega
  unfold labelCount
  have hR : ((Finset.Icc (s + 1) (c + 1)).erase d).filter (fun a => xN P a ≤ L) =
      (Finset.Icc (s + 1) (e + 1)).filter (fun a => xN P a ≤ L) ∪
        (Finset.Icc (e + 2) (c + 1)).erase d := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc, Finset.mem_union]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      by_cases ha : a ≤ e + 1
      · exact Or.inl ⟨⟨h2, ha⟩, h4⟩
      · exact Or.inr ⟨h1, by omega, h3⟩
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨⟨by omega, by omega, by omega⟩, h3⟩
      · exact ⟨⟨h1, by omega, h3⟩, hrow a h2 (by omega)⟩
  have hC : ((Finset.Icc s c).erase e).filter (fun b => zN P b ≤ L) =
      ((Finset.Icc s e).filter (fun b => zN P b ≤ L)).erase e ∪ Finset.Icc (e + 1) c := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc, Finset.mem_union]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      by_cases hb : b ≤ e
      · exact Or.inl ⟨h1, ⟨h2, hb⟩, h4⟩
      · exact Or.inr ⟨by omega, h3⟩
    · rintro (⟨h1, ⟨h2, h3⟩, h4⟩ | ⟨h1, h2⟩)
      · exact ⟨⟨h1, h2, by omega⟩, h4⟩
      · exact ⟨⟨by omega, by omega, by omega⟩, hcol b (by omega) (by omega)⟩
  rw [hR, hC, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · have hmem : e ∈ (Finset.Icc s e).filter (fun b => zN P b ≤ L) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨hse, le_rfl⟩, hL⟩
    have h1 := Finset.card_erase_of_mem hmem
    have h2 := Finset.card_erase_of_mem (Finset.mem_Icc.2 ⟨hd1, hd2⟩)
    have h3 : 0 < ((Finset.Icc s e).filter (fun b => zN P b ≤ L)).card := Finset.card_pos.2 ⟨e, hmem⟩
    simp only [Nat.card_Icc] at h2 ⊢
    rw [h1]
    push_cast [Nat.cast_sub h3]
    omega
  · rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha
    simp only [Finset.mem_erase, Finset.mem_Icc] at hb
    omega
  · rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc] at ha
    simp only [Finset.mem_Icc] at hb
    omega

end SkewRibbonPeriod
