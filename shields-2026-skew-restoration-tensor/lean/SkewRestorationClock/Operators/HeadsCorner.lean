/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsCorner.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.CompInv
import SkewRestorationClock.Ribbon.SortedSquare
import SkewRestorationClock.Operators.HeadBlocks

/-!
# The corner of a nonspanning window vanishes

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`): "On the source it vanishes because both end sites there are the one
nonspanning choice."

Let `L` be a padded inverse of `M_H` for the selection `(C, I)` with a pairing `e : C ≃ I`, and
`compIdx e` the component index of a column (`Ribbon.SortedSquare`).  The corner of the window
`[a, a + w]` is the entry `L a (a + w)`.

* `corner_ne_zero_same_comp`: a nonzero corner has the column `a` and the row `a + w` in one
  component.  A window that selects the column `a` but whose row `a + w` lies in a later component
  (a nonspanning window) has zero corner: the entry is an upper block entry of the block
  triangular inverse (`Ribbon.L_eq_zero_of_lt`).
* `corner_zero_of_nonspanning`: the form for a window none of whose pairs of column `a` and row
  `a + w` lie in one component.
* `corner_eq_of_nonspanning`: two nonspanning windows have equal corners.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix SkewRestorationClock.Ribbon

variable {K : Type*} [Field K] {m a w : ℕ} {H : K⟦X⟧}
  {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))}

/-- **A nonzero corner lies in one component.**  If the corner of the window `[a, a + w]` is
nonzero, the column `a` and the row `a + w` belong to the same component of the pairing. -/
theorem corner_ne_zero_same_comp (hw : a + (w + 1) ≤ m + 1)
    (hL : IsPaddedInverse (mulMat m H) L C I) (e : C ≃ I)
    (hne : blk L a a (w + 1) 0 (Fin.last w) ≠ 0) :
    ∃ c c' : C, ((c : Fin (m + 1)) : ℕ) = a ∧ ((e c' : Fin (m + 1)) : ℕ) = a + w ∧
      compIdx e c = compIdx e c' := by
  classical
  rw [blk_apply_win L hw] at hne
  have hrow : winEmb a w hw 0 ∈ C := by
    by_contra h
    exact hne (hL.row_eq_zero _ h _)
  have hcol : winEmb a w hw (Fin.last w) ∈ I := by
    by_contra h
    exact hne (hL.col_eq_zero _ _ h)
  have hc : (((⟨_, hrow⟩ : C) : Fin (m + 1)) : ℕ) = a := by simp [winEmb]
  have hc' : ((e (e.symm ⟨_, hcol⟩) : Fin (m + 1)) : ℕ) = a + w := by
    rw [Equiv.apply_symm_apply]
    simp [winEmb]
  refine ⟨⟨_, hrow⟩, e.symm ⟨_, hcol⟩, hc, hc', ?_⟩
  rcases lt_trichotomy (compIdx e (⟨_, hrow⟩ : C)) (compIdx e (e.symm ⟨_, hcol⟩)) with h | h | h
  · exfalso
    have := L_eq_zero_of_lt hL e (compIdx e) (fun c c' h => sorted_cut c c' h) _ _ h
    rw [Equiv.apply_symm_apply] at this
    exact hne this
  · exact h
  · exfalso
    have := sorted_cut (e := e) (e.symm ⟨_, hcol⟩) (⟨_, hrow⟩ : C) h
    omega

/-- **The corner of a nonspanning window vanishes.**  If no column `a` and row `a + w` of the
pairing lie in one component, the corner of the window `[a, a + w]` is `0`. -/
theorem corner_zero_of_nonspanning (hw : a + (w + 1) ≤ m + 1)
    (hL : IsPaddedInverse (mulMat m H) L C I) (e : C ≃ I)
    (hnon : ∀ c c' : C, ((c : Fin (m + 1)) : ℕ) = a → ((e c' : Fin (m + 1)) : ℕ) = a + w →
      compIdx e c ≠ compIdx e c') :
    blk L a a (w + 1) 0 (Fin.last w) = 0 := by
  by_contra hne
  obtain ⟨c, c', h1, h2, h3⟩ := corner_ne_zero_same_comp hw hL e hne
  exact hnon c c' h1 h2 h3

/-- Two nonspanning windows have equal corners. -/
theorem corner_eq_of_nonspanning {b : ℕ} (hwa : a + (w + 1) ≤ m + 1) (hwb : b + (w + 1) ≤ m + 1)
    (hL : IsPaddedInverse (mulMat m H) L C I) (e : C ≃ I)
    (hna : ∀ c c' : C, ((c : Fin (m + 1)) : ℕ) = a → ((e c' : Fin (m + 1)) : ℕ) = a + w →
      compIdx e c ≠ compIdx e c')
    (hnb : ∀ c c' : C, ((c : Fin (m + 1)) : ℕ) = b → ((e c' : Fin (m + 1)) : ℕ) = b + w →
      compIdx e c ≠ compIdx e c') :
    blk L a a (w + 1) 0 (Fin.last w) = blk L b b (w + 1) 0 (Fin.last w) := by
  rw [corner_zero_of_nonspanning hwa hL e hna, corner_zero_of_nonspanning hwb hL e hnb]

/-- **A nonzero entry on or above the diagonal lies in one component.**  If `L i j ≠ 0` with
`i ≤ j`, then `i` is a selected column, `j` a selected row, and the column `i` and the row `j`
belong to the same component of the pairing. -/
theorem entry_ne_zero_same_comp {n : ℕ} {L : Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    {C I : Finset (Fin (n + 1))} (hL : IsPaddedInverse (mulMat n H) L C I) (e : C ≃ I)
    {i j : Fin (n + 1)} (hij : i ≤ j) (hne : L i j ≠ 0) :
    ∃ (hi : i ∈ C) (hj : j ∈ I), compIdx e (⟨i, hi⟩ : C) = compIdx e (e.symm ⟨j, hj⟩) := by
  classical
  have hrow : i ∈ C := by
    by_contra h
    exact hne (hL.row_eq_zero _ h _)
  have hcol : j ∈ I := by
    by_contra h
    exact hne (hL.col_eq_zero _ _ h)
  refine ⟨hrow, hcol, ?_⟩
  rcases lt_trichotomy (compIdx e (⟨i, hrow⟩ : C)) (compIdx e (e.symm ⟨j, hcol⟩)) with h | h | h
  · exfalso
    have := L_eq_zero_of_lt hL e (compIdx e) (fun c c' h => sorted_cut c c' h) _ _ h
    rw [Equiv.apply_symm_apply] at this
    exact hne this
  · exact h
  · exfalso
    have := sorted_cut (e := e) (e.symm ⟨j, hcol⟩) (⟨i, hrow⟩ : C) h
    rw [Equiv.apply_symm_apply] at this
    have hlt : (j : ℕ) < i := this
    have : (i : ℕ) ≤ j := hij
    omega

end SkewRestorationClock.Operators
