/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.CommonCut

/-!
# A square cut forces the pivot row

Let the rows of a short profile `Y` and the rows of a long profile `Q` be related by: the rows of
`Q` below `S` are rows of `Y`, the columns of `Y` are columns of `Q`, `Y` retains a row `n` that `Q`
does not, and `Q` has a square cut before `S + 1`.  Then `Q` retains the row `S`.  The count: the
index set of `Y` embeds into the retained flags of `Q` below the cut through its columns, and those
flags embed into the rows of `Y` other than `n` through the rows of `Q`.

Sorry-free.
-/

namespace SkewRestorationBash

namespace Rational

theorem pivot_row_of_count {N : ℕ} {J K0 : Type*} [Fintype J] [DecidableEq J] [Fintype K0]
    [DecidableEq K0] (rowsY colsY : J ↪ Fin N) (rowsQ colsQ : K0 ↪ Fin N) {S : ℕ} {n : Fin N}
    (hQY : ∀ i, (rowsQ i).val < S → ∃ j, rowsY j = rowsQ i)
    (hYQ : ∀ j, ∃ i, colsQ i = colsY j) (hn : n ∈ Set.range rowsY) (hnQ : n ∉ Set.range rowsQ)
    (hR : HasSquareCutBefore (fun i => (rowsQ i).val) (fun i => (colsQ i).val) (S + 1))
    (hYlt : ∀ j, (colsY j).val < S) : ∃ i, (rowsQ i).val = S := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨j0, hj0⟩ := hn
  -- J embeds into the retained flags below the cut
  let Jc := {i : K0 // (rowsQ i).val < S + 1}
  have hcol : ∀ j, ∃ i : Jc, colsQ i.val = colsY j := by
    intro j
    obtain ⟨i, hi⟩ := hYQ j
    have hc : (colsQ i).val < S + 1 := by rw [hi]; have := hYlt j; omega
    exact ⟨⟨i, (hR i).mpr hc⟩, hi⟩
  choose f hf using hcol
  have hfinj : Function.Injective f := by
    intro a b hab
    have : colsY a = colsY b := by rw [← hf a, ← hf b, hab]
    exact colsY.injective this
  -- the retained flags below the cut embed into the rows of Y other than n
  have hrow : ∀ i : Jc, ∃ j : {j // j ≠ j0}, rowsY j.val = rowsQ i.val := by
    intro i
    have hlt : (rowsQ i.val).val < S := by
      have h1 := i.property
      have h2 := hno i.val
      omega
    obtain ⟨j, hj⟩ := hQY i.val hlt
    refine ⟨⟨j, fun hjj => ?_⟩, hj⟩
    subst hjj
    exact hnQ ⟨i.val, by rw [← hj, hj0]⟩
  choose g hg using hrow
  have hginj : Function.Injective g := by
    intro a b hab
    have : rowsQ a.val = rowsQ b.val := by rw [← hg a, ← hg b, hab]
    exact Subtype.ext (rowsQ.injective this)
  have h1 : Fintype.card J ≤ Fintype.card Jc := Fintype.card_le_of_injective f hfinj
  have h2 : Fintype.card Jc ≤ Fintype.card {j : J // j ≠ j0} := Fintype.card_le_of_injective g hginj
  have h3 : Fintype.card {j : J // j ≠ j0} = Fintype.card J - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have h4 : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨j0⟩
  omega

end Rational

end SkewRestorationBash
