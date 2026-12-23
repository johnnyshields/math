/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailLinkEmbed

/-!
# The embedded negative inverse depends only on the flag sets

Two inverses of the same raw matrix restricted to flag lists with equal ranges give the same
embedded negative inverse.
-/

open scoped Matrix

namespace SkewRestorationBash

variable {ι I C I' C' K : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
  [Fintype C] [DecidableEq C] [Fintype I'] [DecidableEq I'] [Fintype C'] [DecidableEq C']
  [Field K]

/-- Flag lists with equal ranges differ by a reindexing. -/
theorem exists_equiv_of_range_eq {J J' : Type*} (f : J ↪ ι) (f' : J' ↪ ι)
    (h : Set.range f = Set.range f') : ∃ e : J ≃ J', ∀ j, f' (e j) = f j := by
  refine ⟨(Equiv.ofInjective f f.injective).trans
    ((Equiv.subtypeEquivRight (fun x => by rw [h])).trans (Equiv.ofInjective f' f'.injective).symm), fun j => ?_⟩
  simp only [Equiv.trans_apply]
  rw [Equiv.apply_ofInjective_symm f'.injective]
  rfl

/-- The embedded negative inverse is determined entrywise by its values at the flag pairs. -/
theorem embedded_eq_of_entries (rows : I ↪ ι) (cols : C ↪ ι) (B : Matrix C I K)
    (rows' : I' ↪ ι) (cols' : C' ↪ ι) (B' : Matrix C' I' K)
    (hr : Set.range rows = Set.range rows') (hc : Set.range cols = Set.range cols')
    (hB : ∀ j i j' i', cols j = cols' j' → rows i = rows' i' → B j i = B' j' i') :
    embeddedNegativeInverse rows cols B = embeddedNegativeInverse rows' cols' B' := by
  ext a b
  by_cases ha : a ∈ Set.range cols
  · by_cases hb : b ∈ Set.range rows
    · obtain ⟨j, rfl⟩ := ha
      obtain ⟨i, rfl⟩ := hb
      have ha' : cols j ∈ Set.range cols' := hc ▸ ⟨j, rfl⟩
      have hb' : rows i ∈ Set.range rows' := hr ▸ ⟨i, rfl⟩
      obtain ⟨j', hj'⟩ := ha'
      obtain ⟨i', hi'⟩ := hb'
      rw [embed_apply_flags, ← hj', ← hi', embed_apply_flags, hB j i j' i' hj'.symm hi'.symm]
    · rw [embed_apply_not_row _ _ _ _ hb, embed_apply_not_row _ _ _ _ (hr ▸ hb)]
  · rw [embed_apply_not_col _ _ _ ha, embed_apply_not_col _ _ _ (hc ▸ ha)]

/-- Two inverses of the same matrix on flag lists with equal ranges agree at every flag pair. -/
theorem inverse_entries_eq_of_range (M : Matrix ι ι K) (rows : I ↪ ι) (cols : C ↪ ι)
    (V : Matrix C I K) (rows' : I' ↪ ι) (cols' : C' ↪ ι) (V' : Matrix C' I' K)
    (hr : Set.range rows = Set.range rows') (hc : Set.range cols = Set.range cols')
    (hAV : M.submatrix rows cols * V = 1)
    (hVA' : V' * M.submatrix rows' cols' = 1) :
    ∀ j i j' i', cols j = cols' j' → rows i = rows' i' → V j i = V' j' i' := by
  obtain ⟨e1, he1⟩ := exists_equiv_of_range_eq rows rows' hr
  obtain ⟨e2, he2⟩ := exists_equiv_of_range_eq cols cols' hc
  have hA' : M.submatrix rows' cols' = (M.submatrix rows cols).submatrix e1.symm e2.symm := by
    ext i' c'
    simp only [Matrix.submatrix_apply]
    rw [← he1 (e1.symm i'), ← he2 (e2.symm c'), Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hV'' : (M.submatrix rows cols).submatrix e1.symm e2.symm * V.submatrix e2.symm e1.symm
      = 1 := by
    rw [Matrix.submatrix_mul_equiv, hAV, Matrix.submatrix_one_equiv]
  have hV : V' = V.submatrix e2.symm e1.symm := by
    calc V' = V' * (M.submatrix rows' cols' * V.submatrix e2.symm e1.symm) := by
          rw [hA', hV'', Matrix.mul_one]
      _ = V.submatrix e2.symm e1.symm := by rw [← Matrix.mul_assoc, hVA', Matrix.one_mul]
  intro j i j' i' hj hi
  have hj2 : e2 j = j' := cols'.injective (by rw [he2, hj])
  have hi2 : e1 i = i' := rows'.injective (by rw [he1, hi])
  rw [hV]
  simp only [Matrix.submatrix_apply]
  rw [← hj2, ← hi2, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- The embedded negative inverse of an inverse of `M` on flag lists is determined by the
ranges of the lists. -/
theorem embedded_eq_of_range (M : Matrix ι ι K) (rows : I ↪ ι) (cols : C ↪ ι) (V : Matrix C I K)
    (rows' : I' ↪ ι) (cols' : C' ↪ ι) (V' : Matrix C' I' K)
    (hr : Set.range rows = Set.range rows') (hc : Set.range cols = Set.range cols')
    (hAV : M.submatrix rows cols * V = 1) (hVA' : V' * M.submatrix rows' cols' = 1) :
    embeddedNegativeInverse rows cols V = embeddedNegativeInverse rows' cols' V' :=
  embedded_eq_of_entries rows cols V rows' cols' V' hr hc
    (inverse_entries_eq_of_range M rows cols V rows' cols' V' hr hc hAV hVA')

end SkewRestorationBash
