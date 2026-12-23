/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitTurned
import SkewRestorationBash.Exit.OneTailCapInverseSupport
import SkewRestorationBash.OrdinaryBoardFlags
import SkewRestorationBash.Exit.EmbeddedFlagSolution
import SkewRestorationBash.Exit.GapBoardBias

/-!
# The leading block of a gap board at a square cut

If the rows and columns of a physical gap board balance from position `c` on, then its inverse has
no entry from an output below `c` to an input at or above `c`.  The negative inverse restricted to
the positions below `c` is then the negative inverse of the leading block: it solves the flag
equations of the physical raw matrix of width `c` on the flags below `c`.

The paper (`rs:equal-end-middle`): "On each leading cap block the equations at rows below \(B\)
specialize to lower-field connected row equations."

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

variable {w : ℕ}

/-- The physical raw matrix is lower triangular. -/
theorem physRaw_lt_zero {n : ℕ} (i j : Fin n) (h : i < j) : physicalRawMatrix n i j = 0 := by
  unfold physicalRawMatrix
  rw [Shields.toeplitzLower_apply, ite_eq_right (by exact not_le.mpr h)]

/-- A balanced block from `c` has equally many rows and columns below `c`. -/
theorem gapBoard_card_lt_eq (B : OrdinaryGapBoard (physicalRawMatrix (w + 1))) (c : ℕ)
    (hbal : LastComponent.bal (B.rows.map Fin.valEmbedding) (B.cols.map Fin.valEmbedding) c = 0) :
    Fintype.card {i : ↥B.rows // i.val.val < c} =
      Fintype.card {j : ↥B.cols // j.val.val < c} := by
  classical
  have hr : ∀ S : Finset (Fin (w + 1)),
      Fintype.card {i : ↥S // i.val.val < c} = (S.filter (fun i => i.val < c)).card := by
    intro S
    rw [Fintype.card_subtype]
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.property, hy⟩
    · rintro ⟨hx, hlt⟩; exact ⟨⟨x, hx⟩, hlt, rfl⟩
  have hge : ∀ S : Finset (Fin (w + 1)),
      ((S.map Fin.valEmbedding).filter (fun x => c ≤ x)).card =
        (S.filter (fun i => ¬ i.val < c)).card := by
    intro S
    rw [Finset.filter_map, Finset.card_map]
    congr 1
    ext x
    simp
  have h1 := B.card_rows_eq_card_cols
  have e1 := Finset.card_filter_add_card_filter_not (s := B.rows) (fun i : Fin (w + 1) => i.val < c)
  have e2 := Finset.card_filter_add_card_filter_not (s := B.cols) (fun i : Fin (w + 1) => i.val < c)
  have hb : ((B.rows.map Fin.valEmbedding).filter (fun x => c ≤ x)).card =
      ((B.cols.map Fin.valEmbedding).filter (fun x => c ≤ x)).card := by
    unfold LastComponent.bal at hbal
    omega
  rw [hge, hge] at hb
  rw [hr, hr]
  omega

/-- No output below `c` at an input at or above `c`, when the block from `c` is balanced. -/
theorem gapBoard_physicalInverse_zero_block (B : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (c : ℕ) (hbal : LastComponent.bal (B.rows.map Fin.valEmbedding)
      (B.cols.map Fin.valEmbedding) c = 0)
    {a r : Fin (w + 1)} (hac : a.val < c) (hrc : c ≤ r.val) : B.physicalInverse a r = 0 := by
  classical
  by_cases ha : a ∈ B.cols
  · by_cases hr : r ∈ B.rows
    · have h0 : B.inverse ⟨a, ha⟩ ⟨r, hr⟩ = 0 := by
        refine BlockInverse.inverse_zero_block
          ((physicalRawMatrix (w + 1)).submatrix (fun i : ↥B.rows => i.val)
            (fun j : ↥B.cols => j.val))
          B.inverse B.square_mul_inverse B.inverse_mul_square (fun i => i.val.val < c)
          (fun j => j.val.val < c) ?_ (gapBoard_card_lt_eq B c hbal) ⟨a, ha⟩ ⟨r, hr⟩ hac
          (by simpa using hrc)
        intro i j hi hj
        simp only [Matrix.submatrix_apply]
        exact physRaw_lt_zero _ _ (by
          change i.val.val < j.val.val
          omega)
      rw [gapBoard_physicalInverse_apply B ha hr, h0, neg_zero]
    · exact B.input_absent hr
  · exact B.output_absent ha

/-- A physical gap board solves the flag equations, in its sorted form. -/
theorem split_gapBoard_flagSolution (B : OrdinaryGapBoard (physicalRawMatrix (w + 1))) :
    FlagSolution (physicalRawMatrix (w + 1)) B.physicalInverse (Set.range B.rowEmb)
      (Set.range B.colEmb) := by
  have h : B.physicalInverse = embeddedNegativeInverse B.rowEmb B.colEmb B.sortedInverse := by
    refine (embedded_inverse_eq_of_flag_ranges B.rowEmb B.colEmb
      (Function.Embedding.subtype (· ∈ B.rows)) (Function.Embedding.subtype (· ∈ B.cols))
      (physicalRawMatrix (w + 1)) B.sortedInverse B.inverse B.sortedInverse_mul_sortedSquare
      B.raw_mul_inverse ?_ ?_).symm
    · ext x
      simp only [Set.mem_range, Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨B.rowIso a, rfl⟩
      · rintro ⟨⟨y, hy⟩, rfl⟩
        exact ⟨B.rowIso.symm ⟨y, hy⟩, by simp [OrdinaryGapBoard.rowEmb]⟩
    · ext x
      simp only [Set.mem_range, Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨B.colIso a, rfl⟩
      · rintro ⟨⟨y, hy⟩, rfl⟩
        exact ⟨B.colIso.symm ⟨y, hy⟩, by simp [OrdinaryGapBoard.colEmb]⟩
  rw [h]
  exact embedded_flagSolution B.rowEmb B.colEmb (physicalRawMatrix (w + 1)) B.sortedInverse
    B.sortedSquare_mul_sortedInverse B.sortedInverse_mul_sortedSquare

/-- A flag of a gap board satisfies the flag equations of both sides. -/
theorem split_gapBoard_mem_rows (B : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    {i : Fin (w + 1)} : i ∈ Set.range B.rowEmb ↔ i ∈ B.rows := by
  constructor
  · rintro ⟨a, rfl⟩
    exact (B.rowIso a).2
  · intro h
    exact ⟨B.rowIso.symm ⟨i, h⟩, by simp [OrdinaryGapBoard.rowEmb]⟩

/-- A flag of a gap board satisfies the flag equations of both sides. -/
theorem split_gapBoard_mem_cols (B : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    {i : Fin (w + 1)} : i ∈ Set.range B.colEmb ↔ i ∈ B.cols := by
  constructor
  · rintro ⟨a, rfl⟩
    exact (B.colIso a).2
  · intro h
    exact ⟨B.colIso.symm ⟨i, h⟩, by simp [OrdinaryGapBoard.colEmb]⟩

/-- **The negative inverse of a gap board at a balanced cut, restricted to the positions below the
cut, solves the flag equations of the leading block.** -/
theorem gapBoard_leading_flagSolution (B : OrdinaryGapBoard (physicalRawMatrix (w + 1))) (c : ℕ)
    (hc : c ≤ w + 1)
    (hbal : LastComponent.bal (B.rows.map Fin.valEmbedding) (B.cols.map Fin.valEmbedding) c = 0) :
    FlagSolution (physicalRawMatrix c)
      (B.physicalInverse.submatrix (Fin.castLE hc) (Fin.castLE hc))
      {i : Fin c | Fin.castLE hc i ∈ B.rows} {j : Fin c | Fin.castLE hc j ∈ B.cols} := by
  classical
  have hFS := split_gapBoard_flagSolution B
  have hT : ∀ i j : Fin c, physicalRawMatrix c i j =
      physicalRawMatrix (w + 1) (Fin.castLE hc i) (Fin.castLE hc j) := by
    intro i j
    unfold physicalRawMatrix
    rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
    rfl
  have hsum : ∀ f : Fin (w + 1) → CohField, (∀ a : Fin (w + 1), c ≤ a.val → f a = 0) →
      ∑ a : Fin (w + 1), f a = ∑ a : Fin c, f (Fin.castLE hc a) := by
    intro f hf
    rw [← Finset.sum_image (s := Finset.univ) (g := Fin.castLE hc) (f := f)
      (fun x _ y _ h => Fin.castLE_injective hc h)]
    refine (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => hf a ?_).symm
    by_contra hlt
    exact ha (Finset.mem_image.mpr ⟨⟨a.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  refine ⟨fun i j hij => ?_, fun r hr j => ?_, fun c' hc' i => ?_⟩
  · refine ⟨?_, ?_⟩
    · by_contra h
      exact hij (B.output_absent h)
    · by_contra h
      exact hij (B.input_absent h)
  · have h1 := B.row_equation (show Fin.castLE hc r ∈ B.rows from hr) (Fin.castLE hc j)
    have h2 := hsum (fun a => physicalRawMatrix (w + 1) (Fin.castLE hc r) a *
      B.physicalInverse a (Fin.castLE hc j)) (fun a ha => by
        rw [physRaw_lt_zero _ _ (by change (r.val : ℕ) < a.val; have := r.isLt; omega), zero_mul])
    rw [Matrix.mul_apply] at h1 ⊢
    rw [h2] at h1
    simp only [Matrix.submatrix_apply, hT]
    rw [h1]
    simp [Matrix.one_apply, Fin.castLE_inj]
  · have h1 := (hFS.cols (Fin.castLE hc c') ((split_gapBoard_mem_cols B).mpr hc')
      (Fin.castLE hc i))
    have h2 := hsum (fun a => B.physicalInverse (Fin.castLE hc i) a *
      physicalRawMatrix (w + 1) a (Fin.castLE hc c')) (fun a ha => by
        rw [gapBoard_physicalInverse_zero_block B c hbal (by
          change (i.val : ℕ) < c; exact i.isLt) ha, zero_mul])
    rw [Matrix.mul_apply] at h1 ⊢
    rw [h2] at h1
    simp only [Matrix.submatrix_apply, hT]
    rw [h1]
    simp [Matrix.one_apply, Fin.castLE_inj]

end SkewRestorationBash
