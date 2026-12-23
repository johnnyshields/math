/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.CommonCut

/-!
# The diagonal window block of an inverse across two square cuts

If the matched row and column positions split at the cuts \(L_1\le L_2\), the entries of the full
inverse between positions of the window \([L_1,L_2)\) are the entries of the inverse of the window
square.  This is the statement that a head window of a proper board is read off the complete
inverse.
-/

open scoped Matrix

namespace SkewRestorationBash

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

-- TODO-COPIED: private in `CommonCut`.
omit [Fintype ι] [DecidableEq ι] in
private theorem raw_matrix_reindexed_at_cut' (raw : ℤ → K) (hneg : ∀ s < 0, raw s = 0)
    (row col : ι → ℕ) (L : ℕ) (hcut : HasSquareCutBefore row col L) :
    let A := cutRawMatrix raw row col
    let e := cutFlagEquiv row L
    A.submatrix e e = Matrix.fromBlocks
      (A.toSquareBlockProp (fun i => row i < L)) 0
      (A.toBlock (fun i => ¬ row i < L) (fun i => row i < L))
      (A.toSquareBlockProp (fun i => ¬ row i < L)) := by
  dsimp only
  ext (i | i) (j | j)
  · rfl
  · have hj : L ≤ col j.val := (row_col_from_cut_iff hcut j.val).mp (not_lt.mp j.property)
    change raw ((row i.val : ℤ) - col j.val) = 0
    exact hneg _ (by have hi := i.property; omega)
  · rfl
  · rfl

/-- Entries of the inverse between positions at or after a square cut are those of the inverse of
the later square, which is itself invertible. -/
theorem inverse_after_cut_block (raw : ℤ → K) (hneg : ∀ s < 0, raw s = 0)
    (row col : ι → ℕ) (L : ℕ) (hcut : HasSquareCutBefore row col L)
    (hA : IsUnit (cutRawMatrix raw row col)) :
    IsUnit (cutRawMatrix raw (fun i : FromCut row L => row i.1)
      (fun i : FromCut row L => col i.1)) ∧
    ∀ i j : FromCut row L, (cutRawMatrix raw row col)⁻¹ i.1 j.1 =
      (cutRawMatrix raw (fun i : FromCut row L => row i.1)
        (fun i : FromCut row L => col i.1))⁻¹ i j := by
  have hfull := full_inverse_reindexed_at_cut raw hneg row col L hcut hA
  have hs := raw_matrix_reindexed_at_cut' raw hneg row col L hcut
  dsimp only at hfull hs
  have hu : IsUnit ((cutRawMatrix raw row col).submatrix (cutFlagEquiv row L)
      (cutFlagEquiv row L)) := (Matrix.isUnit_submatrix_equiv _ _).mpr hA
  rw [hs] at hu
  have hd := Matrix.isUnit_fromBlocks_zero₁₂.mp hu
  refine ⟨hd.2, fun i j => ?_⟩
  have h := congrFun (congrFun hfull (Sum.inr i)) (Sum.inr j)
  exact h

/-- Entries of the inverse between positions strictly before a square cut are those of the
inverse of the earlier square, which is itself invertible. -/
theorem inverse_before_cut_block (raw : ℤ → K) (hneg : ∀ s < 0, raw s = 0)
    (row col : ι → ℕ) (L : ℕ) (hcut : HasSquareCutBefore row col L)
    (hA : IsUnit (cutRawMatrix raw row col)) :
    IsUnit (cutRawMatrix raw (fun i : BeforeCut row L => row i.1)
      (fun i : BeforeCut row L => col i.1)) ∧
    ∀ i j : BeforeCut row L, (cutRawMatrix raw row col)⁻¹ i.1 j.1 =
      (cutRawMatrix raw (fun i : BeforeCut row L => row i.1)
        (fun i : BeforeCut row L => col i.1))⁻¹ i j := by
  have hfull := full_inverse_reindexed_at_cut raw hneg row col L hcut hA
  have hs := raw_matrix_reindexed_at_cut' raw hneg row col L hcut
  dsimp only at hfull hs
  have hu : IsUnit ((cutRawMatrix raw row col).submatrix (cutFlagEquiv row L)
      (cutFlagEquiv row L)) := (Matrix.isUnit_submatrix_equiv _ _).mpr hA
  rw [hs] at hu
  have hd := Matrix.isUnit_fromBlocks_zero₁₂.mp hu
  refine ⟨hd.1, fun i j => ?_⟩
  have h := congrFun (congrFun hfull (Sum.inl i)) (Sum.inl j)
  exact h

/-- The window of positions at or after `L₁` and strictly before `L₂`. -/
abbrev CutWindow (row : ι → ℕ) (L₁ L₂ : ℕ) :=
  {j : FromCut row L₁ // row j.1 < L₂}

/-- The entries of the inverse between window positions are those of the inverse of the window
square, across two square cuts. -/
theorem inverse_window_block (raw : ℤ → K) (hneg : ∀ s < 0, raw s = 0)
    (row col : ι → ℕ) (L₁ L₂ : ℕ) (h₁ : HasSquareCutBefore row col L₁)
    (h₂ : HasSquareCutBefore row col L₂) (hA : IsUnit (cutRawMatrix raw row col)) :
    IsUnit (cutRawMatrix raw (fun i : CutWindow row L₁ L₂ => row i.1.1)
      (fun i : CutWindow row L₁ L₂ => col i.1.1)) ∧
    ∀ i j : CutWindow row L₁ L₂, (cutRawMatrix raw row col)⁻¹ i.1.1 j.1.1 =
      (cutRawMatrix raw (fun i : CutWindow row L₁ L₂ => row i.1.1)
        (fun i : CutWindow row L₁ L₂ => col i.1.1))⁻¹ i j := by
  obtain ⟨hu1, he1⟩ := inverse_after_cut_block raw hneg row col L₁ h₁ hA
  have h₂' : HasSquareCutBefore (fun i : FromCut row L₁ => row i.1)
      (fun i : FromCut row L₁ => col i.1) L₂ := fun i => h₂ i.1
  obtain ⟨hu2, he2⟩ := inverse_before_cut_block raw hneg _ _ L₂ h₂' hu1
  exact ⟨hu2, fun i j => (he1 i.1 j.1).trans (he2 i j)⟩

end SkewRestorationBash
