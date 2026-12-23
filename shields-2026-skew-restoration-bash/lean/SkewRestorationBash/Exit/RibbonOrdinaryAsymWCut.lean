/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: proof of `proper_embedding_positions`, `proper_inverse_cross_cut` and
-- `embedded_cut_zero` in `EmptyRibbonCuts.lean`, where they are private.
import SkewRestorationBash.EmptyRibbonCuts
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWindowCorner

/-!
# Cuts of the whole negative inverse

The embedded negative inverse of the whole proper matrix vanishes across every physical square
cut, and the window corner of the actual normalized inverse is its raw corner.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner
open SkewCoframeRigidity.Coframe (rowPos colPos rowPos_cast colPos_cast CohField)
open SkewAreaInduction (profileBetaDiagram)

variable {n : ℕ}
local notation "Mat" => Matrix (Fin (n + 1)) (Fin (n + 1)) CohField

def AsymNEZero (A : Mat) (L : ℕ) : Prop :=
  ∀ i j, i.val < L → L ≤ j.val → A i j = 0

theorem asym_proper_embedding_positions (S : Diagram)
    (hN : (cellProfile S).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    let P := (cellProfile S).2
    let B := profileBetaDiagram P
    (∀ i, (wholeProperRows P hN i).val = rowPos B i) ∧
      ∀ i, (wholeProperCols P hN i).val = colPos B i := by
  intro P B
  constructor
  · intro i
    have h := rowPos_cast B i
    change (rowPos B i : ℤ) = wholeProperRowFlags P i - P.zeta (Fin.last _) at h
    rw [P.zeta_last, sub_zero] at h
    exact_mod_cast (whole_proper_row_int P hN i).trans h.symm
  · intro i
    have h := colPos_cast B i
    change (colPos B i : ℤ) = wholeProperColFlags P i - P.zeta (Fin.last _) at h
    rw [P.zeta_last, sub_zero] at h
    exact_mod_cast (whole_proper_col_int P hN i).trans h.symm

theorem asym_proper_inverse_cross_cut (S : Diagram)
    (hN : (cellProfile S).2.xi 0 = ((n + 1 : ℕ) : ℤ)) {L : ℕ}
    (hc : HasPhysicalSquareCutBefore S L)
    (i j : Fin (cellProfile S).1)
    (hi : (wholeProperCols (cellProfile S).2 hN i).val < L)
    (hj : L ≤ (wholeProperRows (cellProfile S).2 hN j).val) :
    wholeProperInverse (cellProfile S).2 i j = 0 := by
  let P := (cellProfile S).2
  let rows := wholeProperRows P hN
  let cols := wholeProperCols P hN
  let R := fun i => (rows i).val
  let C := fun i => (cols i).val
  let raw := SkewCoframeRigidity.Coframe.letterOf physicalLetters
  let A := cutRawMatrix raw R C
  have hA : A = (physicalRawMatrix (n + 1)).submatrix rows cols := by
    ext i j
    exact (physical_raw_matrix_apply (rows i) (cols j)).symm
  have hInv := (whole_proper_inverse_laws P hN).2
  change wholeProperInverse P * (physicalRawMatrix (n + 1)).submatrix rows cols = 1 at hInv
  rw [← hA] at hInv
  have hB : A⁻¹ = wholeProperInverse P := Matrix.inv_eq_left_inv hInv
  have hunit : IsUnit A :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse hInv)
  have hcut : HasSquareCutBefore R C L := by
    intro i
    obtain ⟨hr, hcols⟩ := asym_proper_embedding_positions S hN
    change (rows i).val < L ↔ (cols i).val < L
    rw [hr i, hcols i]
    exact hc i
  have hsplit := full_inverse_reindexed_at_cut raw
    (fun _ h => SkewCoframeRigidity.Coframe.letterOf_of_neg physicalLetters h) R C L hcut hunit
  let i₀ : BeforeCut R L := ⟨i, (hcut i).mpr hi⟩
  let j₀ : FromCut R L := ⟨j, not_lt.mpr hj⟩
  have hz := congrFun (congrFun hsplit (Sum.inl i₀)) (Sum.inr j₀)
  change A⁻¹ i j = 0 at hz
  rwa [hB] at hz

theorem asym_embedded_cut_zero {r : ℕ} (rows cols : Fin r ↪ Fin (n + 1))
    (B : Matrix (Fin r) (Fin r) CohField) (L : ℕ)
    (hb : ∀ i j, (cols i).val < L → L ≤ (rows j).val → B i j = 0) :
    AsymNEZero (embeddedNegativeInverse rows cols B) L := by
  intro x y hx hy
  change (-(((1 : Mat).submatrix cols id).transpose * B *
    (1 : Mat).submatrix rows id)) x y = 0
  rw [Matrix.neg_apply, Matrix.transpose_submatrix, Matrix.transpose_one, Matrix.mul_assoc]
  suffices hz : (((1 : Mat).submatrix id cols) * (B * (1 : Mat).submatrix rows id)) x y = 0 by
    rw [hz, neg_zero]
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : x = cols i
  · suffices hs : (B * (1 : Mat).submatrix rows id) i y = 0 by rw [hs, mul_zero]
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : rows j = y
    · rw [hb i j (by rwa [← hi]) (by rwa [hj]), zero_mul]
    · rw [Matrix.submatrix_apply, id_eq, Matrix.one_apply_ne hj, mul_zero]
  · rw [Matrix.submatrix_apply, id_eq, Matrix.one_apply_ne hi, zero_mul]


/-- The embedded negative inverse of the whole proper matrix vanishes across a physical cut. -/
theorem wholeW_cut (S : Diagram) (hN : (cellProfile S).2.xi 0 = ((n + 1 : ℕ) : ℤ)) {L : ℕ}
    (hcut : HasPhysicalSquareCutBefore S L) :
    ordinarySeatCut (embeddedNegativeInverse (wholeProperRows (cellProfile S).2 hN)
      (wholeProperCols (cellProfile S).2 hN) (wholeProperInverse (cellProfile S).2)) L :=
  asym_embedded_cut_zero _ _ _ L (fun i j hi hj => asym_proper_inverse_cross_cut S hN hcut i j hi hj)

/-- The corner of an interior window of the actual normalized inverse is the corner of the
embedded negative inverse of the whole proper matrix. -/
theorem emptyQ_window_corner (S : Diagram) (hN : (cellProfile S).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    {a w : ℕ} (h : a + (w + 1) ≤ n + 1) (hl : HasPhysicalSquareCutBefore S a)
    (hr : HasPhysicalSquareCutBefore S (a + (w + 1))) :
    emptyRibbonPhysicalQ S hN (strideWindow h 0) (strideWindow h (Fin.last w)) =
      embeddedNegativeInverse (wholeProperRows (cellProfile S).2 hN)
        (wholeProperCols (cellProfile S).2 hN) (wholeProperInverse (cellProfile S).2)
        (strideWindow h 0) (strideWindow h (Fin.last w)) := by
  unfold emptyRibbonPhysicalQ
  exact normalized_window_corner _ h _ _ (wholeW_cut S hN hl) (wholeW_cut S hN hr)

end SkewRestorationBash
