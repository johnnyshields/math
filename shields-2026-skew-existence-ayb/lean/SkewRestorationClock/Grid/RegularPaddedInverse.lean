/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationClock/Grid/RegularPaddedInverse.lean (cited tensor)
import SkewRestorationClock.Grid.PaddedMinor
import SkewRestorationClock.Grid.SmallSeries
import SkewRestorationClock.Windows.BordersMinor

/-!
# Regularity of a padded inverse away from its selected determinant
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon PowerSeries MvPolynomial

/-- If every entry of `L` is regular at `f`, so is every coefficient of `U = 1 - L H`. -/
theorem locSeries_unitU_of_entries {f : Lambda} (hf : Prime f) {m : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} (hL : ∀ x y, FLoc f (L x y)) :
    LocSeries f m (unitU m L jtSeries) := by
  intro d hd
  have hH : ∀ i : ℕ, FLoc f (coeff i jtSeries) := fun i => by
    simpa [jtSeries, coeff_mk] using FLoc.algebraMap' hf (hh (i : ℤ))
  unfold unitU
  rw [map_sub, coeff_ofVec_of_lt _ (by omega : d < m + 1)]
  refine FLoc.add hf (by by_cases h : d = 0 <;> simp [PowerSeries.coeff_one, h, FLoc.one hf, FLoc.zero hf])
    (FLoc.neg ?_)
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_induction _ (FLoc f) (fun a b ha hb => FLoc.add hf ha hb) (FLoc.zero hf)
    (fun i _ => FLoc.mul hf (hL _ _) (hH _))

/-- **The entries of a padded inverse are regular at `f` when the sorted minor of its selection is
prime to `f`.** -/
theorem entries_floc_of_padded {f : Lambda} (hf : Prime f) {m : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (hne : bd toep (valSet I) (valSet C) ∉ Ideal.span {f}) :
    ∀ x y, FLoc f (L x y) := by
  classical
  intro x y
  have hcard : Fintype.card C = Fintype.card I := by simp [padded_card_eq hL]
  let e : C ≃ I := Fintype.equivOfCardEq hcard
  obtain ⟨σ, hσ⟩ := bd_eq_sign_mul_det toep (valSet I) (valSet C)
    (fun c : C => ((e c : I) : Fin (m + 1)).val) (fun c : C => ((c : Fin (m + 1)) : ℕ))
    (fun a b h => e.injective (Subtype.ext (Fin.ext h))) (fun a b h => Subtype.ext (Fin.ext h))
    (fun c => by rw [mem_valSet]; exact ⟨((e c : I) : Fin (m + 1)).2, (e c).2⟩)
    (fun c => by rw [mem_valSet]; exact ⟨(c : Fin (m + 1)).2, c.2⟩)
    (by rw [card_valSet, ← padded_card_eq hL, Fintype.card_coe])
    (by rw [card_valSet, Fintype.card_coe])
  set A : Matrix C C Lambda :=
    Matrix.of fun (i j : C) => toep (((e i : I) : Fin (m + 1)) : ℕ) ((j : Fin (m + 1)) : ℕ) with hA
  have hdet : A.det ∉ Ideal.span {f} := by
    intro h
    apply hne
    rw [hσ]
    exact Ideal.mul_mem_left _ _ h
  have hmap : squareOf (mulMat m jtSeries) e = A.map (algebraMap Lambda LambdaField) := by
    ext i j
    simp only [squareOf, Matrix.of_apply, Matrix.map_apply, mulMat_jt_apply, hA, toep]
  have hinv : squareInv L e = (A.map (algebraMap Lambda LambdaField))⁻¹ := by
    rw [← hmap]
    have h1 := hL.squareInv_mul e
    have hunit : IsUnit (squareOf (mulMat m jtSeries) e).det := by
      rw [isUnit_iff_ne_zero]; exact det_square_ne_zero hL e
    exact Matrix.inv_eq_left_inv h1 |>.symm
  by_cases hx : x ∈ C
  · by_cases hy : y ∈ I
    · have := fLoc_inv (f := f) A hdet ⟨x, hx⟩ (e.symm ⟨y, hy⟩)
      rw [← hinv] at this
      simpa [squareInv] using this
    · rw [hL.col_eq_zero x y hy]; exact FLoc.zero hf
  · rw [hL.row_eq_zero x hx y]; exact FLoc.zero hf

end SkewRestorationClock.Grid
