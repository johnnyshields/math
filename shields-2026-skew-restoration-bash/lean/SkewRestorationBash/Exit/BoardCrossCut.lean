/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.CommonCut
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWCut
import SkewRestorationBash.Exit.RibbonOrdinaryAsymMinorBoard
import SkewRestorationBash.Exit.LiveMinorCorner

/-!
# The inverse of a board with a square cut vanishes across the cut

For a board `(r, c, V)` of the physical raw matrix, with `V` a left inverse of the submatrix and
equally many rows and columns, equally many row positions and column positions before `L` force
`V j i = 0` whenever the column position of `j` is before `L` and the row position of `i` is not.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField letterOf)

/-- **A square cut of a board splits its inverse.** -/
theorem board_inverse_cross_cut {d : ℕ} {I C : Type} [Fintype I] [DecidableEq I] [Fintype C]
    [DecidableEq C] (r : I ↪ Fin d) (c : C ↪ Fin d) (V : Matrix C I CohField)
    (hVA : V * (physicalRawMatrix d).submatrix r c = 1) (L : ℕ)
    (hIC : Fintype.card I = Fintype.card C)
    (hcnt : Fintype.card {i : I // (r i).val < L} = Fintype.card {j : C // (c j).val < L})
    (j : C) (i : I) (hj : (c j).val < L) (hi : L ≤ (r i).val) : V j i = 0 := by
  classical
  have hcnt' : Fintype.card {i : I // ¬ (r i).val < L} =
      Fintype.card {j : C // ¬ (c j).val < L} := by
    have h1 := Fintype.card_subtype_compl (fun i : I => (r i).val < L)
    have h2 := Fintype.card_subtype_compl (fun j : C => (c j).val < L)
    omega
  let e1 : {i : I // (r i).val < L} ≃ {j : C // (c j).val < L} := Fintype.equivOfCardEq hcnt
  let e2 : {i : I // ¬ (r i).val < L} ≃ {j : C // ¬ (c j).val < L} := Fintype.equivOfCardEq hcnt'
  let τ : I ≃ C := (Equiv.sumCompl (fun i : I => (r i).val < L)).symm.trans
    ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (fun j : C => (c j).val < L)))
  have hτ : ∀ i, (r i).val < L ↔ (c (τ i)).val < L := by
    intro i
    by_cases h : (r i).val < L
    · have : τ i = (e1 ⟨i, h⟩).1 := by
        change (Equiv.sumCompl (fun j : C => (c j).val < L))
          (Equiv.sumCongr e1 e2 ((Equiv.sumCompl (fun i : I => (r i).val < L)).symm i)) = _
        rw [Equiv.sumCompl_symm_apply_of_pos (p := fun i : I => (r i).val < L) h]
        rfl
      rw [this]
      exact ⟨fun _ => (e1 ⟨i, h⟩).2, fun _ => h⟩
    · have : τ i = (e2 ⟨i, h⟩).1 := by
        change (Equiv.sumCompl (fun j : C => (c j).val < L))
          (Equiv.sumCongr e1 e2 ((Equiv.sumCompl (fun i : I => (r i).val < L)).symm i)) = _
        rw [Equiv.sumCompl_symm_apply_of_neg (p := fun i : I => (r i).val < L) h]
        rfl
      rw [this]
      exact ⟨fun h' => absurd h' h, fun h' => absurd h' (e2 ⟨i, h⟩).2⟩
  let R : I → ℕ := fun i => (r i).val
  let C' : I → ℕ := fun i => (c (τ i)).val
  let A := cutRawMatrix (letterOf physicalLetters) R C'
  have hA : A = ((physicalRawMatrix d).submatrix r c).submatrix id τ := by
    ext i j
    exact (physical_raw_matrix_apply (r i) (c (τ j))).symm
  have hV : V.submatrix τ id * A = 1 := by
    rw [hA]
    have h := Matrix.submatrix_mul_equiv V ((physicalRawMatrix d).submatrix r c) τ
      (Equiv.refl I) τ
    refine h.trans ?_
    rw [hVA]
    exact Matrix.submatrix_one_equiv τ
  have hunit : IsUnit A :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse hV)
  have hB : A⁻¹ = V.submatrix τ id := Matrix.inv_eq_left_inv hV
  have hcut : HasSquareCutBefore R C' L := hτ
  have hsplit := full_inverse_reindexed_at_cut (letterOf physicalLetters)
    (fun _ h => SkewCoframeRigidity.Coframe.letterOf_of_neg physicalLetters h) R C' L hcut hunit
  let i₀ : BeforeCut R L := ⟨τ.symm j, by
    have := (hτ (τ.symm j)).mpr (by simpa using hj)
    exact this⟩
  let j₀ : FromCut R L := ⟨i, not_lt.mpr hi⟩
  have hz := congrFun (congrFun hsplit (Sum.inl i₀)) (Sum.inr j₀)
  change A⁻¹ (τ.symm j) i = 0 at hz
  rw [hB] at hz
  simpa using hz


/-- The number of positions at most `k` of an injective position function is the corresponding
finset count. -/
theorem card_positions_le {d : ℕ} {I : Type} [Fintype I] [DecidableEq I] (f : I ↪ Fin d) (k : ℕ) :
    Fintype.card {i : I // (f i).val < k + 1} =
      ((Finset.univ.image fun i => ((f i).val : ℤ)).filter (· ≤ (k : ℤ))).card := by
  classical
  have hinj : Function.Injective fun i => ((f i).val : ℤ) := fun a b h => by
    have h' : ((f a).val : ℤ) = ((f b).val : ℤ) := h
    exact f.injective (Fin.ext (Nat.cast_injective h'))
  rw [Finset.filter_image, Finset.card_image_of_injective _ hinj, Fintype.card_subtype]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- **The corner of the minor's inverse vanishes at a square cut.**  The minor deletes row `t` and
column `bot` of the live board.  If its prefix height is zero at `k` (`k < w`), then the entry of
the minor inverse at a column of position at most `k` and a row of position `w` is zero. -/
theorem minor_corner_zero_of_cut {w : ℕ} {s : Type} [Fintype s] [DecidableEq s]
    (r c : s ↪ Fin (w + 1)) (V : Matrix s s CohField)
    (iAB : (physicalRawMatrix (w + 1)).submatrix r c * V = 1)
    (iBA : V * (physicalRawMatrix (w + 1)).submatrix r c = 1) (t bot : s) (hne : V bot t ≠ 0)
    (k : ℕ) (hk : k < w)
    (hheight : SkewRibbonPeriod.height
      ((Finset.univ.image fun i => ((r i).val : ℤ)).erase ((r t).val : ℤ))
      ((Finset.univ.image fun i => ((c i).val : ℤ)).erase ((c bot).val : ℤ)) (k : ℤ) = 0) :
    ∀ (top : {i // i ≠ t}) (bt : {j // j ≠ bot}),
      (rowsWithout r t) top = Fin.last w → (colsWithout c bot) bt = 0 →
        minorInverse V t bot bt top = 0 := by
  classical
  intro top bt htop hbt
  have hmin := (inverse_minor_eq_schur ((physicalRawMatrix (w + 1)).submatrix r c) V iAB iBA
    t bot hne).2
  have himg : ∀ (f : s ↪ Fin (w + 1)) (x : s),
      Finset.univ.image (fun i : {i // i ≠ x} => (((f i.1).val : ℕ) : ℤ)) =
        (Finset.univ.image fun i => (((f i).val : ℕ) : ℤ)).erase (((f x).val : ℕ) : ℤ) := by
    intro f x
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      refine ⟨fun h => hi ?_, i, rfl⟩
      exact f.injective (Fin.ext (by exact_mod_cast h))
    · rintro ⟨hz, i, rfl⟩
      exact ⟨⟨i, fun h => hz (by rw [h])⟩, rfl⟩
  have hcnt : Fintype.card {i : {i // i ≠ t} // ((rowsWithout r t) i).val < k + 1} =
      Fintype.card {j : {j // j ≠ bot} // ((colsWithout c bot) j).val < k + 1} := by
    rw [card_positions_le (rowsWithout r t) k, card_positions_le (colsWithout c bot) k]
    have h1 : (Finset.univ.image fun i : {i // i ≠ t} => (((rowsWithout r t) i).val : ℤ)) =
        (Finset.univ.image fun i => (((r i).val : ℕ) : ℤ)).erase (((r t).val : ℕ) : ℤ) :=
      himg r t
    have h2 : (Finset.univ.image fun i : {i // i ≠ bot} => (((colsWithout c bot) i).val : ℤ)) =
        (Finset.univ.image fun i => (((c i).val : ℕ) : ℤ)).erase (((c bot).val : ℕ) : ℤ) :=
      himg c bot
    rw [h1, h2]
    unfold SkewRibbonPeriod.height at hheight
    omega
  refine board_inverse_cross_cut (rowsWithout r t) (colsWithout c bot) (minorInverse V t bot)
    ?_ (k + 1) (by simp [Fintype.card_subtype_compl]) hcnt bt top ?_ ?_
  · exact hmin
  · have : (colsWithout c bot bt).val = 0 := by rw [hbt]; rfl
    omega
  · have : (rowsWithout r t top).val = w := by rw [htop]; rfl
    omega

end SkewRestorationBash
