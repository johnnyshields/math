/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonLiveWindowFlags
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailLinkDecomp
import SkewRestorationBash.CentralOccupiedGrid

/-!
# The extremes of the sorted window flags

In the increasing enumeration of the window flags the top row is last and the deleted column
(position zero) is first.
-/

namespace SkewRestorationBash

section Extremes

variable {s : Type*} [Fintype s] [DecidableEq s] {w m : ℕ}

theorem sorted_last_eq_top (σ : Fin (m + 1) ≃ s) (r : s ↪ Fin (w + 1)) (top : s)
    (htop : r top = Fin.last w) (hR : StrictMono fun j => (r (σ j)).val) :
    σ (Fin.last m) = top := by
  by_contra h
  have hne : σ.symm top ≠ Fin.last m := fun e => h (by rw [← e]; simp)
  have hlt : σ.symm top < Fin.last m := lt_of_le_of_ne (Fin.le_last _) hne
  have h1 := hR hlt
  simp only [Equiv.apply_symm_apply, htop] at h1
  have h2 := (r (σ (Fin.last m))).isLt
  have h3 : (Fin.last w).val = w := rfl
  omega

theorem sorted_zero_eq_bot (σ : Fin (m + 1) ≃ s) (c : s ↪ Fin (w + 1)) (bot : s)
    (hbot : c bot = 0) (hC : StrictMono fun j => (c (σ j)).val) : σ 0 = bot := by
  by_contra h
  have hne : σ.symm bot ≠ 0 := fun e => h (by rw [← e]; simp)
  have hlt : 0 < σ.symm bot := Fin.pos_iff_ne_zero.mpr hne
  have h1 := hC hlt
  simp only [Equiv.apply_symm_apply, hbot] at h1
  simp at h1

/-- The proper row index of the sorted diagram, as an element of the window rows minus the top. -/
noncomputable def rowIdx (σ : Fin (m + 1) ≃ s) (top : s) (hσ : σ (Fin.last m) = top)
    (hm : Fintype.card s = m + 1) : Fin m ≃ {i // i ≠ top} :=
  Equiv.ofBijective
    (fun i => ⟨σ (Fin.rev i.succ), fun h => by
      have := σ.injective (h.trans hσ.symm)
      have h2 : Fin.rev i.succ = Fin.last m := this
      have := congrArg Fin.val h2
      simp at this
      have := i.isLt
      omega⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h => by
        have h1 := σ.injective (congrArg Subtype.val h)
        exact Fin.succ_injective _ (Fin.rev_injective h1),
       by simp [Fintype.card_subtype_compl, hm]⟩)

/-- The proper column index of the sorted diagram, as an element of the window columns minus the
deleted column. -/
noncomputable def colIdx (σ : Fin (m + 1) ≃ s) (bot : s) (hσ : σ 0 = bot)
    (hm : Fintype.card s = m + 1) : Fin m ≃ {j // j ≠ bot} :=
  Equiv.ofBijective
    (fun j => ⟨σ (Fin.rev j.castSucc), fun h => by
      have := σ.injective (h.trans hσ.symm)
      have h2 : Fin.rev j.castSucc = 0 := this
      have := congrArg Fin.val h2
      simp at this
      omega⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h => by
        have h1 := σ.injective (congrArg Subtype.val h)
        exact Fin.castSucc_injective _ (Fin.rev_injective h1),
       by simp [Fintype.card_subtype_compl, hm]⟩)

end Extremes

section Identify

open SkewCoframeRigidity.Coframe (properMatrixOf topVecOf coframeVecOf coframeOf CohField colPos letterOf)
open SkewCofactorIndependence

variable {s : Type*} [Fintype s] [DecidableEq s] {w m : ℕ}

/-- The proper matrix of the window beta diagram is the minor of the window raw matrix. -/
theorem properMatrix_eq_minor (hm : Fintype.card s = m + 1) (σ : Fin (m + 1) ≃ s)
    (r c : s ↪ Fin (w + 1)) (top bot : s) (hσt : σ (Fin.last m) = top) (hσb : σ 0 = bot)
    (U : BetaDiagram (m + 1)) (hUr : ∀ i, U.row i = ((r (σ (Fin.rev i))).val : ℤ))
    (hUc : ∀ i, U.col i = ((c (σ (Fin.rev i))).val : ℤ)) :
    properMatrixOf physicalLetters U =
      (minorOf ((physicalRawMatrix (w + 1)).submatrix r c) top bot).submatrix
        (rowIdx σ top hσt hm) (colIdx σ bot hσb hm) := by
  ext i j
  simp only [properMatrixOf, Matrix.of_apply, Matrix.submatrix_apply, minorOf, hUr, hUc]
  rw [physical_raw_matrix_apply]
  rfl

/-- The top vector of the window beta diagram is the border column of the window raw matrix. -/
theorem topVec_eq_border (hm : Fintype.card s = m + 1) (σ : Fin (m + 1) ≃ s)
    (r c : s ↪ Fin (w + 1)) (top bot : s) (hσt : σ (Fin.last m) = top) (hσb : σ 0 = bot)
    (hbot : c bot = 0)
    (U : BetaDiagram (m + 1)) (hUr : ∀ i, U.row i = ((r (σ (Fin.rev i))).val : ℤ))
    (hUc : ∀ i, U.col i = ((c (σ (Fin.rev i))).val : ℤ)) :
    topVecOf physicalLetters U =
      fun i => (physicalRawMatrix (w + 1)).submatrix r c ((rowIdx σ top hσt hm i).1) bot := by
  funext i
  simp only [topVecOf, hUr, hUc, Matrix.submatrix_apply]
  rw [physical_raw_matrix_apply]
  have : (Fin.rev (Fin.last m) : Fin (m + 1)) = 0 := by simp
  rw [this, hσb, hbot]
  rfl

/-- The coframe vector of the window beta diagram is the pole column of the window. -/
theorem coframeVec_eq_pole (hm : Fintype.card s = m + 1) (σ : Fin (m + 1) ≃ s)
    (r c : s ↪ Fin (w + 1)) (top bot : s) (hσt : σ (Fin.last m) = top) (hσb : σ 0 = bot)
    (hbot : c bot = 0)
    (U : BetaDiagram (m + 1)) (hUr : ∀ i, U.row i = ((r (σ (Fin.rev i))).val : ℤ))
    (hUc : ∀ i, U.col i = ((c (σ (Fin.rev i))).val : ℤ))
    (V : Matrix s s CohField)
    (hAV : (physicalRawMatrix (w + 1)).submatrix r c * V = 1)
    (hVA : V * (physicalRawMatrix (w + 1)).submatrix r c = 1) (hcorner : V bot top ≠ 0)
    (j : Fin m) :
    coframeVecOf physicalLetters U j =
      poleCol top bot ((physicalRawMatrix (w + 1)).submatrix r c) (minorInverse V top bot)
        (colIdx σ bot hσb hm j).1 := by
  have hT := properMatrix_eq_minor hm σ r c top bot hσt hσb U hUr hUc
  have hb := topVec_eq_border hm σ r c top bot hσt hσb hbot U hUr hUc
  obtain ⟨hMN, -⟩ := minorOf_mul_minorInverse _ V hAV hVA top bot hcorner
  have hinv : (properMatrixOf physicalLetters U)⁻¹ =
      (minorInverse V top bot).submatrix (colIdx σ bot hσb hm) (rowIdx σ top hσt hm) := by
    rw [hT]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.submatrix_mul_equiv, hMN, Matrix.submatrix_one_equiv]
  have hj : (colIdx σ bot hσb hm j).1 ≠ bot := (colIdx σ bot hσb hm j).2
  simp only [coframeVecOf, hinv, hb, Pi.neg_apply, Matrix.mulVec, dotProduct,
    Matrix.submatrix_apply, poleCol, dif_pos hj]
  congr 1
  exact Equiv.sum_comp (rowIdx σ top hσt hm)
    (fun i' => minorInverse V top bot ⟨(colIdx σ bot hσb hm j).1, hj⟩ i' *
      ((physicalRawMatrix (w + 1)).submatrix r c) i'.1 bot)

/-- The coefficient column of the window coframe is the pushforward of the pole column. -/
theorem coframe_coeff_eq_pushforward (hm : Fintype.card s = m + 1) (σ : Fin (m + 1) ≃ s)
    (r c : s ↪ Fin (w + 1)) (top bot : s) (hσt : σ (Fin.last m) = top) (hσb : σ 0 = bot)
    (hbot : c bot = 0)
    (U : BetaDiagram (m + 1)) (hUr : ∀ i, U.row i = ((r (σ (Fin.rev i))).val : ℤ))
    (hUc : ∀ i, U.col i = ((c (σ (Fin.rev i))).val : ℤ))
    (V : Matrix s s CohField)
    (hAV : (physicalRawMatrix (w + 1)).submatrix r c * V = 1)
    (hVA : V * (physicalRawMatrix (w + 1)).submatrix r c = 1) (hcorner : V bot top ≠ 0)
    (k : Fin (w + 1)) :
    (coframeOf physicalLetters U).coeff k.val =
      ∑ j', if c j' = k then
        poleCol top bot ((physicalRawMatrix (w + 1)).submatrix r c) (minorInverse V top bot) j'
        else 0 := by
  classical
  have hcol : ∀ j : Fin m, colPos U j = (c (colIdx σ bot hσb hm j).1).val := by
    intro j
    have h1 : U.col (Fin.last m) = 0 := by
      rw [hUc]
      have : (Fin.rev (Fin.last m) : Fin (m + 1)) = 0 := by simp
      rw [this, hσb, hbot]; rfl
    simp only [colPos, h1, hUc, sub_zero]
    rfl
  simp only [coframeOf, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.finset_sum_coeff,
    Polynomial.coeff_C_mul_X_pow]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ bot]
  have hb : poleCol top bot ((physicalRawMatrix (w + 1)).submatrix r c) (minorInverse V top bot)
      bot = 1 := by simp [poleCol]
  rw [hb, hbot]
  have hsum : (∑ j : Fin m, if k.val = colPos U j then coframeVecOf physicalLetters U j else 0) =
      ∑ j' : {j // j ≠ bot}, if c j'.1 = k then
        poleCol top bot ((physicalRawMatrix (w + 1)).submatrix r c) (minorInverse V top bot) j'.1
        else 0 := by
    rw [← Equiv.sum_comp (colIdx σ bot hσb hm)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coframeVec_eq_pole hm σ r c top bot hσt hσb hbot U hUr hUc V hAV hVA hcorner j, hcol j]
    by_cases h : c (colIdx σ bot hσb hm j).1 = k
    · rw [if_pos h, if_pos (by rw [← h])]
    · rw [if_neg h, if_neg (fun e => h (Fin.ext e.symm))]
  rw [hsum]
  have h0 : (if k.val = 0 then (1 : CohField) else 0) =
      if (0 : Fin (w + 1)) = k then 1 else 0 := by
    by_cases h : (0 : Fin (w + 1)) = k
    · rw [if_pos h, if_pos (by rw [← h]; rfl)]
    · rw [if_neg h, if_neg (fun e => h (Fin.ext e.symm))]
  rw [h0]

/-- The physical coframe over the physical coframe field, mapped to the derivative field, is the
coframe of the physical letters. -/
theorem physicalCoframe_map_positive {m : ℕ} (U : BetaDiagram (m + 1)) :
    coframeOf physicalLetters U =
      (SkewAreaInduction.physicalCoframe U).map positiveRawEmbedding := by
  rw [SkewAreaInduction.physicalCoframe, ← SkewCoframeRigidity.UnitCase.coframeOf_map]
  exact congrArg (fun h => coframeOf h U) (funext positive_map_letter).symm

/-- The coefficient column of the physical coframe of the window beta diagram, mapped to the
derivative field, is the pushforward of the pole column. -/
theorem physicalCoframe_coeff_pushforward (hm : Fintype.card s = m + 1) (σ : Fin (m + 1) ≃ s)
    (r c : s ↪ Fin (w + 1)) (top bot : s) (hσt : σ (Fin.last m) = top) (hσb : σ 0 = bot)
    (hbot : c bot = 0)
    (U : BetaDiagram (m + 1)) (hUr : ∀ i, U.row i = ((r (σ (Fin.rev i))).val : ℤ))
    (hUc : ∀ i, U.col i = ((c (σ (Fin.rev i))).val : ℤ))
    (V : Matrix s s CohField)
    (hAV : (physicalRawMatrix (w + 1)).submatrix r c * V = 1)
    (hVA : V * (physicalRawMatrix (w + 1)).submatrix r c = 1) (hcorner : V bot top ≠ 0)
    (k : Fin (w + 1)) :
    positiveRawEmbedding ((SkewAreaInduction.physicalCoframe U).coeff k.val) =
      ∑ j', if c j' = k then
        poleCol top bot ((physicalRawMatrix (w + 1)).submatrix r c) (minorInverse V top bot) j'
        else 0 := by
  rw [← coframe_coeff_eq_pushforward hm σ r c top bot hσt hσb hbot U hUr hUc V hAV hVA hcorner k,
    physicalCoframe_map_positive, Polynomial.coeff_map]

end Identify

end SkewRestorationBash
