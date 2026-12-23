-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/TwoCopyActualNorm.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/TwoCopyActualNorm.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/TwoCopyActualNorm.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.TwoCopyNorm
import SkewRibbonRecognition.Cofaces.OrdinaryMarkTopZ
import SkewRibbonRecognition.Cofaces.OrdinaryMarkStarZ

/-!
# The actual coframes of `Z` with their normalizers

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`: the statement of
`ordinary_twoCopy_coframes`, together with `(v₀)_o · g_t = 1` and `(w₀)_τ · g_t^* = 1`, where `g_t`
and `g_t^*` are the coordinates of `Z` at its column `t` and of its half-turn at the column `v - s`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewCofactorIndependence
  SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap Matrix

variable {μ : MarkedInner} {s t : ℤ}

section Assembly

open Endpoints

variable (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) (hph : μ.IsPhases s t)
include hμ hW hca hph

theorem ordinary_twoCopy_coframes_norm :
    ∃ (er ec : OrdIdx μ ≃ Fin ((cellProfile (twoCopy μ)).1 + 1)),
      (∀ x, (cellProfile (twoCopy μ)).2.xi (er x) = tcRow μ s x) ∧
      (∀ x, (cellProfile (twoCopy μ)).2.zeta (ec x) = tcCol μ t x) ∧
      (fullMatrixOf fracLetters (betaDiagramOf (cellProfile (twoCopy μ)).2)).submatrix er ec =
        bordered (twoCopyBlocks (fromBlocks (valA fracLetters (tcRow μ s) (tcCol μ t)) 0
            (valX fracLetters (tcRow μ s) (tcCol μ t)) (valB fracLetters (tcRow μ s) (tcCol μ t)))
          (valD₁ fracLetters (tcRow μ s) (tcCol μ t)) (valE₂ fracLetters (tcRow μ s) (tcCol μ t))
          (valE₁ fracLetters (tcRow μ s) (tcCol μ t)) (valK₀ fracLetters (tcRow μ s) (tcCol μ t)))
          (valb fracLetters (tcRow μ s) (tcCol μ t)) (valc fracLetters (tcRow μ s) (tcCol μ t))
          (vald fracLetters (tcRow μ s) (tcCol μ t)) ∧
      IsUnit (valA fracLetters (tcRow μ s) (tcCol μ t)).det ∧
      IsUnit (valB fracLetters (tcRow μ s) (tcCol μ t)).det ∧
      IsUnit (valK₀ fracLetters (tcRow μ s) (tcCol μ t)).det ∧
      ∃ o τ : OrdIdx μ, tcCol μ t o = 0 ∧ tcRow μ s τ = 2 * μ.period + μ.width ∧
        (o = portIdx ∨ ∃ a, o = firstIdx (Sum.inl a)) ∧ (τ = portIdx ∨ ∃ e, τ = finalIdx e) ∧
        borderRight (twoCopyBlocks (fromBlocks (valA fracLetters (tcRow μ s) (tcCol μ t)) 0
            (valX fracLetters (tcRow μ s) (tcCol μ t)) (valB fracLetters (tcRow μ s) (tcCol μ t)))
          (valD₁ fracLetters (tcRow μ s) (tcCol μ t)) (valE₂ fracLetters (tcRow μ s) (tcCol μ t))
          (valE₁ fracLetters (tcRow μ s) (tcCol μ t)) (valK₀ fracLetters (tcRow μ s) (tcCol μ t)))
          (valb fracLetters (tcRow μ s) (tcCol μ t)) o ≠ 0 ∧
        borderLeft (twoCopyBlocks (fromBlocks (valA fracLetters (tcRow μ s) (tcCol μ t)) 0
            (valX fracLetters (tcRow μ s) (tcCol μ t)) (valB fracLetters (tcRow μ s) (tcCol μ t)))
          (valD₁ fracLetters (tcRow μ s) (tcCol μ t)) (valE₂ fracLetters (tcRow μ s) (tcCol μ t))
          (valE₁ fracLetters (tcRow μ s) (tcCol μ t)) (valK₀ fracLetters (tcRow μ s) (tcCol μ t)))
          (valc fracLetters (tcRow μ s) (tcCol μ t)) τ ≠ 0 ∧
        (∀ (j : Fin (cellProfile (twoCopy μ)).1) x, ec (Sum.inl (Sum.inl x)) = j.castSucc →
          coframeVecOf fracLetters (betaDiagramOf (cellProfile (twoCopy μ)).2) j =
            borderRight (twoCopyBlocks (fromBlocks (valA fracLetters (tcRow μ s) (tcCol μ t)) 0
                (valX fracLetters (tcRow μ s) (tcCol μ t))
                (valB fracLetters (tcRow μ s) (tcCol μ t)))
              (valD₁ fracLetters (tcRow μ s) (tcCol μ t))
              (valE₂ fracLetters (tcRow μ s) (tcCol μ t))
              (valE₁ fracLetters (tcRow μ s) (tcCol μ t))
              (valK₀ fracLetters (tcRow μ s) (tcCol μ t)))
              (valb fracLetters (tcRow μ s) (tcCol μ t)) (Sum.inl (Sum.inl x)) /
            borderRight (twoCopyBlocks (fromBlocks (valA fracLetters (tcRow μ s) (tcCol μ t)) 0
                (valX fracLetters (tcRow μ s) (tcCol μ t))
                (valB fracLetters (tcRow μ s) (tcCol μ t)))
              (valD₁ fracLetters (tcRow μ s) (tcCol μ t))
              (valE₂ fracLetters (tcRow μ s) (tcCol μ t))
              (valE₁ fracLetters (tcRow μ s) (tcCol μ t))
              (valK₀ fracLetters (tcRow μ s) (tcCol μ t)))
              (valb fracLetters (tcRow μ s) (tcCol μ t)) o) ∧
        (∀ (i : Fin (cellProfile (twoCopy μ)).1) (y : OrdIdx μ), er y = i.succ →
          (∀ a, y ≠ firstIdx (Sum.inl a)) →
          leftVecOf fracLetters (betaDiagramOf (cellProfile (twoCopy μ)).2) i =
            borderLeft (twoCopyBlocks (fromBlocks (valA fracLetters (tcRow μ s) (tcCol μ t)) 0
                (valX fracLetters (tcRow μ s) (tcCol μ t))
                (valB fracLetters (tcRow μ s) (tcCol μ t)))
              (valD₁ fracLetters (tcRow μ s) (tcCol μ t))
              (valE₂ fracLetters (tcRow μ s) (tcCol μ t))
              (valE₁ fracLetters (tcRow μ s) (tcCol μ t))
              (valK₀ fracLetters (tcRow μ s) (tcCol μ t)))
              (valc fracLetters (tcRow μ s) (tcCol μ t)) y /
            borderLeft (twoCopyBlocks (fromBlocks (valA fracLetters (tcRow μ s) (tcCol μ t)) 0
                (valX fracLetters (tcRow μ s) (tcCol μ t))
                (valB fracLetters (tcRow μ s) (tcCol μ t)))
              (valD₁ fracLetters (tcRow μ s) (tcCol μ t))
              (valE₂ fracLetters (tcRow μ s) (tcCol μ t))
              (valE₁ fracLetters (tcRow μ s) (tcCol μ t))
              (valK₀ fracLetters (tcRow μ s) (tcCol μ t)))
              (valc fracLetters (tcRow μ s) (tcCol μ t)) τ) ∧
      (borderRight (twoCopyBlocks (fromBlocks (valA fracLetters (tcRow μ s) (tcCol μ t)) 0
          (valX fracLetters (tcRow μ s) (tcCol μ t)) (valB fracLetters (tcRow μ s) (tcCol μ t)))
          (valD₁ fracLetters (tcRow μ s) (tcCol μ t)) (valE₂ fracLetters (tcRow μ s) (tcCol μ t))
          (valE₁ fracLetters (tcRow μ s) (tcCol μ t)) (valK₀ fracLetters (tcRow μ s) (tcCol μ t)))
          (valb fracLetters (tcRow μ s) (tcCol μ t)) o * mixedGt (twoCopy μ) t = 1 ∧
        borderLeft (twoCopyBlocks (fromBlocks (valA fracLetters (tcRow μ s) (tcCol μ t)) 0
          (valX fracLetters (tcRow μ s) (tcCol μ t)) (valB fracLetters (tcRow μ s) (tcCol μ t)))
          (valD₁ fracLetters (tcRow μ s) (tcCol μ t)) (valE₂ fracLetters (tcRow μ s) (tcCol μ t))
          (valE₁ fracLetters (tcRow μ s) (tcCol μ t)) (valK₀ fracLetters (tcRow μ s) (tcCol μ t)))
          (valc fracLetters (tcRow μ s) (tcCol μ t)) τ *
          mixedGt (SkewGluing.rotate (twoCopy μ)) (μ.widthZ - s) = 1) := by
  set P := (cellProfile (twoCopy μ)).2 with hPdef
  set D := betaDiagramOf P with hDdef
  set ρ := tcRow μ s
  set κ := tcCol μ t
  have hZ := isConnectedSkew_twoCopy hμ
  have hNZ := span_twoCopy hμ
  have hN : (span (twoCopy μ) : ℤ) = P.xi 0 := span_eq_xi_zero hZ
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, -, -, -, -, -, -, -, hYt, -⟩ := ordWords hμ hW hca hph
  obtain ⟨hp, hm, hcp, hcm⟩ := ordLists_bounds hμ hW hca hph
  have hCp := card_ordCp hμ hW hca hph
  -- the reindexings
  obtain ⟨er, her⟩ := exists_equiv_of_values ρ P.xi (tcRow_injective hμ hW hca hph)
    P.xi_strictAnti.injective fun v => by
      rw [tcRow_range hμ hW hca hph, Endpoints.mem_betaX_iff]
  obtain ⟨ec, hec⟩ := exists_equiv_of_values κ P.zeta (tcCol_injective hμ hW hca hph)
    P.zeta_strictAnti.injective fun v => by
      rw [tcCol_range hμ hW hca hph, Endpoints.mem_betaY_iff]
  have hsub : (fullMatrixOf fracLetters D).submatrix er ec = valMatrix fracLetters ρ κ := by
    ext x y
    simp only [Matrix.submatrix_apply, fullMatrixOf, valMatrix, Matrix.of_apply, hDdef,
      betaDiagramOf, her, hec]
  have h0 : ∀ i j, ρ (firstIdx (Sum.inl i)) < κ (firstIdx (Sum.inr j)) := fun i j => by
    have := (hp i).2.1; have := (hcm j).1
    simp only [ρ, κ, tcRow, tcCol, firstIdx, Sum.elim_inl, Sum.elim_inr]; omega
  have hbord := valMatrix_eq_bordered fracLetters ρ κ μ.period
    (fun i => by rcases i with i | i <;> rfl) (fun i => by rcases i with i | i <;> rfl)
    (fun i j => by
      rcases i with i | i <;> rcases j with j | j <;>
        simp only [ρ, κ, tcRow, tcCol, firstIdx, secondIdx, Sum.elim_inl, Sum.elim_inr]
      · have := (hp i).2.1; have := (hcp j).1; omega
      · have := (hp i).2.1; have := (hcm j).1; omega
      · have := (hm i).2; have := (hcp j).1; omega
      · have := (hm i).2; have := (hcm j).1; omega)
    (fun x e => by
      have := (hcp e).1
      rcases x with (x | x) | (x | x) <;>
        simp only [ρ, κ, tcRow, tcCol, finalIdx, Sum.elim_inl, Sum.elim_inr]
      · have := (hp x).2.1; omega
      · have := (hm x).2; omega
      · have := (hp x).2.1; omega
      · have := (hm x).2; omega)
  rw [valD₀_eq_fromBlocks fracLetters ρ κ h0] at hbord
  rw [hbord] at hsub
  obtain ⟨uA, uB, uK⟩ := ordBlocks_isUnit hμ hW hca hph
  have u₀ : IsUnit (fromBlocks (valA fracLetters ρ κ) 0 (valX fracLetters ρ κ)
      (valB fracLetters ρ κ)).det := by
    rw [det_fromBlocks_zero₁₂]; exact uA.mul uB
  have hF : IsUnit (fullMatrixOf fracLetters D).det := by
    refine isUnit_iff_ne_zero.mpr ?_
    change schurOf fracLetters D ≠ 0
    rw [schurOf_frac]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (schurOf_lambda_ne_zero D)
  have hT := properDet_frac_isUnit (betaDiagramOf_connected P)
  -- the zero column and the top row
  obtain ⟨o, ho0, ho'⟩ :
      ∃ o : OrdIdx μ, κ o = 0 ∧ (o = portIdx ∨ ∃ a, o = firstIdx (Sum.inl a)) := by
    rcases eq_or_lt_of_le ht0 with h | h
    · exact ⟨portIdx, by simp only [κ, tcCol, Sum.elim_inr]; omega, Or.inl rfl⟩
    · have hmem : (0 : ℤ) ∈ ordCp μ t := by
        rw [mem_ordCp]; exact ⟨⟨le_rfl, by omega⟩, Yw_zero _, by omega⟩
      obtain ⟨a, ha⟩ := exists_decList _ hCp hmem
      exact ⟨firstIdx (Sum.inl a), ha, Or.inr ⟨a, rfl⟩⟩
  obtain ⟨τ, hτN, hτ'⟩ : ∃ τ : OrdIdx μ, ρ τ = 2 * μ.period + μ.width ∧
      (τ = portIdx ∨ ∃ e, τ = finalIdx e) := by
    rcases eq_or_lt_of_le hsv with h | h
    · exact ⟨portIdx, by simp only [ρ, tcRow, Sum.elim_inr]; omega, Or.inl rfl⟩
    · have hmem : (μ.width : ℤ) ∈ ordBp μ := by
        rw [mem_ordBp, ordXw_width hμ hW hca hph, ite_eq_left h]
        exact ⟨⟨hv1, le_rfl⟩, rfl⟩
      obtain ⟨e, he⟩ := exists_decList _ rfl hmem
      exact ⟨finalIdx e, by simp only [ρ, tcRow, finalIdx, Sum.elim_inl, Sum.elim_inr]; omega,
        Or.inr ⟨e, rfl⟩⟩
  have hoL : ec o = Fin.last _ := P.zeta_strictAnti.injective (by rw [hec, ho0, P.zeta_last])
  have hτ0 : er τ = 0 := P.xi_strictAnti.injective (by rw [her, hτN, ← hN, hNZ])
  obtain ⟨hvo, hwτ, hR, hL⟩ := coframe_twoCopy_records fracLetters D hF hT _ _ _ _ _ u₀ uK _ _ _
    er ec hsub o τ hoL hτ0 (by
      rcases ho' with h | ⟨a, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨Sum.inl a, h⟩) (by
      rcases hτ' with h | ⟨e, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨e, h⟩)
  have hdefec : P.zeta (ec (Sum.inr ())) = t := by
    rw [hec]; rfl
  -- the normalizers
  have ho'' : o = Sum.inr () ∨ ∃ a, o = Sum.inl (Sum.inl (Sum.inl a)) := by
    rcases ho' with h | ⟨a, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨Sum.inl a, h⟩
  have hτ'' : τ = Sum.inr () ∨ ∃ e, τ = Sum.inl (Sum.inr e) := by
    rcases hτ' with h | ⟨e, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨e, h⟩
  have hprod_R : borderRight (twoCopyBlocks (fromBlocks (valA fracLetters ρ κ) 0
          (valX fracLetters ρ κ) (valB fracLetters ρ κ)) (valD₁ fracLetters ρ κ)
          (valE₂ fracLetters ρ κ) (valE₁ fracLetters ρ κ) (valK₀ fracLetters ρ κ))
          (valb fracLetters ρ κ) o * mixedGt (twoCopy μ) t = 1 := by
    by_cases ht : t = 0
    · have ho_port : o = Sum.inr () := by
        rcases ho' with h | ⟨a, h⟩
        · exact h
        · exfalso
          have hmem : κ (Sum.inl (Sum.inl (Sum.inl (Sum.inl a)))) ∈ ordCp μ t := by
            simp only [κ, tcCol]; exact decList_mem _ hCp a
          rw [mem_ordCp] at hmem
          rw [h] at ho0
          exact hmem.2.2 (ho0.trans ht.symm)
      have hg1 : mixedGt (twoCopy μ) t = 1 := by
        rw [mixedGt_eq_P]; unfold mixedGtP
        rw [dif_neg]
        rintro ⟨j, hj⟩
        exact zeta_castSucc_ne_zero P j (by simpa [properCols, ht] using hj)
      rw [ho_port, hg1]
      simp [borderRight]
    · have hne : o ≠ Sum.inr () := by
        rintro rfl
        exact ht (by simpa [κ, tcCol] using ho0)
      have hecne : ec (Sum.inr ()) ≠ Fin.last _ := fun h => hne (ec.injective (h.trans hoL.symm)).symm
      obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.2 hecne
      have h1 := coframe_twoCopy_right_any fracLetters D hF hT _ _ _ _ _ u₀ uK _ _ _ er ec hsub o τ
        hoL hτ0 ho'' hτ'' (Sum.inr ()) (borderInv_inr _ _ _) j hj.symm
      rw [coframeVec_frac_eq P j] at h1
      have hcol : properCols P j = t := by
        simp only [properCols]
        rw [hj, hdefec]
      have hg1 : mixedGt (twoCopy μ) t = cofaceG P j := by
        rw [mixedGt_eq_P, ← hcol, mixedGtP_castSucc]
      rw [hg1, h1]
      have hb1 : borderRight (twoCopyBlocks (fromBlocks (valA fracLetters ρ κ) 0
          (valX fracLetters ρ κ) (valB fracLetters ρ κ)) (valD₁ fracLetters ρ κ)
          (valE₂ fracLetters ρ κ) (valE₁ fracLetters ρ κ) (valK₀ fracLetters ρ κ))
          (valb fracLetters ρ κ) (Sum.inr ()) = 1 := by simp [borderRight]
      rw [hb1]
      field_simp
      rfl
  have hprod_L : borderLeft (twoCopyBlocks (fromBlocks (valA fracLetters ρ κ) 0
          (valX fracLetters ρ κ) (valB fracLetters ρ κ)) (valD₁ fracLetters ρ κ)
          (valE₂ fracLetters ρ κ) (valE₁ fracLetters ρ κ) (valK₀ fracLetters ρ κ))
          (valc fracLetters ρ κ) τ * mixedGt (SkewGluing.rotate (twoCopy μ)) (μ.widthZ - s) = 1 := by
    have hwz : (μ.widthZ : ℤ) = μ.width := rfl
    by_cases hsv' : s = μ.width
    · have hτp : τ = Sum.inr () := by
        rcases hτ' with h | ⟨e, h⟩
        · exact h
        · exfalso
          have h1 : ρ τ = ρ (Sum.inr ()) := by
            rw [hτN]; simp only [ρ, tcRow, Sum.elim_inr]; omega
          have h2 := tcRow_injective hμ hW hca hph h1
          rw [h] at h2
          exact absurd h2 (by simp)
      have hg1 : mixedGt (SkewGluing.rotate (twoCopy μ)) (μ.widthZ - s) = 1 := by
        rw [mixedGt_rotate_eq_P hZ]; unfold mixedGtP
        rw [dif_neg]
        rintro ⟨j, hj⟩
        exact zeta_castSucc_ne_zero P.rotate j (by
          have : μ.widthZ - s = 0 := by omega
          simpa [properCols, this] using hj)
      rw [hτp, hg1]
      simp [borderLeft]
    · have hτne : τ ≠ Sum.inr () := by
        rintro rfl
        apply hsv'
        have h1 : ρ (Sum.inr ()) = 2 * μ.period + μ.width := hτN
        simp only [ρ, tcRow, Sum.elim_inr] at h1
        omega
      have herne : er (Sum.inr ()) ≠ 0 := fun h => hτne (er.injective (h.trans hτ0.symm)).symm
      obtain ⟨i, hi⟩ := Fin.exists_succ_eq.2 herne
      have hKoy : borderInv (twoCopyBlocks (fromBlocks (valA fracLetters ρ κ) 0
          (valX fracLetters ρ κ) (valB fracLetters ρ κ)) (valD₁ fracLetters ρ κ)
          (valE₂ fracLetters ρ κ) (valE₁ fracLetters ρ κ) (valK₀ fracLetters ρ κ))
          o (Sum.inr ()) = 0 := by
        rcases ho' with rfl | ⟨a, rfl⟩
        · exact borderInv_inr _ _ _
        · exact borderInv_inl_inr _ _ _
      have hL1 := hL i (Sum.inr ()) hi.symm hKoy
      have hlv := leftVecOf_eq_coframeVec_rotate fracLetters P hT i
      rw [coframeVec_frac_eq P.rotate (Fin.rev i)] at hlv
      have hcol : properCols P.rotate i.rev = μ.widthZ - s := by
        simp only [properCols]
        rw [Profile.zeta_rotate, Fin.rev_castSucc, Fin.rev_rev, hi, her, ← hN, hNZ]
        simp only [ρ, tcRow, Sum.elim_inr]
        omega
      have hg1 : mixedGt (SkewGluing.rotate (twoCopy μ)) (μ.widthZ - s) = cofaceG P.rotate i.rev := by
        rw [mixedGt_rotate_eq_P hZ, ← hcol, mixedGtP_castSucc]
      rw [hg1, ← hlv, hL1]
      have hb1 : borderLeft (twoCopyBlocks (fromBlocks (valA fracLetters ρ κ) 0
          (valX fracLetters ρ κ) (valB fracLetters ρ κ)) (valD₁ fracLetters ρ κ)
          (valE₂ fracLetters ρ κ) (valE₁ fracLetters ρ κ) (valK₀ fracLetters ρ κ))
          (valc fracLetters ρ κ) (Sum.inr ()) = 1 := by simp [borderLeft]
      rw [hb1]
      field_simp
      rfl
  refine ⟨er, ec, her, hec, hsub, uA, uB, uK, o, τ, ho0, hτN, ho', hτ', hvo, hwτ, hR,
    fun i y hy hy' => hL i y hy ?_, hprod_R, hprod_L⟩ <;> try skip
  rcases ho' with rfl | ⟨a, rfl⟩
  · exact borderInv_inr _ _ _
  · exact borderInv_twoCopy_mark _ _ _ _ _ _ _ uA uB uK a y hy'



/-- **The two normalizers of the bordered matrix agree** under `OrdinaryMarkCofactorEq`:
`(v₀)_o = (w₀)_τ`. -/
theorem twoCopy_normalizers_eq
    (hΨ : markCofactor μ.W s 0 = markCofactor μ.W μ.width t) {a b : FractionRing Lambda}
    (ha : a * mixedGt (twoCopy μ) t = 1)
    (hb : b * mixedGt (SkewGluing.rotate (twoCopy μ)) (μ.widthZ - s) = 1) : a = b := by
  obtain ⟨-, hlow⟩ := ordinary_mark_solve_Z hμ hca hph hW
  have hup := ordinary_mark_solve_star_Z hμ hca hph hW
  have hg : mixedGt (twoCopy μ) t = mixedGt (SkewGluing.rotate (twoCopy μ)) (μ.widthZ - s) := by
    rw [hlow, hup]
    unfold lowerNormalizer upperNormalizer
    rw [hΨ]
  rw [← hg] at hb
  have hne : mixedGt (twoCopy μ) t ≠ 0 := fun h => by rw [h, mul_zero] at ha; exact zero_ne_one ha
  exact mul_right_cancel₀ hne (ha.trans hb.symm)

end Assembly

end SkewRibbonRecognition
