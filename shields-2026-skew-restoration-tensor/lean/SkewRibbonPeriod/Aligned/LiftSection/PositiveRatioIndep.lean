-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveRatioIndep.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveRatioIndep.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveRatioIndep.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveMuNormalization
import SkewRibbonPeriod.Aligned.LiftSection.PositiveDetProper
import SkewRibbonPeriod.Aligned.LiftSection.PositiveBlockUpper

/-!
# The upper contact ratio is a constant

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:positive-section`, `eq:gradient-product`).

Every signed minor of the raw block `blockMat φ₀ P c` is, up to sign, the image of a nonzero
polynomial: deleting row `i` leaves rows `ξ_{σ k}` against columns `ζ_k`, `σ = i.succAbove`, and
`ζ_k ≤ ξ_{k+1} ≤ ξ_{σ k}`, so the diagonal monomial has coefficient one
(`signedMinor_blockMat_ne_zero`).  Hence the contact ratio `b_{i*}/b_0` of `positiveUpperBlock` is
nonzero, and the positive section satisfies its hypotheses on `H`: constant term one and the raw
coefficients below the period.  This gives `κ = l_τ b_{i*} / b_0` (`positiveRatioIndep`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open PowerSeries SkewGluing SkewMarkedFactor MvPolynomial SkewGluing.MarkedInner

variable {K : Type*} [Field K]

/-- The Jacobi-Trudi determinant of the block with row `i` deleted. -/
noncomputable def blockDetDel {m : ℕ} (P : Profile m) (c : ℕ) (hc : c ≤ m) (i : Fin (c + 1)) :
    Lambda :=
  betaDet (fun k : Fin c => P.xi ⟨(i.succAbove k).val, by have := (i.succAbove k).2; omega⟩)
    (fun k : Fin c => P.zeta ⟨k, by have := k.2; omega⟩)

theorem blockDetDel_ne_zero {m : ℕ} (P : Profile m) (c : ℕ) (hc : c ≤ m) (i : Fin (c + 1)) :
    blockDetDel P c hc i ≠ 0 := by
  have hext := betaDet_extremal
    (ξ := fun k : Fin c => P.xi ⟨(i.succAbove k).val, by have := (i.succAbove k).2; omega⟩)
    (ζ := fun k : Fin c => P.zeta ⟨k, by have := k.2; omega⟩)
    (fun a b hab => P.xi_strictAnti (Fin.mk_lt_mk.2 (by
      have := (Fin.strictMono_succAbove i) hab
      exact this)))
    (fun a b hab => P.zeta_strictAnti (Fin.mk_lt_mk.2 (Fin.lt_def.1 hab)))
    (fun k => by
      have h1 := P.zeta_le_xi_succ (⟨k, by have := k.2; omega⟩ : Fin m)
      have h2 : P.xi (⟨k, by have := k.2; omega⟩ : Fin m).succ ≤
          P.xi ⟨(i.succAbove k).val, by have := (i.succAbove k).2; omega⟩ := by
        refine P.xi_strictAnti.antitone (Fin.mk_le_mk.2 ?_)
        rcases Fin.lt_or_ge (Fin.castSucc k) i with h | h
        · rw [Fin.succAbove_of_castSucc_lt _ _ h]
          simp
        · rw [Fin.succAbove_of_le_castSucc _ _ h]
          simp
      simpa using h1.trans h2)
  intro h0
  have := hext.1
  unfold blockDetDel at h0
  rw [h0] at this
  simp at this

theorem signedMinor_blockMat_eq (φ₀ : Lambda →+* K) {m : ℕ} (P : Profile m) (c : ℕ) (hc : c ≤ m)
    (i : Fin (c + 1)) :
    signedMinor (blockMat φ₀ P c hc) i = (-1 : K) ^ (i : ℕ) * φ₀ (blockDetDel P c hc i) := by
  unfold blockDetDel betaDet signedMinor blockMat
  rw [RingHom.map_det]
  congr 2

theorem signedMinor_blockMat_ne_zero (φ₀ : Lambda →+* K) {m : ℕ} (P : Profile m) (c : ℕ)
    (hc : c ≤ m) (i : Fin (c + 1)) (h : φ₀ (blockDetDel P c hc i) ≠ 0) :
    signedMinor (blockMat φ₀ P c hc) i ≠ 0 := by
  rw [signedMinor_blockMat_eq]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) h

/-- **The upper contact ratio is a constant** (`PositiveRatioIndep`). -/
theorem positiveRatioIndep : PositiveRatioIndep := by
  intro η hη hca τ hph
  obtain ⟨c, hc, istar, hci, hxi, D, hD, hmain⟩ := positiveUpperBlock η hη hca τ hph
  refine ⟨D * blockDetDel (cellProfile (η.compose (rowCells 0 ((1 : ℕ) : ℤ)))).2 c hc istar,
    mul_ne_zero hD (blockDetDel_ne_zero _ c hc istar), ?_⟩
  intro K _ _ φ₀ hφ g l hl hn
  rw [map_mul] at hφ
  have hd := left_ne_zero_of_mul hφ
  have hbd := right_ne_zero_of_mul hφ
  obtain ⟨hb0, hrest⟩ := hmain K inferInstance inferInstance φ₀ hd
  have hbi := signedMinor_blockMat_ne_zero φ₀ _ c hc istar hbd
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hτ0 : τ ≠ 0 := by omega
  have hper : ((η.period.toNat : ℕ) : ℤ) = η.period := Int.toNat_of_nonneg hη.1.period_pos.le
  refine ⟨coeff τ l * signedMinor (blockMat φ₀ (cellProfile
      (η.compose (rowCells 0 ((1 : ℕ) : ℤ)))).2 c hc) istar /
      signedMinor (blockMat φ₀ (cellProfile (η.compose (rowCells 0 ((1 : ℕ) : ℤ)))).2 c hc) 0,
    div_ne_zero (mul_ne_zero hn.ltau hbi) hb0, ?_⟩
  intro hq Y S hY hS j hj i₀ hxi₀
  have hH1 : constantCoeff (positiveSectionH η.period.toNat hq τ g l Y S) = 1 :=
    constantCoeff_positiveSectionH (hq := hq) hn.g1 hn.l1 hτ0
  have hlow : ∀ m : ℕ, (m : ℤ) < η.period → coeff m (positiveSectionH η.period.toNat hq τ g l Y S)
      = coeff m (rawSeries φ₀) := fun m hm =>
    coeff_positiveSectionH_low hτ0 hn.g1 hY hS hl (by omega)
  have key := hrest _ hH1 hlow j hj i₀ (by rw [← hper]; exact hxi₀)
  field_simp
  linear_combination coeff τ l * key

/-- **`μ = 1`** given the vanishing of `Φ_η(e_2)` at the calibration section. -/
theorem positiveUpperRatio_of (hV : PositiveE2Vanishing) : PositiveUpperRatio :=
  positiveUpperRatio_of_ratio_e2 positiveRatioIndep hV

/-- **The positive calibration** given the vanishing of `Φ_η(e_2)`. -/
theorem positiveCalibrationT_of_E2 (hV : PositiveE2Vanishing) : PositiveCalibrationStatementT :=
  positiveCalibrationT_of_upperRatio (positiveUpperRatio_of hV)

/-- **The positive contact cofactor** given the vanishing of `Φ_η(e_2)`. -/
theorem positiveContactCofactor_of_E2 (hV : PositiveE2Vanishing) : PositiveContactCofactor :=
  positiveContactCofactor_of_upperRatio (positiveUpperRatio_of hV)

end SkewRibbonPeriod
