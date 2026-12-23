-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ThetaPointCofaceP.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ThetaPointCofaceP.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ThetaPointCofaceP.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryF1ValueG
import SkewRibbonRecognition.Cofaces.OrdinaryNormalizer
import SkewRibbonRecognition.Cofaces.CofaceP
import SkewRibbonRecognition.Cofaces.FinePointCoframe
import SkewRibbonRecognition.Cofaces.FinePointExists

/-!
# The numerator value of the half-turn is the theta point of `J`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:coface-data`, `ph:ordinary-pair`: for the
letters of `Λ`, the theta point `Σ_{x ∈ X_J} cf_x h_{x-d}` of a profile `P` equals the numerator
coefficient `P*_p` of its half-turn at `p = ξ_0 - d`.

* `ordThetaPoint_hΛ_eq_cofaceP_rotate`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix

theorem ordThetaPoint_hΛ_eq_cofaceP_rotate {n : ℕ} (P : Profile n) (d : ℤ) :
    ordThetaPoint hΛ P d = cofaceP P.rotate (P.xi 0 - d) := by
  classical
  unfold ordThetaPoint cofaceP
  rw [Finset.sum_image (f := fun x => cfK hΛ P x * hΛ (x - d))
    (fun a _ b _ hab => P.xi_strictAnti.injective hab)]
  rw [Fin.sum_univ_succ, cfK_xi_zero]
  have hdot : rowVecF (properCols P.rotate) (P.xi 0 - d) ⬝ᵥ
      ((jtF (properRows P.rotate) (properCols P.rotate))⁻¹ *ᵥ zeroCol (properRows P.rotate)) =
      -∑ k : Fin n, hΛ (P.xi 0 - d - properCols P.rotate k) * cofaceG P.rotate k := by
    unfold dotProduct cofaceG
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [rowVecF, hΛ]
    ring
  rw [hdot]
  have hsum : ∑ i : Fin n, cfK hΛ P (P.xi i.succ) * hΛ (P.xi i.succ - d) =
      ∑ k : Fin n, hΛ (P.xi 0 - d - properCols P.rotate k) * cofaceG P.rotate k := by
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Fin.revPerm_apply, Fin.rev_rev]
    rw [cfK_xi_succ, Fin.rev_rev, cofaceGK_hΛ_eq]
    have : properCols P.rotate k = P.xi 0 - P.xi k.rev.succ := by
      simp [properCols, Profile.zeta_rotate, Fin.rev_castSucc]
    rw [this]
    have e : P.xi 0 - d - (P.xi 0 - P.xi k.rev.succ) = P.xi k.rev.succ - d := by ring
    rw [e]; ring
  rw [hsum]
  simp [hΛ]

/-- **`P_a` is the full coframe sum.** -/
theorem cofaceP_eq_gfull_sum {n : ℕ} (P : Profile n) (a : ℤ) :
    cofaceP P a = ∑ y ∈ Finset.univ.image P.zeta, gfullK hΛ P y * hΛ (a - y) := by
  classical
  rw [Finset.sum_image (fun x _ y _ h => P.zeta_strictAnti.injective h), Fin.sum_univ_castSucc,
    Profile.zeta_last, gfullK_zero]
  unfold cofaceP
  have hdot : rowVecF (properCols P) a ⬝ᵥ
      ((jtF (properRows P) (properCols P))⁻¹ *ᵥ zeroCol (properRows P)) =
      -∑ k : Fin n, hΛ (a - properCols P k) * cofaceG P k := by
    unfold dotProduct cofaceG
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [rowVecF, hΛ]
    ring
  rw [hdot]
  have : ∀ j : Fin n, gfullK hΛ P (P.zeta j.castSucc) = cofaceG P j := fun j => by
    rw [gfullK_castSucc, cofaceGK_hΛ_eq]
  simp only [this, sub_zero]
  have e : ∀ j : Fin n, cofaceG P j * hΛ (a - P.zeta j.castSucc) =
      hΛ (a - properCols P j) * cofaceG P j := fun j => by simp [properCols, mul_comm]
  simp only [e]
  have h0 : algebraMap Lambda (FractionRing Lambda) (hh a) = hΛ a := rfl
  rw [h0]
  ring

/-- `P_a` vanishes at a proper row. -/
theorem cofaceP_row_zero {n : ℕ} (P : Profile n) (k : Fin n) : cofaceP P (P.xi k.succ) = 0 := by
  have hdet : (jtK hΛ (properRows P) (properCols P)).det ≠ 0 := by
    rw [jtK_hΛ_eq_jtF]
    exact det_jtF_ne_zero (properRows_strictAnti _) (properCols_strictAnti _)
      (fun i => P.zeta_le_xi_succ i)
  rw [cofaceP_eq_gfull_sum]
  exact gfullK_row hΛ P hdet k

end SkewRibbonRecognition
