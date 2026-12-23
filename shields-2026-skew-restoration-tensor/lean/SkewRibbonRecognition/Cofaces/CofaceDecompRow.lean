-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/CofaceDecompRow.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/CofaceDecompRow.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/CofaceDecompRow.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.CofaceDecompProof
import SkewRibbonRecognition.Cofaces.RowRecordGen

/-!
# The row version of the uniqueness of the complete left coframe

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:zero-matrix`, `ph:ordinary-zero`
("uniqueness of the complete left coframe") at the level of the vector instead of its column
readings: a row `λ` on the rows `ξ_0, …, ξ_n` of a profile that annihilates every proper column
other than `t` is `λ_N` times the left coframe plus its residual `r = ∑ λ_x h_{x-t}` times the
correction row `(T⁻¹)_{t,·}` of the proper matrix `T`.

* `cofaceCorr`: the correction row.
* `cofaceDecompRow`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe
open scoped Matrix

/-- The correction row `(T⁻¹)_{t,i}` of the proper matrix `T = (h_{ξ_i - ζ_j})`, zero when `t` is
not a proper column. -/
noncomputable def cofaceCorr {n : ℕ} (P : Profile n) (t : ℤ) (i : Fin n) : CohField := by
  classical
  exact if h : ∃ j : Fin n, properCols P j = t then
    (jtG cohH (properRows P) (properCols P))⁻¹ h.choose i else 0

/-- **The row version of `CofaceDecomp`.** -/
theorem cofaceDecompRow {n : ℕ} (P : Profile n) (lam : ℤ → CohField) (t : ℤ)
    (hker : ∀ j : Fin n, properCols P j ≠ t →
      ∑ i : Fin (n + 1), lam (P.xi i) * cohH (P.xi i - properCols P j) = 0)
    (i : Fin n) :
    lam (properRows P i) = lam (P.xi 0) * cfK cohH P (properRows P i) +
      (∑ i' : Fin (n + 1), lam (P.xi i') * cohH (P.xi i' - t)) * cofaceCorr P t i := by
  classical
  set T := jtG cohH (properRows P) (properCols P) with hT
  have hTu : IsUnit T.det := isUnit_iff_ne_zero.mpr (by
    exact det_jtG_cohH_ne_zero (properRows_strictAnti P) (properCols_strictAnti P)
      (properCols_le_rows P))
  set ℓ := lam (P.xi 0) with hℓ
  set v : Fin n → CohField := fun i => lam (properRows P i) with hv
  set r := ∑ i' : Fin (n + 1), lam (P.xi i') * cohH (P.xi i' - t) with hr
  set b : Fin n → CohField := fun j => cohH (P.xi 0 - properCols P j) with hb
  set c : Fin n → CohField := fun i => cfK cohH P (properRows P i) with hc
  -- the coframe satisfies the same system
  have hcT : c ᵥ* T = -b := by
    funext j
    have hrel := cfK_relation_det cohH P (det_jtG_cohH_ne_zero (properRows_strictAnti _)
      (properCols_strictAnti _) (properCols_le_rows _)) j
    rw [Finset.sum_image (fun a _ b _ h => P.xi_strictAnti.injective h), Fin.sum_univ_succ,
      cfK_xi_zero] at hrel
    simp only [Matrix.vecMul, dotProduct, hT, jtG, Matrix.of_apply, hc, hb, Pi.neg_apply]
    have : (∑ i : Fin n, cfK cohH P (properRows P i) * cohH (properRows P i - properCols P j)) =
        ∑ i : Fin n, cfK cohH P (P.xi i.succ) * cohH (P.xi i.succ - P.zeta j.castSucc) := rfl
    rw [this]
    simp only [properCols, one_mul] at hrel ⊢
    linear_combination hrel
  -- the row satisfies the system with the residual at `t`
  have hvT : v ᵥ* T = fun j => -ℓ * b j + (if properCols P j = t then r else 0) := by
    funext j
    have hy : ∑ i' : Fin (n + 1), lam (P.xi i') * cohH (P.xi i' - properCols P j) =
        ℓ * b j + (v ᵥ* T) j := by
      rw [Fin.sum_univ_succ]; rfl
    by_cases hj : properCols P j = t
    · rw [if_pos hj]
      have : r = ∑ i' : Fin (n + 1), lam (P.xi i') * cohH (P.xi i' - properCols P j) := by
        rw [hr, hj]
      rw [this, hy]; ring
    · rw [if_neg hj]
      have := hker j hj
      rw [hy] at this
      linear_combination this
  -- solve
  have hdiff : (v - ℓ • c) ᵥ* T = fun j => if properCols P j = t then r else 0 := by
    rw [Matrix.sub_vecMul, Matrix.smul_vecMul, hvT, hcT]
    funext j
    simp
  have hinv : v - ℓ • c = (fun j => if properCols P j = t then r else 0) ᵥ* T⁻¹ := by
    rw [← hdiff, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hTu, Matrix.vecMul_one]
  have hi := congrFun hinv i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hv, hc] at hi
  unfold cofaceCorr
  by_cases h : ∃ j : Fin n, properCols P j = t
  · rw [dif_pos h]
    have : ((fun j => if properCols P j = t then r else 0) ᵥ* T⁻¹) i =
        r * T⁻¹ h.choose i := by
      simp only [Matrix.vecMul, dotProduct]
      rw [Finset.sum_eq_single h.choose]
      · simp [h.choose_spec]
      · intro j _ hj
        have : properCols P j ≠ t := fun e =>
          hj ((properCols_strictAnti P).injective (e.trans h.choose_spec.symm))
        simp [this]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    rw [this] at hi
    linear_combination hi
  · rw [dif_neg h]
    have : ((fun j => if properCols P j = t then r else 0) ᵥ* T⁻¹) i = 0 := by
      simp only [Matrix.vecMul, dotProduct]
      refine Finset.sum_eq_zero fun j _ => ?_
      have : properCols P j ≠ t := fun e => h ⟨j, e⟩
      simp [this]
    rw [this] at hi
    linear_combination hi

end SkewRibbonRecognition
