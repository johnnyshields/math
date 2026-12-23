-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs6Main.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs6Main.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs6Main.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs6Core

/-!
# The compound identity of a mixed source: the Schur complement of the two-copy matrix

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-compound` (`app:physical`).
The Schur complement of `M` in the two-copy matrix `Z = [[M, Y], [L, B_s]]` is the high-left block
`A₀` bordered by the column `u = J d - (α/e) L z` (`mx_Sc_eq`); its determinant is
`det A₀₀ · (w · u) / w_S` (`mx_det_Sc`), and `w · u = -(α/e) (adj M · K · adj M)_{t,S}`.  Hence
`mixed_core`: `(adj M · K · adj M)_{t,S} · det G' = - det G_t · det H · det Z`, where `G'` is the
low block `G_t` with its rows and columns reordered by `up` and `cm`.

Sorry-free.
-/

namespace SkewRibbonRecognition

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

open Matrix

section Mixed

variable {γ κ β F : Type*} [Field F] [Fintype γ] [Fintype κ] [Fintype β] [DecidableEq γ]
  [DecidableEq κ] [DecidableEq β]
  {up : β ≃ γ ⊕ Unit} {cm : γ ⊕ Unit ≃ β} {M K : Matrix (MxI γ κ β) (MxI γ κ β) F}

/-- The reordered low block is `[[H, k_s], [p, k_{s,S}]]`. -/
theorem mx_Gt'_eq (h : MxBlocks up cm M K) :
    (mxGt M).submatrix up.symm cm =
      fromBlocks (mxHp M) (Matrix.of fun (g : γ) (_ : Unit) => mxKs up cm M (Sum.inl g))
        (Matrix.of fun (_ : Unit) (g : γ) => M (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl g))))
        (Matrix.of fun (_ : Unit) (_ : Unit) => mxKs up cm M (Sum.inr ())) := by
  ext (x | x) (y | y)
  · simp only [Matrix.submatrix_apply, mxGt, Matrix.of_apply, fromBlocks_apply₁₁, mxHp]
    rw [h.Gt_eq]
    simp [mxRow]
  · simp [mxGt, mxKs, fromBlocks_apply₁₂]
  · simp only [Matrix.submatrix_apply, mxGt, Matrix.of_apply, fromBlocks_apply₂₁]
    rw [h.Gt_eq]
    simp [mxRow]
  · simp [mxGt, mxKs, fromBlocks_apply₂₂]

theorem mx_det_Gt' (h : MxBlocks up cm M K) :
    ((mxGt M).submatrix up.symm cm).det = (mxHp M).det * mxAlpha up cm M := by
  rw [mx_Gt'_eq h]
  have : Invertible (mxHp M) := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr h.detH)
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  congr 1
  simp only [mxAlpha, mxEta, det_unique, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply,
    mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton]
  simp only [Finset.sum_mul, mul_assoc]
  congr 1
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- The vector `d`: `-η` on the columns `γ`, one at `s`. -/
noncomputable def mxD (up : β ≃ γ ⊕ Unit) (cm : γ ⊕ Unit ≃ β) (M : Matrix (MxI γ κ β) (MxI γ κ β) F) :
    γ ⊕ Unit → F :=
  Sum.elim (fun g => - mxEta up cm M g) fun _ => 1

/-- `G_t d = α e_{b_w}`. -/
theorem mx_Gt_d (h : MxBlocks up cm M K) (x : γ ⊕ Unit) :
    ∑ c, M (Sum.inl (Sum.inr (up.symm x))) (Sum.inl (Sum.inr (cm c))) * mxD up cm M c =
      if x = Sum.inr () then mxAlpha up cm M else 0 := by
  rw [Fintype.sum_sum_type]
  simp only [mxD, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton, mul_one]
  simp_rw [h.Gt_eq]
  rcases x with g' | ⟨⟩
  · have hr : mxRow (κ := κ) up (up.symm (Sum.inl g')) = Sum.inl (Sum.inl (Sum.inl g')) := by
      simp [mxRow]
    simp only [hr]
    have := mxHp_eta h g'
    simp only [mxHp, Matrix.of_apply] at this
    simp only [mul_neg, Finset.sum_neg_distrib]
    rw [this]
    simp [mxKs]
  · have hr : mxRow (κ := κ) up (up.symm (Sum.inr ())) = Sum.inr () := by
      simp [mxRow]
    simp only [hr]
    simp only [mul_neg, Finset.sum_neg_distrib, mxAlpha, mxKs]
    simp
    ring

/-- The Schur complement of `M` in the two-copy matrix. -/
noncomputable def mxSc (up : β ≃ γ ⊕ Unit) (cm : γ ⊕ Unit ≃ β)
    (M K : Matrix (MxI γ κ β) (MxI γ κ β) F) : Matrix (MxA γ κ) (MxA γ κ) F :=
  mxBs cm M - mxL K * M⁻¹ * mxY up cm M

theorem mx_Minv_yv (h : MxBlocks up cm M K) :
    M⁻¹ *ᵥ mxYv up cm M = fun y =>
      mxB0 up cm M y + mxAlpha up cm M / M.det * adjugate M y (Sum.inr ()) := by
  have hU : IsUnit M.det := isUnit_iff_ne_zero.mpr h.detM
  have h1 : M *ᵥ (fun y => mxB0 up cm M y +
      mxAlpha up cm M / M.det * adjugate M y (Sum.inr ())) = mxYv up cm M :=
    funext fun x => by simpa [mulVec, dotProduct] using mx_solve h x
  rw [← h1, mulVec_mulVec, nonsing_inv_mul _ hU, one_mulVec]

theorem mxSc_inl (a : MxA γ κ) (y : γ ⊕ κ) :
    mxSc up cm M K a (Sum.inl y) = M (mxTop a) (Sum.inl (Sum.inl y)) := by
  simp [mxSc, mxBs, mxCol, mxY, Matrix.mul_apply]

theorem mxSc_inr (h : MxBlocks up cm M K) (a : MxA γ κ) :
    mxSc up cm M K a (Sum.inr ()) =
      ∑ c, M (mxTop a) (Sum.inl (Sum.inr (cm c))) * mxD up cm M c -
        mxAlpha up cm M / M.det * ∑ y, K (mxTop a) y * adjugate M y (Sum.inr ()) := by
  have e1 : mxSc up cm M K a (Sum.inr ()) =
      M (mxTop a) (Sum.inl (Sum.inr (cm (Sum.inr ())))) -
        ∑ y, K (mxTop a) y * (M⁻¹ *ᵥ mxYv up cm M) y := by
    simp only [mxSc, mxBs, mxCol, mxY, mxL, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply,
      mulVec, dotProduct, Sum.elim_inr, if_true]
    congr 1
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e1, mx_Minv_yv h]
  simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm _ (mxAlpha up cm M / M.det)]
  rw [← Finset.mul_sum, mx_sum_B0 (up := up) (cm := cm) (M := M) K]
  have hc : ∑ c, M (mxTop a) (Sum.inl (Sum.inr (cm c))) * mxD up cm M c =
      M (mxTop a) (Sum.inl (Sum.inr (cm (Sum.inr ())))) -
        ∑ g, M (mxTop a) (Sum.inl (Sum.inr (cm (Sum.inl g)))) * mxEta up cm M g := by
    rw [Fintype.sum_sum_type]
    simp [mxD]
    ring
  simp_rw [h.K2]
  rw [hc]
  ring

/-- The high rows of `w` are `-w_S` times the port row of `M` against `A₀₀⁻¹`. -/
theorem mx_w_rel (h : MxBlocks up cm M K) (x : γ ⊕ κ) :
    adjugate M (Sum.inr ()) (mxTop (Sum.inl x)) =
      - adjugate M (Sum.inr ()) (Sum.inr ()) *
        ∑ y, M (Sum.inr ()) (Sum.inl (Sum.inl y)) * (mxA00 M)⁻¹ y x := by
  have hU : IsUnit (mxA00 M).det := isUnit_iff_ne_zero.mpr h.A00_ne
  have hy : ∀ y : γ ⊕ κ, ∑ x', adjugate M (Sum.inr ()) (mxTop (Sum.inl x')) * mxA00 M x' y =
      - (adjugate M (Sum.inr ()) (Sum.inr ()) * M (Sum.inr ()) (Sum.inl (Sum.inl y))) := by
    intro y
    have := mx_w_left h y
    rw [sum_mxA] at this
    simp only [mxTop, Sum.elim_inl, Sum.elim_inr] at this ⊢
    simp only [mxA00, Matrix.of_apply]
    linear_combination this
  have h1 : ((fun x' => adjugate M (Sum.inr ()) (mxTop (Sum.inl x'))) ᵥ* mxA00 M) ᵥ* (mxA00 M)⁻¹ =
      fun x' => adjugate M (Sum.inr ()) (mxTop (Sum.inl x')) := by
    rw [vecMul_vecMul, mul_nonsing_inv _ hU, vecMul_one]
  have h2 := congrFun h1 x
  simp only [vecMul, dotProduct] at h2
  simp only [hy] at h2
  rw [← h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

theorem mx_det_Sc (h : MxBlocks up cm M K) :
    (mxSc up cm M K).det * adjugate M (Sum.inr ()) (Sum.inr ()) =
      (mxA00 M).det * ∑ a, adjugate M (Sum.inr ()) (mxTop a) * mxSc up cm M K a (Sum.inr ()) := by
  have hI : Invertible (mxA00 M) :=
    invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr h.A00_ne)
  have e0 : (mxSc up cm M K).toBlocks₁₁ = mxA00 M := by
    ext x y
    simp [Matrix.toBlocks₁₁, mxSc_inl, mxA00, mxTop]
  have hdet : (mxSc up cm M K).det = (mxA00 M).det *
      ((mxSc up cm M K).toBlocks₂₂ - (mxSc up cm M K).toBlocks₂₁ * (mxA00 M)⁻¹ *
        (mxSc up cm M K).toBlocks₁₂).det := by
    conv_lhs => rw [← fromBlocks_toBlocks (mxSc up cm M K), e0]
    rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  have hd1 : ∀ X : Matrix Unit Unit F, X.det = X () () := fun X => det_unique X
  rw [hdet, hd1, sum_mxA]
  simp only [mxTop, Sum.elim_inl, Sum.elim_inr, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.toBlocks₂₂, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, Matrix.of_apply, mxSc_inl,
    Finset.univ_unique, Finset.sum_singleton]
  have hw : ∀ x : γ ⊕ κ, adjugate M (Sum.inr ()) (Sum.inl (Sum.inl x)) =
      - adjugate M (Sum.inr ()) (Sum.inr ()) *
        ∑ y, M (Sum.inr ()) (Sum.inl (Sum.inl y)) * (mxA00 M)⁻¹ y x := fun x => mx_w_rel h x
  simp_rw [hw]
  simp only [Finset.mul_sum, Finset.sum_mul]
  have key : ∑ x : γ ⊕ κ, ∑ i : γ ⊕ κ, -adjugate M (Sum.inr ()) (Sum.inr ()) *
        (M (Sum.inr ()) (Sum.inl (Sum.inl i)) * (mxA00 M)⁻¹ i x) *
          mxSc up cm M K (Sum.inl x) (Sum.inr ()) =
      -(adjugate M (Sum.inr ()) (Sum.inr ()) * ∑ x : γ ⊕ κ, ∑ i : γ ⊕ κ,
        M (Sum.inr ()) (Sum.inl (Sum.inl i)) * (mxA00 M)⁻¹ i x *
          mxSc up cm M K (Sum.inl x) (Sum.inr ())) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [key]
  ring


/-- The bordered column of the Schur complement, contracted with `w`. -/
theorem mx_P (h : MxBlocks up cm M K) :
    ∑ a, adjugate M (Sum.inr ()) (mxTop a) * mxSc up cm M K a (Sum.inr ()) =
      - (mxAlpha up cm M / M.det *
        (adjugate M * K * adjugate M) (Sum.inr ()) (Sum.inr ())) := by
  have hd := h.detM
  set wb := adjugate M (Sum.inr ()) (Sum.inl (Sum.inr (up.symm (Sum.inr ())))) with hwb
  have hG := mx_Gamma_split h
  have e1 : ∀ a, adjugate M (Sum.inr ()) (mxTop a) * mxSc up cm M K a (Sum.inr ()) =
      ∑ c, mxD up cm M c * (adjugate M (Sum.inr ()) (mxTop a) *
        M (mxTop a) (Sum.inl (Sum.inr (cm c)))) -
      mxAlpha up cm M / M.det * (adjugate M (Sum.inr ()) (mxTop a) *
        ∑ y, K (mxTop a) y * adjugate M y (Sum.inr ())) := by
    intro a
    rw [mxSc_inr h, mul_sub, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun c _ => by ring
    · ring
  simp_rw [e1]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have e2 : ∀ c, ∑ a, mxD up cm M c * (adjugate M (Sum.inr ()) (mxTop a) *
      M (mxTop a) (Sum.inl (Sum.inr (cm c)))) =
      - ∑ b, adjugate M (Sum.inr ()) (Sum.inl (Sum.inr b)) *
        (M (Sum.inl (Sum.inr b)) (Sum.inl (Sum.inr (cm c))) * mxD up cm M c) := by
    intro c
    rw [← Finset.mul_sum, mx_w_cols, mul_neg, Finset.mul_sum]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun b _ => by ring)
  simp_rw [e2]
  rw [Finset.sum_neg_distrib, Finset.sum_comm]
  have e3 : ∀ b, ∑ c, adjugate M (Sum.inr ()) (Sum.inl (Sum.inr b)) *
      (M (Sum.inl (Sum.inr b)) (Sum.inl (Sum.inr (cm c))) * mxD up cm M c) =
      adjugate M (Sum.inr ()) (Sum.inl (Sum.inr b)) *
        (if b = up.symm (Sum.inr ()) then mxAlpha up cm M else 0) := by
    intro b
    rw [← Finset.mul_sum]
    have := mx_Gt_d h (up b)
    rw [Equiv.symm_apply_apply] at this
    rw [this]
    congr 2
    apply propext
    rw [Equiv.eq_symm_apply]
  simp_rw [e3]
  rw [Finset.sum_eq_single (up.symm (Sum.inr ()))]
  · rw [if_pos rfl, hG]
    field_simp
    ring
  · intro b _ hb
    rw [if_neg hb, mul_zero]
  · simp

theorem mixed_core (h : MxBlocks up cm M K) :
    (adjugate M * K * adjugate M) (Sum.inr ()) (Sum.inr ()) *
        ((mxGt M).submatrix up.symm cm).det =
      - (mxGt M).det * (mxHp M).det * (mxZ up cm M K).det := by
  have hd := h.detM
  have hI : Invertible M := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hd)
  have hZ : (mxZ up cm M K).det = M.det * (mxSc up cm M K).det := by
    unfold mxZ mxSc
    rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  have hS := mx_det_Sc h
  rw [mx_P h, adj_mx_port h, h.det_core] at hS
  have hA : (mxA00 M).det ≠ 0 := h.A00_ne
  have key : (mxZ up cm M K).det * (mxGt M).det =
      - (mxAlpha up cm M * (adjugate M * K * adjugate M) (Sum.inr ()) (Sum.inr ())) := by
    apply mul_left_cancel₀ hA
    rw [hZ]
    have := h.det_A00
    have h2 : M.det * ((mxSc up cm M K).det * ((mxHp M).det * (mxNn M).det * (mxGt M).det)) =
        M.det * ((mxA00 M).det * -(mxAlpha up cm M / M.det *
          (adjugate M * K * adjugate M) (Sum.inr ()) (Sum.inr ()))) := by rw [hS]
    rw [this] at *
    field_simp at h2 ⊢
    linear_combination h2
  rw [mx_det_Gt' h]
  linear_combination (mxHp M).det * key

end Mixed

end SkewRibbonRecognition
