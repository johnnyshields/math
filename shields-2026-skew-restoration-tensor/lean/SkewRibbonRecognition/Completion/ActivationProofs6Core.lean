-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs6Core.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs6Core.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs6Core.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs6Alg
import Mathlib.Tactic.LinearCombination

/-!
# The compound identity of a mixed source: the contraction at the port

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-compound` (`app:physical`).
With `w` the port row and `z` the port column of `adj M`, the contraction
`(adj M · K · adj M)_{t,S} = w K z` splits into its high rows and the low rows of `K z`, which are
`e e_S` (`mx_Gamma_split`).  The source column at `s` is `M b₀ + α e_S` with `b₀` supported on the
high-left columns `γ` (`mx_solve`), so the bordered column of the Schur complement is `J d`
minus a multiple of `K z`.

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

/-- The contraction at the port is the high-row part plus `e` times the low row `b_w`. -/
theorem mx_Gamma_split (h : MxBlocks up cm M K) :
    (adjugate M * K * adjugate M) (Sum.inr ()) (Sum.inr ()) =
      ∑ a : MxA γ κ, adjugate M (Sum.inr ()) (mxTop a) *
          ∑ y, K (mxTop a) y * adjugate M y (Sum.inr ()) +
        M.det * adjugate M (Sum.inr ()) (Sum.inl (Sum.inr (up.symm (Sum.inr ())))) := by
  have e1 : (adjugate M * K * adjugate M) (Sum.inr ()) (Sum.inr ()) =
      ∑ x, adjugate M (Sum.inr ()) x * ∑ y, K x y * adjugate M y (Sum.inr ()) := by
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [e1, sum_mxI]
  congr 1
  simp_rw [mx_Kz_low h]
  rw [Finset.sum_eq_single (up.symm (Sum.inr ()))]
  · have : (mxRow (κ := κ) up (up.symm (Sum.inr ())) : MxI γ κ β) = Sum.inr () := by
      simp [mxRow]
    rw [if_pos this, mul_comm]
  · intro b _ hb
    have : (mxRow (κ := κ) up b : MxI γ κ β) ≠ Sum.inr () := by
      intro hh
      apply hb
      apply up.injective
      unfold mxRow at hh
      rcases hu : up b with x | x
      · rw [hu] at hh; simp at hh
      · rw [Equiv.apply_symm_apply]
    rw [if_neg this, mul_zero]
  · simp

/-- The relation between the low block and the high-left block, from `K1` and `K2`. -/
theorem MxBlocks.Gt_eq (h : MxBlocks up cm M K) (b : β) (g : γ) :
    M (Sum.inl (Sum.inr b)) (Sum.inl (Sum.inr (cm (Sum.inl g)))) =
      M (mxRow up b) (Sum.inl (Sum.inl (Sum.inl g))) := by
  rw [← h.K2, h.K1]

/-- The columns of the low block, seen from the high rows and the low rows (the left null vector
`w` kills the columns at `s` and `γ`-companions). -/
theorem mx_w_cols (c : β) :
    ∑ a : MxA γ κ, adjugate M (Sum.inr ()) (mxTop a) * M (mxTop a) (Sum.inl (Sum.inr c)) =
      - ∑ b, adjugate M (Sum.inr ()) (Sum.inl (Sum.inr b)) *
        M (Sum.inl (Sum.inr b)) (Sum.inl (Sum.inr c)) := by
  have := mx_wM M (Sum.inl (Sum.inr c))
  rw [sum_mxI] at this
  have h0 : ¬ ((Sum.inr () : MxI γ κ β) = Sum.inl (Sum.inr c)) := by simp
  rw [if_neg h0] at this
  linear_combination this

/-- The source column at `s` on the low rows, indexed by the high rows through `up`. -/
def mxKs (up : β ≃ γ ⊕ Unit) (cm : γ ⊕ Unit ≃ β) (M : Matrix (MxI γ κ β) (MxI γ κ β) F)
    (x : γ ⊕ Unit) : F :=
  M (Sum.inl (Sum.inr (up.symm x))) (Sum.inl (Sum.inr (cm (Sum.inr ()))))

/-- The solution `η` of `H η = k_s` on the rows `γ`. -/
noncomputable def mxEta (up : β ≃ γ ⊕ Unit) (cm : γ ⊕ Unit ≃ β)
    (M : Matrix (MxI γ κ β) (MxI γ κ β) F) : γ → F :=
  (mxHp M)⁻¹ *ᵥ fun g => mxKs up cm M (Sum.inl g)

/-- The scalar `α = k_{s,S} - p η`: the residue of `k_s` on the row `S`. -/
noncomputable def mxAlpha (up : β ≃ γ ⊕ Unit) (cm : γ ⊕ Unit ≃ β)
    (M : Matrix (MxI γ κ β) (MxI γ κ β) F) : F :=
  mxKs up cm M (Sum.inr ()) -
    ∑ g, M (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl g))) * mxEta up cm M g

/-- The vector `b₀`: `η` on the columns `γ`, zero elsewhere. -/
noncomputable def mxB0 (up : β ≃ γ ⊕ Unit) (cm : γ ⊕ Unit ≃ β)
    (M : Matrix (MxI γ κ β) (MxI γ κ β) F) : MxI γ κ β → F :=
  Sum.elim (Sum.elim (Sum.elim (mxEta up cm M) fun _ => 0) fun _ => 0) fun _ => 0

theorem mxYv_row (b : β) :
    mxYv up cm M (mxRow up b) = M (Sum.inl (Sum.inr b)) (Sum.inl (Sum.inr (cm (Sum.inr ())))) := by
  unfold mxYv
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'
    rw [if_neg fun hh => hb' (mxRow_injective up hh)]
  · simp

theorem mxYv_kappa (m : κ) :
    mxYv (cm := cm) up M (Sum.inl (Sum.inl (Sum.inr m))) = 0 := by
  unfold mxYv
  exact Finset.sum_eq_zero fun b _ => if_neg (mxRow_ne_top up b m)

theorem mxYv_low (b' : β) :
    mxYv (cm := cm) up M (Sum.inl (Sum.inr b')) = 0 := by
  unfold mxYv
  exact Finset.sum_eq_zero fun b _ => if_neg (mxRow_ne_low up b b')

theorem mx_sum_B0 (A : Matrix (MxI γ κ β) (MxI γ κ β) F) (x : MxI γ κ β) :
    ∑ y, A x y * mxB0 up cm M y = ∑ g, A x (Sum.inl (Sum.inl (Sum.inl g))) * mxEta up cm M g := by
  simp [mxB0, Fintype.sum_sum_type]

theorem mxHp_eta (h : MxBlocks up cm M K) (g' : γ) :
    ∑ g, mxHp M g' g * mxEta up cm M g = mxKs up cm M (Sum.inl g') := by
  have hU : IsUnit (mxHp M).det := isUnit_iff_ne_zero.mpr h.detH
  have := congrFun (mulVec_mulVec (fun g => mxKs up cm M (Sum.inl g)) (mxHp M) (mxHp M)⁻¹) g'
  rw [mul_nonsing_inv _ hU, one_mulVec] at this
  simpa [mxEta, mulVec, dotProduct] using this

/-- The source column at `s` is `M b₀ + α e_S`. -/
theorem mx_solve (h : MxBlocks up cm M K) (x : MxI γ κ β) :
    ∑ y, M x y * (mxB0 up cm M y + mxAlpha up cm M / M.det * adjugate M y (Sum.inr ())) =
      mxYv up cm M x := by
  have hz : ∑ y, M x y * adjugate M y (Sum.inr ()) = if x = Sum.inr () then M.det else 0 :=
    mx_Mz M x
  simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm _ (mxAlpha up cm M / M.det)]
  rw [← Finset.mul_sum, hz, mx_sum_B0 (up := up) (cm := cm) M]
  rcases x with ((g' | m) | b') | ⟨⟩
  · have hrow : (Sum.inl (Sum.inl (Sum.inl g')) : MxI γ κ β) = mxRow up (up.symm (Sum.inl g')) := by
      simp [mxRow]
    rw [hrow, mxYv_row]
    simp only [mxRow, Equiv.apply_symm_apply, Sum.elim_inl] at *
    have := mxHp_eta h g'
    simp only [mxHp, Matrix.of_apply, mxKs] at this
    rw [this]
    simp
  · rw [mxYv_kappa]
    simp [h.z_kg]
  · rw [mxYv_low]
    simp [h.z_bl]
  · have hrow : (Sum.inr () : MxI γ κ β) = mxRow up (up.symm (Sum.inr ())) := by
      simp [mxRow]
    rw [hrow, mxYv_row]
    have hd := h.detM
    simp only [mxRow, Equiv.apply_symm_apply, Sum.elim_inr, ite_true]
    rw [div_mul_cancel₀ _ hd]
    simp only [mxAlpha, mxKs]
    ring

end Mixed

end SkewRibbonRecognition
