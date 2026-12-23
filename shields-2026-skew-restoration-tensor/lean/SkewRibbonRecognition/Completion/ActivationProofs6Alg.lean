-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs6Alg.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs6Alg.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs6Alg.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs6Abs

/-!
# The compound identity of a mixed source: the null vectors of the adjugate

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-compound` (`app:physical`).
The determinant of the core of `M` is `det H · det N · det G_t` (`det_mxCore`), the port entry of
the adjugate is `det N` of the core (`adj_mx_port`), and the port column `z` and port row `w` of
`adj M` satisfy `M z = e e_S` and `w M = e e_t` (`mx_Mz`, `mx_wM`).  The low rows of `K z` are
`e e_S` (`mx_Kz_low`), and `w` is a left null vector of the high-left block `A₀` (`mx_w_left`).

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

theorem MxBlocks.det_A00 (h : MxBlocks up cm M K) :
    (mxA00 M).det = (mxHp M).det * (mxNn M).det := by
  have e : mxA00 M = fromBlocks (mxHp M)
      (Matrix.of fun (g : γ) (m : κ) => M (Sum.inl (Sum.inl (Sum.inl g)))
        (Sum.inl (Sum.inl (Sum.inr m)))) 0 (mxNn M) := by
    ext (x | x) (y | y)
    · simp [mxA00, mxHp]
    · simp [mxA00]
    · simp [mxA00, h.z_kg]
    · simp [mxA00, mxNn]
  rw [e, det_fromBlocks_zero₂₁]

theorem MxBlocks.det_core (h : MxBlocks up cm M K) :
    (mxCore M).det = (mxHp M).det * (mxNn M).det * (mxGt M).det := by
  have e : mxCore M = fromBlocks (mxA00 M)
      (Matrix.of fun (x : γ ⊕ κ) (b : β) => M (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inr b))) 0
      (mxGt M) := by
    ext (x | x) (y | y)
    · simp [mxCore, mxA00]
    · simp [mxCore]
    · simp [mxCore, h.z_bl]
    · simp [mxCore, mxGt]
  rw [e, det_fromBlocks_zero₂₁, h.det_A00]

theorem MxBlocks.core_ne (h : MxBlocks up cm M K) : (mxCore M).det ≠ 0 := by
  rw [h.det_core]; exact mul_ne_zero (mul_ne_zero h.detH h.detN) h.detG

theorem MxBlocks.A00_ne (h : MxBlocks up cm M K) : (mxA00 M).det ≠ 0 := by
  rw [h.det_A00]; exact mul_ne_zero h.detH h.detN

theorem eq_portBordered_mx (M : Matrix (MxI γ κ β) (MxI γ κ β) F) :
    M = portBordered (mxCore M) (fun x => M (Sum.inl x) (Sum.inr ()))
      (fun y => M (Sum.inr ()) (Sum.inl y)) (M (Sum.inr ()) (Sum.inr ())) := by
  ext (x | x) (y | y) <;> simp [portBordered, mxCore]

/-- The port entry of the adjugate is the determinant of the core. -/
theorem adj_mx_port (h : MxBlocks up cm M K) :
    adjugate M (Sum.inr ()) (Sum.inr ()) = (mxCore M).det := by
  conv_lhs => rw [eq_portBordered_mx M]
  rw [adjugate_portBordered _ _ _ _ h.core_ne]
  simp [fromBlocks_apply₂₂]

/-- `M z = e e_S` for the port column `z` of the adjugate. -/
theorem mx_Mz (M : Matrix (MxI γ κ β) (MxI γ κ β) F) (x : MxI γ κ β) :
    ∑ y, M x y * adjugate M y (Sum.inr ()) = if x = Sum.inr () then M.det else 0 := by
  have := congrFun (congrFun (mul_adjugate M) x) (Sum.inr ())
  simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] using this

/-- `w M = e e_t` for the port row `w` of the adjugate. -/
theorem mx_wM (M : Matrix (MxI γ κ β) (MxI γ κ β) F) (y : MxI γ κ β) :
    ∑ x, adjugate M (Sum.inr ()) x * M x y = if Sum.inr () = y then M.det else 0 := by
  have := congrFun (congrFun (adjugate_mul M) (Sum.inr ())) y
  simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] using this

/-- The low rows of `K z` are `e e_S`. -/
theorem mx_Kz_low (h : MxBlocks up cm M K) (b : β) :
    ∑ y, K (Sum.inl (Sum.inr b)) y * adjugate M y (Sum.inr ()) =
      if (mxRow up b : MxI γ κ β) = Sum.inr () then M.det else 0 := by
  simp_rw [h.K1]
  exact mx_Mz M _

/-- `w` is a left null vector of the high-left block: `w A₀ = 0`, with the port row `S` of `A₀`
the row `p` of `M`. -/
theorem mx_w_left (h : MxBlocks up cm M K) (y : γ ⊕ κ) :
    ∑ a : MxA γ κ, adjugate M (Sum.inr ()) (mxTop a) * M (mxTop a) (Sum.inl (Sum.inl y)) = 0 := by
  have := mx_wM M (Sum.inl (Sum.inl y))
  rw [sum_mxI] at this
  simp only [h.z_bl, mul_zero, Finset.sum_const_zero, add_zero, reduceCtorEq, if_false] at this
  exact this

end Mixed

end SkewRibbonRecognition
