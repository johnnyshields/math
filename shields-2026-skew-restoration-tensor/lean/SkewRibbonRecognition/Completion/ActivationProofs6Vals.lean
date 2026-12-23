-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs6Vals.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs6Vals.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs6Vals.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs6Trace
import SkewRibbonRecognition.Completion.ActivationProofs4Reindex

/-!
# The compound identity of a mixed source on value data

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-compound` (`app:physical`).

* `MxVals`: the block matrix `M = (h_{ρ x - c y})` and its raised matrix `K = (h_{Q + ρ x - c y})`
  of a mixed source, given by row values `ρ` and column values `c`, satisfy `MxBlocks` whenever the
  high rows are the low rows raised by `Q`, the high-left columns are the low mark columns raised by
  `Q`, and the two zero blocks are the negative-index zeros of `h` (`MxVals.blocks`).
* `trace_adjugate_submatrix`: reindexing the rows and columns of `A` and `K` by different
  equivalences multiplies `tr (adj A · K)` by the sign of the permutation matrix between them.

Sorry-free.
-/

namespace SkewRibbonRecognition

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

open Matrix

section Vals

variable {γ κ β F : Type*} [Field F] [Fintype γ] [Fintype κ] [Fintype β] [DecidableEq γ]
  [DecidableEq κ] [DecidableEq β]

/-- The block matrix of a source with row values `ρ` and column values `c`. -/
def mxValMat (hh : ℤ → F) (ρ c : MxI γ κ β → ℤ) : Matrix (MxI γ κ β) (MxI γ κ β) F :=
  Matrix.of fun x y => hh (ρ x - c y)

/-- Its raised matrix. -/
def mxValRaised (hh : ℤ → F) (Q : ℤ) (ρ c : MxI γ κ β → ℤ) : Matrix (MxI γ κ β) (MxI γ κ β) F :=
  Matrix.of fun x y => hh (Q + ρ x - c y)

/-- The value conditions of a mixed source. -/
structure MxVals (hh : ℤ → F) (up : β ≃ γ ⊕ Unit) (cm : γ ⊕ Unit ≃ β) (Q : ℤ)
    (ρ c : MxI γ κ β → ℤ) : Prop where
  hneg : ∀ n, n < 0 → hh n = 0
  row_up : ∀ b, ρ (mxRow up b) = Q + ρ (Sum.inl (Sum.inr b))
  col_cm : ∀ g, c (Sum.inl (Sum.inl (Sum.inl g))) = Q + c (Sum.inl (Sum.inr (cm (Sum.inl g))))
  kg_lt : ∀ m g, ρ (Sum.inl (Sum.inl (Sum.inr m))) < c (Sum.inl (Sum.inl (Sum.inl g)))
  bl_lt : ∀ b (y : γ ⊕ κ), ρ (Sum.inl (Sum.inr b)) < c (Sum.inl (Sum.inl y))

theorem MxVals.blocks {hh : ℤ → F} {up : β ≃ γ ⊕ Unit} {cm : γ ⊕ Unit ≃ β} {Q : ℤ}
    {ρ c : MxI γ κ β → ℤ} (h : MxVals hh up cm Q ρ c)
    (detH : (mxHp (mxValMat hh ρ c)).det ≠ 0) (detN : (mxNn (mxValMat hh ρ c)).det ≠ 0)
    (detG : (mxGt (mxValMat hh ρ c)).det ≠ 0) (detM : (mxValMat hh ρ c).det ≠ 0) :
    MxBlocks up cm (mxValMat hh ρ c) (mxValRaised hh Q ρ c) where
  z_kg m g := by
    simp only [mxValMat, Matrix.of_apply]
    exact h.hneg _ (by have := h.kg_lt m g; omega)
  z_bl b y := by
    simp only [mxValMat, Matrix.of_apply]
    exact h.hneg _ (by have := h.bl_lt b y; omega)
  K1 b y := by
    simp only [mxValMat, mxValRaised, Matrix.of_apply, h.row_up]
    try (congr 1; ring)
  K2 x g := by
    simp only [mxValMat, mxValRaised, Matrix.of_apply, h.col_cm]
    try (congr 1; ring)
  detH := detH
  detN := detN
  detG := detG
  detM := detM

/-- **`ph:mixed-compound` on value data.**  With `T(A) = tr (adj A · K)`:
`(det K_t · T(M) - det M · T(K_t)) · det G' = - det G_t · det H · det Z`. -/
theorem mixed_compound_vals {hh : ℤ → F} {up : β ≃ γ ⊕ Unit} {cm : γ ⊕ Unit ≃ β} {Q : ℤ}
    {ρ c : MxI γ κ β → ℤ} (h : MxVals hh up cm Q ρ c)
    (detH : (mxHp (mxValMat hh ρ c)).det ≠ 0) (detN : (mxNn (mxValMat hh ρ c)).det ≠ 0)
    (detG : (mxGt (mxValMat hh ρ c)).det ≠ 0) (detM : (mxValMat hh ρ c).det ≠ 0) :
    ((mxCore (mxValMat hh ρ c)).det *
          trace (adjugate (mxValMat hh ρ c) * mxValRaised hh Q ρ c) -
        (mxValMat hh ρ c).det *
          trace (adjugate (mxCore (mxValMat hh ρ c)) * mxCoreK (mxValRaised hh Q ρ c))) *
      ((mxGt (mxValMat hh ρ c)).submatrix up.symm cm).det =
      - (mxGt (mxValMat hh ρ c)).det * (mxHp (mxValMat hh ρ c)).det *
        (mxZ up cm (mxValMat hh ρ c) (mxValRaised hh Q ρ c)).det :=
  mixed_compound_alg (h.blocks detH detN detG detM)

/-- **`mixedCompound_proved`.**  The compound expansion of `ph:mixed-compound` on the value data of
a mixed source: the sorted Jacobi-Trudi matrix `M` of the source and its raised matrix `K`, in the
block order `((γ ⊕ κ) ⊕ β) ⊕ port`, with the minor `K_t` the core of `M`, the mark block `H`
(whose determinant is the unsigned mark minor `h`), the private block `N`, the low block `G_t`
and the two-copy matrix `Z`.  With `T(A) = tr (adj A · K)`,
`(det K_t · T(M) - det M · T(K_t)) · det G' = - det G_t · det H · det Z`, where `G'` is `G_t` with
rows and columns reordered by `up` and `cm`.  This is `ph:compound-use` up to the sorting signs,
which `trace_adjugate_submatrix` and `det_submatrix_sq` carry. -/
theorem mixedCompound_proved {hh : ℤ → F} {up : β ≃ γ ⊕ Unit} {cm : γ ⊕ Unit ≃ β} {Q : ℤ}
    {ρ c : MxI γ κ β → ℤ} (h : MxVals hh up cm Q ρ c)
    (detH : (mxHp (mxValMat hh ρ c)).det ≠ 0) (detN : (mxNn (mxValMat hh ρ c)).det ≠ 0)
    (detG : (mxGt (mxValMat hh ρ c)).det ≠ 0) (detM : (mxValMat hh ρ c).det ≠ 0) :
    ((mxCore (mxValMat hh ρ c)).det *
          trace (adjugate (mxValMat hh ρ c) * mxValRaised hh Q ρ c) -
        (mxValMat hh ρ c).det *
          trace (adjugate (mxCore (mxValMat hh ρ c)) * mxCoreK (mxValRaised hh Q ρ c))) *
      ((mxGt (mxValMat hh ρ c)).submatrix up.symm cm).det =
      - (mxGt (mxValMat hh ρ c)).det * (mxHp (mxValMat hh ρ c)).det *
        (mxZ up cm (mxValMat hh ρ c) (mxValRaised hh Q ρ c)).det :=
  mixed_compound_vals h detH detN detG detM

end Vals

section Reindex

variable {R : Type*} [CommRing R] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n]

/-- Reindexing rows and columns by two different equivalences multiplies the raised trace by the
sign of the permutation matrix between them. -/
theorem trace_adjugate_submatrix (A K : Matrix n n R) (er ec : m ≃ n) :
    trace (adjugate (A.submatrix er ec) * K.submatrix er ec) =
      ((1 : Matrix m m R).submatrix id (ec.trans er.symm)).det * trace (adjugate A * K) := by
  set σ : m ≃ m := ec.trans er.symm with hσ
  set P : Matrix m m R := (1 : Matrix m m R).submatrix id σ with hP
  set Pi : Matrix m m R := (1 : Matrix m m R).submatrix id σ.symm with hPi
  have hPP : P * Pi = 1 := by
    ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm a)]
    · simp [hP, hPi, Matrix.one_apply, Equiv.eq_symm_apply]
    · intro z _ hz
      have : a ≠ σ z := fun h => hz (by rw [h]; simp)
      simp [hP, hPi, Matrix.one_apply, this]
    · simp
  have hPiP : Pi * P = 1 := by
    ext a b
    simp [hP, hPi, Matrix.mul_apply, Matrix.one_apply, Equiv.eq_symm_apply, eq_comm]
  set A' : Matrix m m R := A.submatrix er er with hA'
  set K' : Matrix m m R := K.submatrix er er with hK'
  have hM : A.submatrix er ec = A' * P := by
    ext x y
    simp [hA', hP, Matrix.mul_apply, Matrix.one_apply, hσ]
  have hK : K.submatrix er ec = K' * P := by
    ext x y
    simp [hK', hP, Matrix.mul_apply, Matrix.one_apply, hσ]
  have hadjA' : adjugate A' = (adjugate A).submatrix er er := adjugate_submatrix_equiv_self er A
  have hX : trace (adjugate A' * K') = trace (adjugate A * K) := by
    rw [hadjA', hK', Matrix.submatrix_mul_equiv]
    simp only [trace, diag, Matrix.submatrix_apply]
    exact Equiv.sum_comp er (fun j => (adjugate A * K) j j)
  rw [hM, hK, adjugate_mul_distrib]
  have hadjP : adjugate P = P.det • Pi := by
    calc adjugate P = Pi * (P * adjugate P) := by rw [← Matrix.mul_assoc, hPiP, one_mul]
      _ = _ := by rw [mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  calc trace (adjugate P * adjugate A' * (K' * P))
      = trace (P * (adjugate P * adjugate A' * K')) := by
        rw [show adjugate P * adjugate A' * (K' * P) = (adjugate P * adjugate A' * K') * P by
          simp only [Matrix.mul_assoc], trace_mul_comm]
    _ = P.det * trace (adjugate A' * K') := by
        rw [show P * (adjugate P * adjugate A' * K') = (P * adjugate P) * (adjugate A' * K') by
          simp only [Matrix.mul_assoc], mul_adjugate, Matrix.smul_mul, Matrix.one_mul, trace_smul,
          smul_eq_mul]
    _ = _ := by rw [hX]

end Reindex

end SkewRibbonRecognition
