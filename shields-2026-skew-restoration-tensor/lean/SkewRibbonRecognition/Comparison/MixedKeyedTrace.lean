-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/MixedKeyedTrace.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/MixedKeyedTrace.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/MixedKeyedTrace.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.MixedColumnTrace
import SkewRibbonRecognition.Comparison.MixedRecordColumns
import SkewRibbonRecognition.Cofaces.SchurCurrent

/-!
# The normalized trace of a baseline with replaced columns

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:effective-current` at a mixed finer
(`ph:mixed-source-chart`): the normalized raised trace `tr (E⁻¹ K)` of the actual mixed source
`E`, the square baseline `D` with some columns replaced by coarse columns, is the trace of the
inverse coarse matrix against the top block of the mixed compression, plus the common fixed trace
`tr (D⁻¹ D_Q)`.

* `trace_inv_replaceInl`: the normalized form of `trace_adjugate_replaceInl` over a field.
* `trace_inv_replaceInl_reindexed`: the same for the source listed by `e : m ⊕ n ≃ ι`, the
  replaced positions being `e (inl k)`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Matrix

section Trace

variable {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
  [DecidableEq n]

/-- **The normalized raised trace of a baseline with replaced columns.** -/
theorem trace_inv_replaceInl {D D' : Matrix (m ⊕ n) (m ⊕ n) K} (hD : D * D' = 1)
    (hD' : D' * D = 1) (DQ : Matrix (m ⊕ n) (m ⊕ n) K) (T TQ : Matrix (m ⊕ n) m K)
    (hS : IsUnit (coarseOf D' T).det) :
    trace ((replaceInl D T)⁻¹ * replaceInl DQ TQ) =
      trace ((coarseOf D' T)⁻¹ * topCompress D' DQ T TQ) + trace (D' * DQ) := by
  have hCC : coarseOf D' T * (coarseOf D' T)⁻¹ = 1 := mul_nonsing_inv _ hS
  have hdD : D.det ≠ 0 := by
    have := congrArg Matrix.det hD
    rw [det_mul, det_one] at this
    exact left_ne_zero_of_mul_eq_one this
  have hdC : (coarseOf D' T).det ≠ 0 := hS.ne_zero
  have h := trace_adjugate_replaceInl hD hD' DQ T TQ _ hCC
  rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_mul_assoc, trace_smul, h, det_replaceInl hD hD',
    smul_eq_mul]
  field_simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The same, for the source listed by an equivalence.**  `Dm`, `Dq` are square on `ι`, `T`,
`TQ` have rows in `ι`, and the replaced positions are `e (inl k)`.  The listed source is
`hEntry`-style matrices `E`, `Kq` on `m ⊕ n` with `E = replaceInl (Dm.submatrix e e) (T.submatrix e id)`
and `Kq` the same with `Dq`, `TQ`. -/
theorem trace_inv_replaceInl_reindexed (e : m ⊕ n ≃ ι) {Dm Di : Matrix ι ι K}
    (hD : Dm * Di = 1) (Dq : Matrix ι ι K) (T TQ : Matrix ι m K)
    (hS : IsUnit (((Di * T).submatrix (e ∘ Sum.inl) id).det)) :
    trace ((replaceInl (Dm.submatrix e e) (T.submatrix e id))⁻¹ *
        replaceInl (Dq.submatrix e e) (TQ.submatrix e id)) =
      trace ((((Di * T).submatrix (e ∘ Sum.inl) id)⁻¹ *
        ((Di * (TQ - Dq * Di * T)).submatrix (e ∘ Sum.inl) id))) + trace (Di * Dq) := by
  have hD1 : Dm.submatrix e e * Di.submatrix e e = 1 := by
    rw [submatrix_mul_equiv, hD, submatrix_one_equiv]
  have hD2 : Di.submatrix e e * Dm.submatrix e e = 1 := mul_eq_one_comm.mp hD1
  have hco : coarseOf (Di.submatrix e e) (T.submatrix e id) =
      (Di * T).submatrix (e ∘ Sum.inl) id := by
    unfold coarseOf
    rw [submatrix_mul_equiv]
    rfl
  have htop : topCompress (Di.submatrix e e) (Dq.submatrix e e) (T.submatrix e id)
      (TQ.submatrix e id) = (Di * (TQ - Dq * Di * T)).submatrix (e ∘ Sum.inl) id := by
    unfold topCompress
    have : (Di.submatrix e e * (TQ.submatrix e id - Dq.submatrix e e * Di.submatrix e e *
        T.submatrix e id)) = (Di * (TQ - Dq * Di * T)).submatrix e id := by
      rw [submatrix_mul_equiv Dq Di e e e, submatrix_mul_equiv (Dq * Di) T e e id]
      change _ * ((TQ - Dq * Di * T).submatrix e id) = _
      rw [submatrix_mul_equiv Di _ e e id]
    rw [this]
    rfl
  have := trace_inv_replaceInl hD1 hD2 (Dq.submatrix e e) (T.submatrix e id) (TQ.submatrix e id)
    (by rw [hco]; exact hS)
  rw [this, hco, htop]
  congr 1
  rw [submatrix_mul_equiv Di Dq e e e]
  simp only [trace, diag, submatrix_apply]
  exact e.sum_comp fun i => (Di * Dq) i i

end Trace

end SkewRibbonRecognition.Comparison
