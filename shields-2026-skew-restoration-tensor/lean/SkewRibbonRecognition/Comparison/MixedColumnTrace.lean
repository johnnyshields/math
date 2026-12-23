-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/MixedColumnTrace.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/MixedColumnTrace.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/MixedColumnTrace.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.EffectiveCurrent

/-!
# The adjugate trace of a square baseline with replaced columns

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:effective-current` at a mixed finer
(`ph:mixed-source-chart`, `ph:mixed-baseline-det`): the actual source of a mixed finer is the
square baseline `D` with the columns `j r + s` of the coarse rows replaced by the coarse columns
`k r + t`.  Index the positions of the replaced columns by `m`, the other positions by `n`.

For `E = replaceInl D T` (the columns `inl k` replaced by `T`) and `K = replaceInl D_Q T_Q`, with
`D D⁻¹ = 1` and the coarse matrix `𝒞 = (D⁻¹ T)_{inl, ·}` invertible:

* `det_replaceInl`: `det E = det D · det 𝒞`.
* `trace_adjugate_replaceInl`: `tr (adj E · K) = det D · det 𝒞 · (tr (𝒞⁻¹ · 𝓜) + tr (D⁻¹ D_Q))`,
  where `𝓜` is the top block of the mixed compression `D⁻¹ (T_Q - D_Q D⁻¹ T)`.

The common fixed trace `tr (D⁻¹ D_Q)` multiplies the whole coarse determinant and cancels in the
comparison of two sources with the same baseline, which is the mixed form of the effective
current.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Matrix

variable {R : Type*} [CommRing R] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
  [DecidableEq n]

/-- The square baseline `D` with the columns `inl k` replaced by the columns `T · k`. -/
def replaceInl (D : Matrix (m ⊕ n) (m ⊕ n) R) (T : Matrix (m ⊕ n) m R) :
    Matrix (m ⊕ n) (m ⊕ n) R :=
  Matrix.of fun p q => Sum.elim (fun k => T p k) (fun j => D p (Sum.inr j)) q

/-- The coarse matrix `(D⁻¹ T)_{inl, ·}`. -/
def coarseOf (D' : Matrix (m ⊕ n) (m ⊕ n) R) (T : Matrix (m ⊕ n) m R) : Matrix m m R :=
  (D' * T).submatrix Sum.inl id

/-- The lower block `(D⁻¹ T)_{inr, ·}`. -/
def lowerOf (D' : Matrix (m ⊕ n) (m ⊕ n) R) (T : Matrix (m ⊕ n) m R) : Matrix n m R :=
  (D' * T).submatrix Sum.inr id

/-- The top block of the mixed compression. -/
def topCompress (D' DQ : Matrix (m ⊕ n) (m ⊕ n) R) (T TQ : Matrix (m ⊕ n) m R) : Matrix m m R :=
  (D' * (TQ - DQ * D' * T)).submatrix Sum.inl id

omit [DecidableEq m] [DecidableEq n] in
theorem mul_replaceInl_inl (A : Matrix (m ⊕ n) (m ⊕ n) R) (T : Matrix (m ⊕ n) m R)
    (D : Matrix (m ⊕ n) (m ⊕ n) R) (p : m ⊕ n) (k : m) :
    (A * replaceInl D T) p (Sum.inl k) = (A * T) p k := by
  simp [mul_apply, replaceInl]

omit [DecidableEq m] [DecidableEq n] in
theorem mul_replaceInl_inr (A : Matrix (m ⊕ n) (m ⊕ n) R) (T : Matrix (m ⊕ n) m R)
    (D : Matrix (m ⊕ n) (m ⊕ n) R) (p : m ⊕ n) (j : n) :
    (A * replaceInl D T) p (Sum.inr j) = (A * D) p (Sum.inr j) := by
  simp [mul_apply, replaceInl]

theorem inv_mul_replaceInl {D D' : Matrix (m ⊕ n) (m ⊕ n) R} (hD : D' * D = 1)
    (T : Matrix (m ⊕ n) m R) :
    D' * replaceInl D T = fromBlocks (coarseOf D' T) 0 (lowerOf D' T) 1 := by
  ext p q
  rcases q with k | j
  · rw [mul_replaceInl_inl]
    rcases p with a | a <;> simp [coarseOf, lowerOf]
  · rw [mul_replaceInl_inr, hD]
    rcases p with a | a <;> simp [one_apply]

theorem replaceInl_eq {D D' : Matrix (m ⊕ n) (m ⊕ n) R} (hD : D * D' = 1)
    (hD' : D' * D = 1) (T : Matrix (m ⊕ n) m R) :
    replaceInl D T = D * fromBlocks (coarseOf D' T) 0 (lowerOf D' T) 1 := by
  rw [← inv_mul_replaceInl hD' T, ← Matrix.mul_assoc, hD, Matrix.one_mul]

/-- **The determinant of a square baseline with replaced columns.** -/
theorem det_replaceInl {D D' : Matrix (m ⊕ n) (m ⊕ n) R} (hD : D * D' = 1)
    (hD' : D' * D = 1) (T : Matrix (m ⊕ n) m R) :
    (replaceInl D T).det = D.det * (coarseOf D' T).det := by
  rw [replaceInl_eq hD hD' T, det_mul, det_fromBlocks_zero₁₂, det_one, mul_one]

/-- **The adjugate trace of a square baseline with replaced columns.**  With `K` the raised matrix
with the same replacement. -/
theorem trace_adjugate_replaceInl {D D' : Matrix (m ⊕ n) (m ⊕ n) R} (hD : D * D' = 1)
    (hD' : D' * D = 1) (DQ : Matrix (m ⊕ n) (m ⊕ n) R) (T TQ : Matrix (m ⊕ n) m R)
    (S' : Matrix m m R) (hS : coarseOf D' T * S' = 1) :
    trace (adjugate (replaceInl D T) * replaceInl DQ TQ) =
      D.det * ((coarseOf D' T).det *
        (trace
        (S' * topCompress D' DQ T TQ) + trace (D' * DQ))) := by
  set C := coarseOf D' T with hC
  set U := lowerOf D' T with hU
  set N : Matrix (m ⊕ n) (m ⊕ n) R := fromBlocks C 0 U 1 with hN
  have hE : replaceInl D T = D * N := replaceInl_eq hD hD' T
  have hK : D' * replaceInl DQ TQ = fromBlocks (coarseOf D' TQ)
      ((D' * DQ).submatrix Sum.inl Sum.inr) (lowerOf D' TQ)
      ((D' * DQ).submatrix Sum.inr Sum.inr) := by
    ext p q
    rcases q with k | j
    · rw [mul_replaceInl_inl]
      rcases p with a | a <;> simp [coarseOf, lowerOf]
    · rw [mul_replaceInl_inr]
      rcases p with a | a <;> simp
  have hadj : adjugate (replaceInl D T) = adjugate N * (D.det • D') := by
    rw [hE, adjugate_mul_distrib, adjugate_eq_det_smul_of_mul_eq_one hD]
  have hSC : S' * C = 1 := mul_eq_one_comm.mp hS
  have h1 := trace_adjugate_fromBlocks C 0 U 1 1 S' (Matrix.mul_one 1)
    (by simpa using hS) (coarseOf D' TQ) ((D' * DQ).submatrix Sum.inl Sum.inr) (lowerOf D' TQ)
    ((D' * DQ).submatrix Sum.inr Sum.inr)
  have hdetN : N.det = C.det := by rw [hN, det_fromBlocks_zero₁₂, det_one, mul_one]
  have hfb : fromBlocks (coarseOf D' TQ) ((D' * DQ).submatrix Sum.inl Sum.inr) (lowerOf D' TQ)
      ((D' * DQ).submatrix Sum.inr Sum.inr) = D' * replaceInl DQ TQ := hK.symm
  rw [hfb, ← hN, hdetN] at h1
  have e : adjugate (replaceInl D T) * replaceInl DQ TQ =
      D.det • (adjugate N * (D' * replaceInl DQ TQ)) := by
    rw [hadj, Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  rw [e, trace_smul, h1, smul_eq_mul]
  congr 2
  -- compare the compressions
  have hsplit : ∀ (X : Matrix (m ⊕ n) (m ⊕ n) R) (Y : Matrix (m ⊕ n) m R),
      (X * Y).submatrix Sum.inl id =
        X.submatrix Sum.inl Sum.inl * Y.submatrix Sum.inl id +
          X.submatrix Sum.inl Sum.inr * Y.submatrix Sum.inr id := by
    intro X Y
    ext a b
    simp [mul_apply, Fintype.sum_sum_type]
  have htop : topCompress D' DQ T TQ = coarseOf D' TQ - (D' * DQ).submatrix Sum.inl Sum.inr * U
      - (D' * DQ).submatrix Sum.inl Sum.inl * C := by
    unfold topCompress
    rw [Matrix.mul_sub, show D' * (DQ * D' * T) = (D' * DQ) * (D' * T) by
      simp only [Matrix.mul_assoc], show ∀ X Y : Matrix (m ⊕ n) m R, (X - Y).submatrix Sum.inl id = X.submatrix Sum.inl id - Y.submatrix Sum.inl id from fun _ _ => rfl, hsplit (D' * DQ) (D' * T)]
    rw [coarseOf, hC, hU, coarseOf, lowerOf]
    abel
  have hcomp : compress (0 : Matrix m n R) U (1 : Matrix n n R) (coarseOf D' TQ)
      ((D' * DQ).submatrix Sum.inl Sum.inr) (lowerOf D' TQ)
      ((D' * DQ).submatrix Sum.inr Sum.inr) =
      coarseOf D' TQ - (D' * DQ).submatrix Sum.inl Sum.inr * U := by
    simp [compress]
  have hX : trace (S' * ((D' * DQ).submatrix Sum.inl Sum.inl * C)) =
      trace ((D' * DQ).submatrix Sum.inl Sum.inl) := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hS, Matrix.one_mul]
  have htr : trace (D' * DQ) = trace ((D' * DQ).submatrix Sum.inl Sum.inl) +
      trace ((D' * DQ).submatrix Sum.inr Sum.inr) := by
    simp [trace, Fintype.sum_sum_type]
  rw [hcomp, htop, htr, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, hX, Matrix.one_mul, Matrix.mul_sub, trace_sub]
  ring

end SkewRibbonRecognition.Comparison
