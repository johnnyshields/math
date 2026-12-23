-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/JacobiCurrent.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/JacobiCurrent.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/JacobiCurrent.lean (dependency closure of the cell admission)
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The differentiated raised current

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:jacobi-current`).

For a derivation `D` of a commutative ring,
`det A • D(adj A) = D(det A) • adj A - adj A (D A) adj A` holds without any
invertibility hypothesis, and with `T = tr(adj A * K)` it gives
`tr(adj A (D A) adj A K) = D(det A) T - det A · D T + det A · tr(adj A (D K))`.  When `D`
moves a single entry `(p, q)` of `A` at unit speed the left side is the `(q, p)` entry of
`adj A * K * adj A`, which is `jacobi_current`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Matrix

variable {R S n : Type*} [CommRing R] [CommRing S] [Algebra R S] [Fintype n]

/-- Entrywise Leibniz rule for a matrix product. -/
theorem map_derivation_mul (D : Derivation R S S) (X Y : Matrix n n S) :
    (X * Y).map D = X.map D * Y + X * Y.map D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

variable [DecidableEq n]

/-- Differentiating `adj A * A = det A • 1` and multiplying by `adj A`. -/
theorem det_smul_map_adjugate (D : Derivation R S S) (A : Matrix n n S) :
    A.det • (adjugate A).map D
      = D A.det • adjugate A - adjugate A * A.map D * adjugate A := by
  have h := congrArg (Matrix.map · D) (adjugate_mul A)
  simp only [map_derivation_mul] at h
  have h1 : ((A.det • (1 : Matrix n n S)).map D) = D A.det • (1 : Matrix n n S) := by
    ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.smul_apply]
  rw [h1] at h
  have h2 := congrArg (· * adjugate A) h
  simp only [add_mul, smul_mul_assoc, one_mul, mul_assoc, mul_adjugate, mul_smul_comm,
    mul_one] at h2
  rw [eq_sub_iff_add_eq]
  simp only [Matrix.mul_assoc] at h2 ⊢
  simpa [mul_smul_comm, smul_mul_assoc] using h2

/-- The raised current identity: with `T = tr(adj A * K)`, the quantity
`tr(adj A * D A * adj A * K)` equals `D(det A) * T - det A * D T + det A * tr(adj A * D K)`. -/
theorem trace_adj_dA_adj_K (D : Derivation R S S) (A K : Matrix n n S) :
    trace (adjugate A * A.map D * adjugate A * K)
      = D A.det * trace (adjugate A * K)
        - A.det * D (trace (adjugate A * K))
        + A.det * trace (adjugate A * K.map D) := by
  have hT : D (trace (adjugate A * K))
      = trace ((adjugate A).map D * K) + trace (adjugate A * K.map D) := by
    simp only [trace, diag_apply, map_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := congrFun (congrFun (map_derivation_mul D (adjugate A) K) i) i
    simpa using this
  have hm := congrArg (fun M => trace (M * K)) (det_smul_map_adjugate D A)
  simp only [smul_mul_assoc, trace_smul, sub_mul, trace_sub, smul_eq_mul] at hm
  rw [hT, mul_add]
  linear_combination hm

/-- The raised current in `ph:jacobi-current`: when `D` moves exactly one entry `(p, q)` of `A`
with unit speed, the `(q, p)` entry of `adj A * K * adj A` is `κ T - e ∂T + e tr(adj A * ∂K)`. -/
theorem jacobi_current (D : Derivation R S S) (A K : Matrix n n S) (p q : n)
    (hA : A.map D = Matrix.single p q 1) :
    (adjugate A * K * adjugate A) q p
      = D A.det * trace (adjugate A * K)
        - A.det * D (trace (adjugate A * K))
        + A.det * trace (adjugate A * K.map D) := by
  rw [← trace_adj_dA_adj_K, hA]
  have : trace (adjugate A * single p q (1 : S) * adjugate A * K)
      = trace (single p q (1 : S) * (adjugate A * K * adjugate A)) := by
    have h1 : adjugate A * single p q (1 : S) * adjugate A * K
        = (adjugate A * single p q 1) * (adjugate A * K) := by simp only [Matrix.mul_assoc]
    have h2 : (adjugate A * K) * (adjugate A * single p q (1 : S))
        = (adjugate A * K * adjugate A) * single p q 1 := by simp only [Matrix.mul_assoc]
    rw [h1, trace_mul_comm, h2, trace_mul_comm]
  rw [this, trace_single_mul]
  simp

end SkewRibbonRecognition.Comparison
