/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Exchange/BetaAction.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.Exchange.Shift
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.Basic

/-!
# The action of `β(S)` on coefficient lists

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «The finite causal commutant»
(`thm:finite-exchange`): the matrix `β(S) = ∑ [β]_j S^j` acts on the coefficient list of a
polynomial `U` as multiplication by `β` modulo `z^{M+1}`.  Sorry-free.
-/

namespace SkewCoframeRigidity.Exchange

open Polynomial
open scoped Polynomial Matrix

variable {K : Type*} [CommRing K] {M : ℕ}

theorem betaOpOf_mulVec (β : PowerSeries K) (U : K[X]) (x : Fin (M + 1)) :
    ((∑ j : Fin (M + 1), PowerSeries.coeff j.val β • shiftMat M K ^ j.val) *ᵥ
      (fun y : Fin (M + 1) => U.coeff y.val)) x =
        PowerSeries.coeff x.val (β * (U : PowerSeries K)) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, shiftMat_pow_apply,
    Finset.sum_mul, smul_eq_mul]
  rw [Finset.sum_comm]
  have h1 : ∀ j : Fin (M + 1), ∑ y : Fin (M + 1),
      PowerSeries.coeff j.val β * (if x.val = y.val + j.val then 1 else 0) * U.coeff y.val =
      if j.val ≤ x.val then PowerSeries.coeff j.val β * U.coeff (x.val - j.val) else 0 := by
    intro j
    by_cases hj : j.val ≤ x.val
    · rw [ite_eq_left hj, Finset.sum_eq_single (⟨x.val - j.val, by have := x.2; omega⟩ : Fin (M + 1))]
      · rw [ite_eq_left (by simp only; omega)]
        simp
      · intro y _ hy
        have : ¬ x.val = y.val + j.val := fun h => hy (Fin.ext (by simp; omega))
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hj]
      refine Finset.sum_eq_zero fun y _ => ?_
      have : ¬ x.val = y.val + j.val := by omega
      simp [this]
  simp only [h1, Polynomial.coeff_coe]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j ≤ x.val then PowerSeries.coeff j β *
    U.coeff (x.val - j) else 0) (M + 1)]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  have := x.2
  omega

theorem commutes_betaOpOf (Sg : Finset ℕ) (L : Matrix (Fin (M + 1)) (Fin (M + 1)) K)
    (β : PowerSeries K) (hcomm : ∀ j ∈ Sg, L * shiftMat M K ^ j = shiftMat M K ^ j * L)
    (hβ : ∀ j, 1 ≤ j → j ≤ M → PowerSeries.coeff j β ≠ 0 → j ∈ Sg) :
    L * (∑ j : Fin (M + 1), PowerSeries.coeff j.val β • shiftMat M K ^ j.val) =
      (∑ j : Fin (M + 1), PowerSeries.coeff j.val β • shiftMat M K ^ j.val) * L := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  by_cases hc : PowerSeries.coeff j.val β = 0
  · rw [hc]; simp
  · by_cases h0 : j.val = 0
    · rw [h0]; simp
    · have := hβ j.val (by omega) (by have := j.2; omega) hc
      rw [hcomm _ this]

end SkewCoframeRigidity.Exchange
