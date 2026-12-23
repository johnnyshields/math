/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpCandidateGap
import SkewRestorationBash.Exit.RibbonOrdinaryAsymCreationProduct

/-!
# The common row of the paired cap product

The coframe tensor of a product series depends on its coefficients through degree `w` only, and
the creation products of two wholes with equal Schur function agree through degree `w`, so the
source and the mate have one common row.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

/-- Two cap products with equal convolutions through degree `w` have equal tensors. -/
theorem tts_tensor_eq_of_conv (w : ℕ) (g h g' h' : (PowerSeries CohField)ˣ) (a b a' b' : ℕ → CohField)
    (hg : ∀ i, PowerSeries.coeff i (g : PowerSeries CohField) = a i)
    (hh : ∀ i, PowerSeries.coeff i (h : PowerSeries CohField) = b i)
    (hg' : ∀ i, PowerSeries.coeff i (g' : PowerSeries CohField) = a' i)
    (hh' : ∀ i, PowerSeries.coeff i (h' : PowerSeries CohField) = b' i)
    (hconv : ∀ m ≤ w, Shields.convCoeff a b m = Shields.convCoeff a' b' m) :
    coframeTensor w 1 ((h : PowerSeries CohField) * (g : PowerSeries CohField)) =
      coframeTensor w 1 ((h' : PowerSeries CohField) * (g' : PowerSeries CohField)) := by
  have hmk (u : (PowerSeries CohField)ˣ) (c : ℕ → CohField)
      (hu : ∀ i, PowerSeries.coeff i (u : PowerSeries CohField) = c i) :
      (u : PowerSeries CohField) = PowerSeries.mk c := by
    ext i; rw [hu, PowerSeries.coeff_mk]
  have hcoef (n : ℕ) (a b : ℕ → CohField) :
      PowerSeries.coeff n (PowerSeries.mk a * PowerSeries.mk b) = Shields.convCoeff a b n := by
    rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Shields.convCoeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [PowerSeries.coeff_mk, mul_comm]
  have key : ∀ n ≤ w, PowerSeries.coeff n ((h : PowerSeries CohField) * (g : PowerSeries CohField)) =
      PowerSeries.coeff n ((h' : PowerSeries CohField) * (g' : PowerSeries CohField)) := by
    intro n hn
    rw [mul_comm, mul_comm (h' : PowerSeries CohField), hmk g a hg, hmk h b hh, hmk g' a' hg',
      hmk h' b' hh', hcoef, hcoef]
    exact hconv n hn
  ext i j
  have hj : j.rev.val ≤ w := Nat.lt_succ_iff.mp j.rev.isLt
  simp only [coframeTensor, Matrix.vecMulVec_apply, coframeColumn, coframeRow, key _ hj]

end SkewRestorationBash
