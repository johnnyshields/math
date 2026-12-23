/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/SpanHeadReg.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.SpanHead
import SkewRestorationClock.Operators.GaugeRegular

/-!
# Regularity data of a spanning head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`): the exterior gauges are regular at the pole, because the initial
proper cap omits column zero.

* `regular_inv_coeff_le`: the inverse of a series with constant term one and regular coefficients
  through degree `N` has regular coefficients through degree `N`.
* `regular_mulMat_entries`: the entries of `M_U` are regular when the coefficients are.
* `regular_borderU`, `regular_borderW`: the border vectors of a regular board are regular.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon

theorem regular_inv_coeff_le (ι : LambdaField →+* LaurentSeries KK) (U : PowerSeries LambdaField)
    (h0 : PowerSeries.constantCoeff U = 1) (N : ℕ) (hU : ∀ n ≤ N, Regular (ι (PowerSeries.coeff n U))) :
    ∀ n ≤ N, Regular (ι (PowerSeries.coeff n U⁻¹)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rw [PowerSeries.coeff_inv, h0]
    split_ifs with hn0
    · rw [inv_one, map_one]; exact one_mem _
    · rw [inv_one, neg_mul, one_mul, map_neg, map_sum]
      refine neg_mem (sum_mem fun x hx => ?_)
      have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      split_ifs with hx2
      · rw [map_mul]
        exact Regular.mul (hU _ (by omega)) (ih _ hx2 (by omega))
      · rw [map_zero]; exact zero_mem _

theorem regular_mulMat_entries {N : ℕ} (ι : LambdaField →+* LaurentSeries KK)
    (U : PowerSeries LambdaField) (hU : ∀ n ≤ N, Regular (ι (PowerSeries.coeff n U)))
    (i k : Fin (N + 1)) : Regular (ι (mulMat N U i k)) := by
  rw [mulMat_apply]
  split_ifs with h
  · exact hU _ (by have := i.2; omega)
  · rw [map_zero]; exact zero_mem _

theorem regular_borderU {w : ℕ} (ι : LambdaField →+* LaurentSeries KK)
    (L : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hL : ∀ i j, Regular (ι (L i j)))
    (hH : ∀ j : Fin (w + 1), Regular (ι (PowerSeries.coeff (j : ℕ) jtSeries))) (k : Fin (w + 1)) :
    Regular (ι (borderU (mulMat w jtSeries) L 0 k)) := by
  have := regular_unitU ι L jtSeries hL hH (k : ℕ) k.2
  have h1 : PowerSeries.coeff (k : ℕ) (unitU w L jtSeries) = borderU (mulMat w jtSeries) L 0 k := by
    rw [borderU_eq_unitU]; rfl
  rwa [h1] at this

theorem regular_borderW {w : ℕ} (ι : LambdaField →+* LaurentSeries KK) (b : Fin (w + 1))
    (L : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hL : ∀ i j, Regular (ι (L i j)))
    (hM : ∀ i j, Regular (ι (mulMat w jtSeries i j))) (l : Fin (w + 1)) :
    Regular (ι (borderW (mulMat w jtSeries) L b l)) := by
  simp only [borderW, Pi.sub_apply, Matrix.vecMul, dotProduct, map_sub, map_sum, map_mul]
  refine Regular.sub ?_ (sum_mem fun c _ => Regular.mul (hM _ _) (hL _ _))
  by_cases hl : l = b
  · subst hl; rw [Pi.single_eq_same, map_one]; exact one_mem _
  · rw [Pi.single_eq_of_ne hl, map_zero]; exact zero_mem _

theorem regular_matrix_mul {N : ℕ} (ι : LambdaField →+* LaurentSeries KK)
    (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) LambdaField) (hA : ∀ i j, Regular (ι (A i j)))
    (hB : ∀ i j, Regular (ι (B i j))) (i j : Fin (N + 1)) : Regular (ι ((A * B) i j)) := by
  rw [Matrix.mul_apply, map_sum]
  exact sum_mem fun k _ => by rw [map_mul]; exact Regular.mul (hA _ _) (hB _ _)

end SkewRestorationClock.Operators
