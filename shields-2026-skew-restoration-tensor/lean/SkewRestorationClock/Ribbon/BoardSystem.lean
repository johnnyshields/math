/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/BoardSystem.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.BlockFactor
import SkewRestorationClock.Ribbon.CompInv
import SkewRestorationClock.Ribbon.SortedSquare

/-!
# The linear system satisfied by the gauge on a board

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`): `U_B = 1 - L_B H` is supported on the selected columns and solves the
proper equations.

For a padded inverse `L` of `M_H` (`H = jtSeries`) with selections `C`, `I` and pairing `e`, put
`matΛ e` for the selected square over `Λ` (`matΛ_apply`: entry `h_{e r - c}`), and
`gauge L c = coeff c (unitU m L jtSeries)`.  Then `matΛ` is lower block triangular for any block
function satisfying the cut condition (`matΛ_lower`), and the gauge solves
`Σ_c matΛ r c · gauge c = - h_{e r}` (`board_solve`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators PowerSeries Matrix

section System

variable {m : ℕ} {C I : Finset (Fin (m + 1))}

/-- The selected square of `M_H` over `Λ`. -/
noncomputable def matΛ (e : C ≃ I) : Matrix C C Lambda :=
  squareOf (mulMat m (PowerSeries.mk fun i => hh (i : ℤ))) e

theorem matΛ_apply (e : C ≃ I) (r c : C) :
    matΛ e r c = hh (((e r : Fin (m + 1)) : ℕ) - ((c : Fin (m + 1)) : ℕ)) := by
  simp only [matΛ, squareOf, Matrix.of_apply]
  rw [jtΛ_apply]

theorem map_matΛ (e : C ≃ I) :
    (matΛ e).map (algebraMap Lambda LambdaField) = squareOf (mulMat m jtSeries) e := by
  ext c c'
  simp only [matΛ, squareOf, Matrix.of_apply, Matrix.map_apply, mulMat_apply, jtSeries,
    coeff_mk]
  split_ifs <;> simp

/-- The matrix is lower block triangular for a block function with the cut condition. -/
theorem matΛ_lower (e : C ≃ I) (b : C → ℕ)
    (hcut : ∀ c c', b c < b c' → ((e c : Fin (m + 1)) : ℕ) < (c' : Fin (m + 1))) :
    ∀ r c, b r < b c → matΛ e r c = 0 := by
  intro r c h
  have := hcut r c h
  rw [matΛ_apply]
  exact hh_of_neg (by omega)

/-- The gauge: the coefficient at a selected column of `U = 1 - L H`. -/
noncomputable def gauge (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (c : Fin (m + 1)) :
    LambdaField := coeff (c : ℕ) (unitU m L jtSeries)

/-- **The gauge solves the proper equations.** -/
theorem board_solve {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : 0 ∉ C) (e : C ≃ I) (r : C) :
    ∑ c : C, algebraMap Lambda LambdaField (matΛ e r c) * gauge L c =
      -algebraMap Lambda LambdaField (hh (((e r : Fin (m + 1)) : ℕ) : ℤ)) := by
  classical
  set M := mulMat m jtSeries with hM
  have hug : ∀ c : C, gauge L c = -∑ r' : C, squareInv L e c r' *
      coeff ((e r' : Fin (m + 1)) : ℕ) jtSeries := by
    intro c
    have hc0 : ((c : Fin (m + 1)) : ℕ) ≠ 0 := fun h => h0 (by
      have : (c : Fin (m + 1)) = 0 := Fin.ext h
      rw [← this]; exact c.2)
    simp only [gauge, unitU, map_sub, coeff_one, hc0, ite_false, zero_sub]
    rw [coeff_ofVec_fin (L *ᵥ coeffVec m jtSeries) c]
    congr 1
    simp only [Matrix.mulVec, dotProduct, coeffVec_apply, squareInv, Matrix.of_apply]
    have h1 : ∑ r' : C, L c (e r') * coeff ((e r' : Fin (m + 1)) : ℕ) jtSeries =
        ∑ i : I, L c i * coeff ((i : Fin (m + 1)) : ℕ) jtSeries :=
      Equiv.sum_comp e (fun i : I => L c i * coeff ((i : Fin (m + 1)) : ℕ) jtSeries)
    rw [h1, Finset.sum_coe_sort I (fun i => L c i * coeff ((i : Fin (m + 1)) : ℕ) jtSeries)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    rw [hL.col_eq_zero c i hi, zero_mul]
  have hmul : squareOf M e * squareInv L e = 1 :=
    mul_eq_one_comm.mp (hL.squareInv_mul e)
  simp only [hug, mul_neg, Finset.sum_neg_distrib, neg_inj]
  have hmap := congrFun (congrFun (map_matΛ e) r)
  have h2 : ∑ c : C, squareOf M e r c * ∑ r' : C, squareInv L e c r' *
      coeff ((e r' : Fin (m + 1)) : ℕ) jtSeries =
      ∑ r' : C, (squareOf M e * squareInv L e) r r' *
        coeff ((e r' : Fin (m + 1)) : ℕ) jtSeries := by
    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun c _ => by ring
  have h3 : ∑ c : C, algebraMap Lambda LambdaField (matΛ e r c) * ∑ r' : C, squareInv L e c r' *
      coeff ((e r' : Fin (m + 1)) : ℕ) jtSeries =
      ∑ c : C, squareOf M e r c * ∑ r' : C, squareInv L e c r' *
        coeff ((e r' : Fin (m + 1)) : ℕ) jtSeries := by
    refine Finset.sum_congr rfl fun c _ => ?_
    have := congrFun (congrFun (map_matΛ e) r) c
    simp only [Matrix.map_apply] at this
    rw [this]
  rw [h3, h2, hmul]
  simp [Matrix.one_apply, jtSeries]

end System

end SkewRestorationClock.Ribbon
