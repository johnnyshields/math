/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/ProfileSupport.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.PoleSupport
import SkewRestorationClock.Operators.Specialize

/-!
# The support inclusion for a profile board

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`): "All allowed child coefficients are nonzero there, by the coframe
coordinates in smaller letters.  This gives both support inclusions."

For a profile `P` of span `m ≥ 1` the coefficient of `U_B = 1 - L_B H` at a selected column `ζ_j` is
`-∑_b (A⁻¹)_{j b} h_{ξ_{b+1}}`, `A = (h_{ξ_{i+1} - ζ_j})`: a quotient of polynomials free of the
top letter `h_m` (`coeff_unitU_properCol_quotient`).  It is nonzero at the actual letters
(`Prof.coeff_unitU_ne_zero_iff`) and at the pole of `h_m` (`pole_value_ne_zero_iff`).  If a board
`L₀` has the same value at the pole in that coordinate, `ζ_j` is a selected column of `L₀`
(`profile_support_inclusion`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries Matrix HahnSeries

namespace Prof

variable {n : ℕ} (P : Profile n)

theorem span_pos' : 0 < span P := by
  have := P.xi_pos 0
  unfold span
  omega

/-- The top letter `ℓ = m = span P`. -/
def topLetter : ℕ+ := ⟨span P, span_pos' P⟩

/-- The `Λ`-matrix `(h_{ξ_{i+1} - ζ_j})` of the proper square. -/
noncomputable def properMat : Matrix (Fin n) (Fin n) Lambda :=
  jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)

/-- The right-hand side `(h_{ξ_{i+1}})`. -/
noncomputable def properTop : Fin n → Lambda := fun b => hh (P.xi b.succ)

theorem xi_succ_lt_span (b : Fin n) : P.xi b.succ < (span P : ℤ) := by
  have h1 : P.xi b.succ < P.xi 0 := P.xi_strictAnti (Fin.succ_pos b)
  have h2 := P.xi_pos 0
  unfold span
  omega

theorem properMat_free (i j : Fin n) : (topLetter P) ∉ (properMat P i j).vars := by
  refine notMem_vars_of_mem_supported ?_
  refine hh_mem_supported _ _ ?_
  have h1 := xi_succ_lt_span P i
  have h2 := P.zeta_nonneg j.castSucc
  simp only [Function.comp_apply, topLetter, PNat.mk_coe]
  omega

theorem properTop_free (b : Fin n) : (topLetter P) ∉ (properTop P b).vars := by
  refine notMem_vars_of_mem_supported ?_
  refine hh_mem_supported _ _ ?_
  have h1 := xi_succ_lt_span P b
  simp only [topLetter, PNat.mk_coe]
  omega

theorem properMat_det_ne_zero : (properMat P).det ≠ 0 :=
  det_jtMatrix_ne_zero (P.xi_strictAnti.comp_strictMono (Fin.strictMono_succ))
    (P.zeta_strictAnti.comp_strictMono (Fin.strictMono_castSucc))
    (fun i => P.zeta_le_xi_succ i)

theorem coeff_unitU_properCol (j : Fin n) :
    coeff (properCol P j : ℕ) (unitU (span P) (properPaddedInverse P) jtSeries) =
      -∑ b, ((properMat P).map (algebraMap Lambda LambdaField))⁻¹ j b *
        algebraMap Lambda LambdaField (properTop P b) := by
  have hL := isPaddedInverse_properPaddedInverse P
  have hj0 : (properCol P j : Fin (span P + 1)) ≠ 0 := fun h =>
    properPadded_zero_notMem P (by rw [← h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have h1 : coeff (properCol P j : ℕ) (unitU (span P) (properPaddedInverse P) jtSeries) =
      borderU (mulMat (span P) jtSeries) (properPaddedInverse P) 0 (properCol P j) := by
    rw [borderU_eq_unitU]; rfl
  rw [h1]
  simp only [borderU, Pi.sub_apply, Matrix.mulVec, dotProduct, Pi.single_apply, hj0, if_false,
    zero_sub]
  congr 1
  -- restrict the sum to the selected rows
  have hsum : ∑ i, properPaddedInverse P (properCol P j) i * mulMat (span P) jtSeries i 0 =
      ∑ b, properPaddedInverse P (properCol P j) (properRow P b) *
        mulMat (span P) jtSeries (properRow P b) 0 := by
    rw [← Finset.sum_image (f := fun i => properPaddedInverse P (properCol P j) i *
      mulMat (span P) jtSeries i 0) (s := Finset.univ) (g := properRow P)
      (fun x _ y _ h => properRow_injective P h)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    rw [hL.col_eq_zero _ i hi, zero_mul]
  rw [hsum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e1 : properPaddedInverse P (properCol P j) (properRow P b) =
      ((properMat P).map (algebraMap Lambda LambdaField))⁻¹ j b := by
    have := paddedInv_apply_select (mulMat (span P) jtSeries) (properRow P) (properCol P)
      (properRow_injective P) (properCol_injective P) j b
    have hm : (Matrix.of fun i j' => mulMat (span P) jtSeries (properRow P i) (properCol P j')) =
        (properMat P).map (algebraMap Lambda LambdaField) := by
      ext i j'
      simp only [Matrix.of_apply, Matrix.map_apply, properMat, jtMatrix, Function.comp_apply,
        properRow, properCol]
      exact mulMat_jtSeries_rowIdx_colIdx P i.succ j'.castSucc
    rw [← hm]
    exact this
  have e2 : mulMat (span P) jtSeries (properRow P b) 0 =
      algebraMap Lambda LambdaField (properTop P b) := by
    have := mulMat_jtSeries_rowIdx_colIdx P b.succ (Fin.last n)
    rw [colIdx_last, P.zeta_last, sub_zero] at this
    simpa [properRow, properTop] using this
  rw [e1, e2]

/-- **The support inclusion for a profile board.**  If a board `L₀` of `M_H` has, at the pole of the
top letter, the same value of the coefficient of `U` at the selected column `ζ_j` of the proper
square of `P`, then `ζ_j` is a selected column of `L₀`. -/
theorem profile_support_inclusion (ι : LambdaField →+* LaurentSeries KK) (c : KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom (topLetter P) c p)
    {L₀ : Matrix (Fin (span P + 1)) (Fin (span P + 1)) LambdaField}
    {C₀ I₀ : Finset (Fin (span P + 1))}
    (hL₀ : IsPaddedInverse (mulMat (span P) jtSeries) L₀ C₀ I₀)
    (hpole : ∀ j : Fin n,
      (ι (coeff (properCol P j : ℕ) (unitU (span P) (properPaddedInverse P) jtSeries))).coeff 0 =
        (ι (coeff (properCol P j : ℕ) (unitU (span P) L₀ jtSeries))).coeff 0) :
    ∀ j : Fin n, properCol P j ∈ C₀ := by
  intro j
  by_contra hnot
  have hj0 : (properCol P j : Fin (span P + 1)) ≠ 0 := fun h =>
    properPadded_zero_notMem P (by rw [← h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hs : 0 < ((properCol P j : Fin (span P + 1)) : ℕ) := by
    rcases Nat.eq_zero_or_pos ((properCol P j : Fin (span P + 1)) : ℕ) with h | h
    · exact absurd (Fin.ext (by rw [h]; rfl)) hj0
    · exact h
  have hzero : coeff (properCol P j : ℕ) (unitU (span P) L₀ jtSeries) = 0 := by
    have h1 : coeff (properCol P j : ℕ) (unitU (span P) L₀ jtSeries) =
        borderU (mulMat (span P) jtSeries) L₀ 0 (properCol P j) := by
      rw [borderU_eq_unitU]; rfl
    rw [h1]
    exact borderU_eq_zero 0 hL₀.row_eq_zero hnot hj0
  have hne := (coeff_unitU_ne_zero_iff P hs).mpr ⟨j, rfl⟩
  rw [coeff_unitU_properCol] at hne
  obtain ⟨p, q, hp, hq, hq0, hx⟩ := inv_dot_quotient (F := LambdaField) (topLetter P) (properMat P)
    (properMat_det_ne_zero P) (properMat_free P) (properTop P) (properTop_free P) j
  rw [hx] at hne
  have hp0 : p ≠ 0 := by
    intro h0
    apply hne
    rw [h0, map_zero, zero_div, neg_zero]
  have hval := hpole j
  rw [hzero, map_zero, coeff_zero] at hval
  have hxeq : (-(algebraMap Lambda LambdaField p / algebraMap Lambda LambdaField q)) =
      algebraMap Lambda LambdaField (-p) / algebraMap Lambda LambdaField q := by
    rw [map_neg, neg_div]
  rw [coeff_unitU_properCol, hx, hxeq] at hval
  exact (pole_value_ne_zero_iff (F := LambdaField) ι (topLetter P) c hι (-p) q (by rwa [MvPolynomial.vars_neg])
    hq hq0).mpr (neg_ne_zero.mpr hp0) hval

end Prof

end SkewRestorationClock.Operators
