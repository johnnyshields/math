/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.TwoStartEnd
import SkewRestorationClock.Cell.TwoStartsLow

/-!
# `lem:two-starts` at the pair `tsA`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:cell-blocks`, `lem:two-starts`).

At `tsA` (`p = 3`, `w = 1`, span `22`) both reads start a cell at the first internal head: the
cells `[3, 7]` (plain) and `[15, 19]` (turned, a cell `[3, 7]` of the turned board).  For every low
driver `u` in the kernel of `ρ` there is a variation (`tsA_startVariation`): the end heads `tsE`
and `ρ`, the Gram matrix are fixed, `D χ = 0` on the kernel of `ρ`
(`χ = h_4 - 2 h_1 h_3 + 3 h_1² h_2 - h_2² - h_1⁴`, `D χ = u_1 - h_1 u_0`), `eq:cell-dot` holds for
both reads, and the paired edge sum has second coordinate zero (the heads of both reads at the
windows `3` and `6` have second row `(0, 1)`).  `tsA_two_starts`: `π Δ_+|_{R_0} = 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Cell
  SkewRestorationClock.Domino Matrix PowerSeries

theorem tsA_h1_low : coeff 1 (jtSeries : LambdaField⟦X⟧) ∈ lowFree 3 (Prof.span tsA) :=
  fun S hS _ => letterFree_jt (by have : 3 ≤ (S : ℕ) := hS; omega)

theorem tsA_Dh (D : DerOn LambdaField) (u : Fin (1 + 1) → LambdaField)
    (hvar : IsVariation D (Prof.span tsA + 1) jtSeries (X ^ 3 * ofVec 1 u)) :
    D (coeff 3 jtSeries) = u 0 ∧ D (coeff 4 jtSeries) = coeff 1 jtSeries * u 0 + u 1 := by
  have e : ∀ n, coeff n (jtSeries * (X ^ 3 * ofVec 1 u)) =
      if 3 ≤ n then coeff (n - 3) (jtSeries * ofVec 1 u) else 0 := fun n => by
    rw [mul_left_comm, PowerSeries.coeff_X_pow_mul']
  have h3 := hvar 3 (by rw [tsA_span]; norm_num)
  have h4 := hvar 4 (by rw [tsA_span]; norm_num)
  rw [coeff_serD, e] at h3 h4
  refine ⟨?_, ?_⟩
  · rw [h3]
    simp [PowerSeries.coeff_mul, coeff_ofVec_of_lt, tsA_h0]
  · rw [h4]
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, coeff_ofVec_of_lt, tsA_h0]
    ring

/-- A derivation kills `1`. -/
theorem der_one (D : DerOn LambdaField) : D (1 : LambdaField) = 0 := by simp

theorem tsA_chi (D : DerOn LambdaField) (u : Fin (1 + 1) → LambdaField)
    (hvar : IsVariation D (Prof.span tsA + 1) jtSeries (X ^ 3 * ofVec 1 u))
    (hD : ∀ x ∈ lowFree 3 (Prof.span tsA), D x = 0)
    (hu : rhoRow 1 tsW ⬝ᵥ u = 0) :
    D (coeff 4 jtSeries - 2 * coeff 1 jtSeries * coeff 3 jtSeries +
      3 * coeff 1 jtSeries ^ 2 * coeff 2 jtSeries - coeff 2 jtSeries ^ 2 -
      coeff 1 jtSeries ^ 4) = 0 := by
  obtain ⟨d3, d4⟩ := tsA_Dh D u hvar
  have d1 : D (coeff 1 jtSeries) = 0 := hD _ tsA_h1_low
  have d2 : D (coeff 2 jtSeries) = 0 := hD _ (fun S hS _ => letterFree_jt (by
    have : 3 ≤ (S : ℕ) := hS; omega))
  have hu' : -coeff 1 jtSeries * u 0 + u 1 = 0 := by
    have := hu
    simp [rhoRow, dotProduct, Fin.sum_univ_two, tsW_coeffs.1, tsW_coeffs.2] at this
    linear_combination this
  have n2 : D (2 : LambdaField) = 0 := by
    rw [show (2 : LambdaField) = 1 + 1 by norm_num, map_add, der_one, add_zero]
  have n3 : D (3 : LambdaField) = 0 := by
    rw [show (3 : LambdaField) = 1 + 1 + 1 by norm_num, map_add, map_add, der_one, add_zero,
      add_zero]
  simp only [map_sub, map_add, Derivation.leibniz, Derivation.leibniz_pow, d1, d2, d3, d4, n2, n3,
    smul_eq_mul]
  simp
  linear_combination hu'

/-- A derivative of a vector of length two with vanishing second coordinate lies in `𝕂 e`. -/
theorem inKe_dv_of_row_zero (D : DerOn LambdaField) (v : Fin (1 + 1) → LambdaField)
    (h : v 1 = 0) : InKe 1 (dv D v) := by
  refine ⟨D (v 0), ?_⟩
  funext i
  fin_cases i
  · simp [dv, e0]
  · simp [dv, e0, h]

/-- The monic `χ` of the first cell: `L[3, 7]⁻¹ = h_4 - 2 h_1 h_3 + 3 h_1² h_2 - h_2² - h_1⁴`. -/
theorem tsA_Lgy_inv : (tsAL tsG1 tsY1)⁻¹ = coeff 4 (jtSeries : LambdaField⟦X⟧) -
    2 * coeff 1 jtSeries * coeff 3 jtSeries + 3 * coeff 1 jtSeries ^ 2 * coeff 2 jtSeries -
    coeff 2 jtSeries ^ 2 - coeff 1 jtSeries ^ 4 :=
  Lgy_inv tsA_cellRead1 tsA_h0 tsA_units_plain
    (tsA_win_plain 3 (Or.inl rfl) (tsA_cuts.1 3 (by simp)) (tsA_cuts.1 8 (by simp)))
    (by change (7 : ℕ) = 3 + 4; rfl)
    (by rw [tsA_memR]; change 6 ∈ profRows tsA; rw [tsA_rows]; decide)
    (by rw [tsA_memR]; change 7 ∈ profRows tsA; rw [tsA_rows]; decide)

theorem tsA_chi_ne : (coeff 4 (jtSeries : LambdaField⟦X⟧) -
      2 * coeff 1 jtSeries * coeff 3 jtSeries + 3 * coeff 1 jtSeries ^ 2 * coeff 2 jtSeries -
      coeff 2 jtSeries ^ 2 - coeff 1 jtSeries ^ 4) ≠ 0 := by
  rw [← tsA_Lgy_inv]
  exact inv_ne_zero tsA_cellRead1.comp.ne

/-- **A variation of `lem:two-starts` at `tsA`.**  For a driver `u` of the kernel of `ρ` with
entries in the low field there is a `StartVariation` of the end heads `tsE`: the variation kills
the low field, the cells `[3, 7]` (plain) and `[15, 19]` (turned) give `eq:cell-blocks` and
`eq:cell-dot` (`startVariation_two`), and the paired edge sum has second coordinate zero. -/
theorem tsA_startVariation (u : Fin (1 + 1) → LambdaField)
    (hF : LowVec (lowFree 3 (Prof.span tsA)) u) (hu : rhoRow 1 tsW ⬝ᵥ u = 0) :
    Nonempty (StartVariation tsE u) := by
  obtain ⟨D, hvar, hD⟩ := exists_variation_free (Prof.span tsA + 1) 3 (X ^ 3 * ofVec 1 u)
    (fun k hk => by rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)]) (by norm_num)
  simp only [Nat.add_sub_cancel] at hD
  have hs1 : (tsG1 : ℕ) + 1 < Prof.span tsA + 1 := by
    change 3 + 1 < Prof.span tsA + 1; rw [tsA_span]; norm_num
  have hs2 : (tsG1 : ℕ) + 3 + 1 < Prof.span tsA + 1 := by
    change 3 + 3 + 1 < Prof.span tsA + 1; rw [tsA_span]; norm_num
  have hs1' : (Fin.rev tsY2 : ℕ) + 1 < Prof.span tsA + 1 := by
    rw [tsY2_rev, tsA_span]; norm_num
  have hs2' : (Fin.rev tsY2 : ℕ) + 3 + 1 < Prof.span tsA + 1 := by
    rw [tsY2_rev, tsA_span]; norm_num
  obtain ⟨f1A, f1T, f1r, f1rT, -⟩ := tsA_facts1 hs1 hs2
  obtain ⟨f2A, f2T, f2r, f2rT⟩ := tsA_facts2 hs1' hs2'
  obtain ⟨hbm, hbp, hχ⟩ := cross_of_shapes tsA_cellRead1 tsA_cellRead2
    (fun x => tsA_hCY x (by have := x.2; rw [tsA_span]; omega)
      (by have := x.2; rw [tsA_span]; omega))
    (fun x => tsA_hIY x (by have := x.2; rw [tsA_span]; omega)
      (by have := x.2; rw [tsA_span]; omega))
    (fun x => tsA_hCYt x (by have := x.2; have hs := tsA_span; simp only [Fin.val_rev]; omega)
      (by have := x.2; have hs := tsA_span; simp only [Fin.val_rev]; omega))
    (fun x => tsA_hIYt x (by have := x.2; have hs := tsA_span; simp only [Fin.val_rev]; omega)
      (by have := x.2; have hs := tsA_span; simp only [Fin.val_rev]; omega))
  have hlow : ∀ x ∈ lowFree 3 (Prof.span tsA), D x = 0 := hD
  have d1 : D (coeff 1 (jtSeries : LambdaField⟦X⟧)) = 0 := hlow _ tsA_h1_low
  have hDχ0 := tsA_chi D u hvar hlow hu
  have hinv := tsA_Lgy_inv
  have hne := tsA_chi_ne
  have hDLgy : D (tsAL tsG1 tsY1) = 0 := by
    generalize (coeff 4 (jtSeries : LambdaField⟦X⟧) - 2 * coeff 1 jtSeries * coeff 3 jtSeries +
      3 * coeff 1 jtSeries ^ 2 * coeff 2 jtSeries - coeff 2 jtSeries ^ 2 -
      coeff 1 jtSeries ^ 4) = χ0 at hinv hne hDχ0
    have e : tsAL tsG1 tsY1 = χ0⁻¹ := by rw [← hinv, inv_inv]
    have h1 : D (χ0 * χ0⁻¹) = 0 := by
      rw [mul_inv_cancel₀ hne]; exact der_one D
    simp only [Derivation.leibniz, hDχ0, smul_eq_mul, mul_zero, add_zero] at h1
    rw [e]
    exact (mul_eq_zero.mp h1).resolve_left hne
  refine startVariation_two tsA_cellRead1 tsA_cellRead2 tsE hs1 hs2 hs1' hs2'
    f1A.symm f1T.symm f2A.symm f2T.symm
    hbm hbp hχ rfl tsY2_rev D hu hvar (tsA_cuts.1 3 (by simp)) (tsA_cuts.2 3 (by simp))
    (χ := (tsAL tsG1 tsY1)⁻¹) (inv_ne_zero tsA_cellRead1.comp.ne) (inv_inv _) hDLgy
    (fun i => hD _ (hF i)) ?_ ?_ ?_ ?_ ?_ _ (fun x => rfl) ?_
  · intro σ i j
    simp [tsE, tsN0]
    fin_cases i <;> fin_cases j <;> simp
  · intro σ i j
    simp only [tsE, tsNp]
    fin_cases i <;> fin_cases j <;> simp [d1]
  · intro j
    fin_cases j <;> simp [rhoRow, tsW_coeffs.1, tsW_coeffs.2, d1]
  · intro i j
    rw [tsGram]
    fin_cases i <;> fin_cases j <;> simp [d1]
  · intro i hi j
    have hi1 : i = 1 := by fin_cases i <;> simp_all
    subst hi1
    have a := congrFun f1rT j
    have b := congrFun f2rT j
    simp only [Matrix.sub_apply]
    rw [a, b]
    fin_cases j <;> simp [tsE, tsN0]
  · intro x _
    refine inKe_dv_of_row_zero D _ ?_
    simp only [Pi.add_apply, edV_row_one f1rT f1r f1r u x, edV_row_one f2rT f2r f2r u x, add_zero]

theorem tsA_rho_low : ∀ j, rhoRow 1 tsW j ∈ lowFree 3 (Prof.span tsA) := by
  intro j
  fin_cases j
  · simpa [rhoRow, tsW_coeffs.2] using (lowFree 3 (Prof.span tsA)).neg_mem tsA_h1_low
  · simp [rhoRow, tsW_coeffs.1]

/-- **`lem:two-starts` at `tsA`.**  `π Δ_+|_{R_0} = 0` for the end heads `tsE`, obtained from the
variations `tsA_startVariation` through `lem_two_starts_low`.  Non-vacuity: every hypothesis of
`lem_two_starts_low` is discharged at the pair `tsA`. -/
theorem tsA_two_starts : ∀ x, rhoRow 1 tsW ⬝ᵥ x = 0 → InKe 1 (tsE.Δ 1 *ᵥ x) :=
  lem_two_starts_low (lowFree 3 (Prof.span tsA))
    (by rw [← coeff_zero_eq_constantCoeff_apply, tsW_coeffs.1]; exact one_ne_zero) tsA_rho_low tsE
    fun u hF hu => tsA_startVariation u hF hu

end SkewRestorationClock.Strip
