/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/TwoOccurrenceCols.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.PiCommon
import SkewRestorationClock.Operators.SpanHead

/-!
# The columns of the two occurrences

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`): with both readings spanning, the columns `col^±` of the two
residues, normalized by the constant `1`, satisfy `col^σ = e`.

The residue sum is `2 e ⊗ e_w` (the source), the two tensors are `col^σ ⊗ row^σ`, the products of
the two occurrences agree (`Pi_eq`, from `G_{C⁺} = G_{C⁻}` and the common head gauges), so
`two_occurrence_final` applies.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon

/-- Comparing the coefficients of `T⁻¹` in `X + Y = Z` when both `X` and `Y` have a simple pole. -/
theorem const_residue_eq2 {w : ℕ} (ι : LambdaField →+* LaurentSeries KK)
    {X Y Z : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} (hXYZ : X + Y = Z)
    (φ ρ φ' ρ' φ'' ρ'' : Fin (w + 1) → Fin (w + 1) → PowerSeries KK)
    (hX : ∀ i j, ι (X i j) = ofPowerSeries ℤ KK (φ i j) +
      single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (ρ i j))
    (hY : ∀ i j, ι (Y i j) = ofPowerSeries ℤ KK (φ' i j) +
      single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (ρ' i j))
    (hZ : ∀ i j, ι (Z i j) = ofPowerSeries ℤ KK (φ'' i j) +
      single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (ρ'' i j)) (i j : Fin (w + 1)) :
    PowerSeries.constantCoeff (ρ i j) + PowerSeries.constantCoeff (ρ' i j) =
      PowerSeries.constantCoeff (ρ'' i j) := by
  have h1 : ι (X i j) + ι (Y i j) = ι (Z i j) := by rw [← map_add, ← hXYZ]; rfl
  rw [hX, hY, hZ] at h1
  have e1 : ofPowerSeries ℤ KK (φ i j) + single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (ρ i j) +
      (ofPowerSeries ℤ KK (φ' i j) + single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (ρ' i j)) =
      ofPowerSeries ℤ KK (φ i j + φ' i j) + single (-1 : ℤ) (1 : KK) *
        ofPowerSeries ℤ KK (ρ i j + ρ' i j) := by rw [map_add, map_add]; ring
  rw [e1] at h1
  have := congrArg (fun f => f.coeff (-1)) h1
  rw [coeff_neg_one, coeff_neg_one] at this
  simpa using this

theorem col0_eq_one {w : ℕ} (ι : LambdaField →+* LaurentSeries KK) (U : PowerSeries LambdaField)
    (h0 : PowerSeries.constantCoeff U = 1)
    (π : Fin (w + 1) → Fin (w + 1) → PowerSeries KK) (υ : Fin (w + 1) → PowerSeries KK)
    (hP : ∀ i k, ι (mulMat w U⁻¹ i k) = ofPowerSeries ℤ KK (π i k))
    (hυ0 : PowerSeries.constantCoeff (υ 0) = 1) :
    ∑ k, PowerSeries.constantCoeff (π 0 k) * PowerSeries.constantCoeff (υ k) = 1 := by
  have hπ : ∀ k, PowerSeries.constantCoeff (π 0 k) = if k = 0 then 1 else 0 := by
    intro k
    rw [const_pole_matrix ι U π hP 0 k, mulMat_apply]
    by_cases hk : k = 0
    · subst hk
      simp only [Fin.val_zero, le_refl, if_true, Nat.sub_self, ite_true, coeff_poleSeries]
      have : PowerSeries.coeff 0 U⁻¹ = 1 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, h0,
          inv_one]
      rw [this, map_one]
      simp
    · rw [if_neg hk]
      have : ¬ ((k : ℕ) ≤ ((0 : Fin (w + 1)) : ℕ)) := by
        intro hh
        exact hk (Fin.ext (by simp at hh ⊢; omega))
      rw [if_neg this]
  simp only [hπ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact hυ0

/-- **The columns of the two occurrences are `e`.** -/
theorem two_occurrence_cols {w : ℕ} (ι : LambdaField →+* LaurentSeries KK)
    {X Y Z : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} (hXYZ : X + Y = Z)
    (Up Um : PowerSeries LambdaField)
    (hUp0 : PowerSeries.constantCoeff Up = 1) (hUm0 : PowerSeries.constantCoeff Um = 1)
    (hUp : ∀ n ≤ w, Regular (ι (PowerSeries.coeff n Up)))
    (hUpi : ∀ n ≤ w, Regular (ι (PowerSeries.coeff n Up⁻¹)))
    (hUm : ∀ n ≤ w, Regular (ι (PowerSeries.coeff n Um)))
    (hUmi : ∀ n ≤ w, Regular (ι (PowerSeries.coeff n Um⁻¹)))
    (Lp Lm : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (φ φ' φ'' π q π' q' : Fin (w + 1) → Fin (w + 1) → PowerSeries KK)
    (υ ω υ' ω' : Fin (w + 1) → PowerSeries KK)
    (hP : ∀ i k, ι (mulMat w Up⁻¹ i k) = ofPowerSeries ℤ KK (π i k))
    (hQ : ∀ l j, ι (mulMat w Um⁻¹ l j) = ofPowerSeries ℤ KK (q l j))
    (hu : ∀ k, ι (borderU (mulMat w jtSeries) Lp 0 k) = ofPowerSeries ℤ KK (υ k))
    (hw : ∀ l, ι (borderW (mulMat w jtSeries) Lp (Fin.last w) l) = ofPowerSeries ℤ KK (ω l))
    (hP' : ∀ i k, ι (mulMat w Um⁻¹ i k) = ofPowerSeries ℤ KK (π' i k))
    (hQ' : ∀ l j, ι (mulMat w Up⁻¹ l j) = ofPowerSeries ℤ KK (q' l j))
    (hu' : ∀ k, ι (borderU (mulMat w jtSeries) Lm 0 k) = ofPowerSeries ℤ KK (υ' k))
    (hw' : ∀ l, ι (borderW (mulMat w jtSeries) Lm (Fin.last w) l) = ofPowerSeries ℤ KK (ω' l))
    (hυ0 : PowerSeries.constantCoeff (υ 0) = 1) (hυ0' : PowerSeries.constantCoeff (υ' 0) = 1)
    (hX : ∀ i j, ι (X i j) = ofPowerSeries ℤ KK (φ i j) + HahnSeries.single (-1 : ℤ) (1 : KK) *
      ofPowerSeries ℤ KK ((∑ k, π i k * υ k) * (∑ l, ω l * q l j)))
    (hY : ∀ i j, ι (Y i j) = ofPowerSeries ℤ KK (φ' i j) + HahnSeries.single (-1 : ℤ) (1 : KK) *
      ofPowerSeries ℤ KK ((∑ k, π' i k * υ' k) * (∑ l, ω' l * q' l j)))
    (hZ : ∀ i j, ι (Z i j) = ofPowerSeries ℤ KK (φ'' i j) + HahnSeries.single (-1 : ℤ) (1 : KK) *
      ofPowerSeries ℤ KK (PowerSeries.C (2 * (if i = 0 ∧ j = Fin.last w then (1 : KK) else 0))))
    (hG : ∀ n ≤ w, PowerSeries.coeff n (poleSeries ι (unitU w Lp jtSeries) *
        poleSeries ι (unitU w (antiT Lp) jtSeries)) =
      PowerSeries.coeff n (poleSeries ι (unitU w Lm jtSeries) *
        poleSeries ι (unitU w (antiT Lm) jtSeries))) :
    (∀ i, ∑ k, PowerSeries.constantCoeff (π i k) * PowerSeries.constantCoeff (υ k) =
      if i = 0 then 1 else 0) ∧
    (∀ i, ∑ k, PowerSeries.constantCoeff (π' i k) * PowerSeries.constantCoeff (υ' k) =
      if i = 0 then 1 else 0) := by
  have hres := const_residue_eq2 ι hXYZ φ _ φ' _ φ'' _ hX hY hZ
  set colp : Fin (w + 1) → KK := fun i =>
    ∑ k, PowerSeries.constantCoeff (π i k) * PowerSeries.constantCoeff (υ k) with hcp
  set rowp : Fin (w + 1) → KK := fun j =>
    ∑ l, PowerSeries.constantCoeff (ω l) * PowerSeries.constantCoeff (q l j) with hrp
  set colm : Fin (w + 1) → KK := fun i =>
    ∑ k, PowerSeries.constantCoeff (π' i k) * PowerSeries.constantCoeff (υ' k) with hcm
  set rowm : Fin (w + 1) → KK := fun j =>
    ∑ l, PowerSeries.constantCoeff (ω' l) * PowerSeries.constantCoeff (q' l j) with hrm
  have hsum : ∀ i j, colp i * rowp j + colm i * rowm j =
      2 * (if i = 0 ∧ j = Fin.last w then 1 else 0) := by
    intro i j
    have := hres i j
    simp only [map_mul, map_sum, PowerSeries.constantCoeff_C] at this
    simpa [hcp, hrp, hcm, hrm, Finset.sum_mul, Finset.mul_sum] using this
  have hc0p : colp 0 = 1 := col0_eq_one ι Up hUp0 π υ hP hυ0
  have hc0m : colm 0 = 1 := col0_eq_one ι Um hUm0 π' υ' hP' hυ0'
  have hprod := Pi_eq (w := w) (poleSeries ι Up) (poleSeries ι Um)
    (poleSeries ι (unitU w Lp jtSeries)) (poleSeries ι (unitU w (antiT Lp) jtSeries))
    (poleSeries ι (unitU w Lm jtSeries)) (poleSeries ι (unitU w (antiT Lm) jtSeries)) hG
    colp colm rowp rowm
    (fun i => col_eq_series ι Up hUp0 hUp hUpi Lp π υ hP hu i)
    (fun j => row_eq_series ι Um hUm0 hUm hUmi Lp q ω hQ hw j)
    (fun i => col_eq_series ι Um hUm0 hUm hUmi Lm π' υ' hP' hu' i)
    (fun j => row_eq_series ι Up hUp0 hUp hUpi Lm q' ω' hQ' hw' j)
  have := two_occurrence_final colp colm rowp rowm hc0p hc0m hsum hprod
  exact ⟨fun i => congrFun this.1 i, fun i => congrFun this.2.1 i⟩

end SkewRestorationClock.Operators
