/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/PiCommon.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.GaugeRegular
import SkewRestorationClock.Operators.TwoOccurrence
import SkewRestorationClock.Ribbon.BoardsEqual

/-!
# The column and row of the residue as series

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`): the column `U_C / U^σ` and the reversed row `U_{C*} / U^{−σ}` of the
residue, and their product, which "depends only on the common monic and the exterior product".

With `Ū`, `Ū'` the pole-value series of the two gauges and `Ucp`, `Ucp'` those of `U_C` and
`U_{C*}`:
* `col_eq_series`: `col_i = [z^i] (Ū⁻¹ Ucp)`;
* `row_eq_series`: `row_j = [z^{w-j}] (Ucp' Ū'⁻¹)`;
* `Pi_eq`: the products of the two occurrences agree through degree `w` when the products
  `Ucp · Ucp'` of the two components agree (`G_C` common).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon

theorem col_eq_series {w : ℕ} (ι : LambdaField →+* LaurentSeries KK) (U : PowerSeries LambdaField)
    (h0 : PowerSeries.constantCoeff U = 1) (hU : ∀ n ≤ w, Regular (ι (PowerSeries.coeff n U)))
    (hUi : ∀ n ≤ w, Regular (ι (PowerSeries.coeff n U⁻¹)))
    (L' : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (π : Fin (w + 1) → Fin (w + 1) → PowerSeries KK) (υ : Fin (w + 1) → PowerSeries KK)
    (hP : ∀ i k, ι (mulMat w U⁻¹ i k) = ofPowerSeries ℤ KK (π i k))
    (hu : ∀ k, ι (borderU (mulMat w jtSeries) L' 0 k) = ofPowerSeries ℤ KK (υ k))
    (i : Fin (w + 1)) :
    ∑ k, PowerSeries.constantCoeff (π i k) * PowerSeries.constantCoeff (υ k) =
      PowerSeries.coeff (i : ℕ) ((poleSeries ι U)⁻¹ * poleSeries ι (unitU w L' jtSeries)) := by
  have hυ : ∀ k : Fin (w + 1), PowerSeries.constantCoeff (υ k) =
      PowerSeries.coeff (k : ℕ) (poleSeries ι (unitU w L' jtSeries)) := by
    intro k
    have h1 : PowerSeries.coeff (k : ℕ) (unitU w L' jtSeries) =
        borderU (mulMat w jtSeries) L' 0 k := by
      rw [borderU_eq_unitU]; rfl
    rw [coeff_poleSeries, h1, hu k]
    simpa using (HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (υ k) 0).symm
  have hV : ∀ k : ℕ, k ≤ w → PowerSeries.coeff k (poleSeries ι U⁻¹) =
      PowerSeries.coeff k (poleSeries ι U)⁻¹ := fun k hk => poleSeries_inv_le ι U h0 w hU hUi hk
  simp only [const_pole_matrix ι U π hP, hυ]
  have h2 := congrFun (mulMat_mulVec (m := w) (poleSeries ι U⁻¹)
    (poleSeries ι (unitU w L' jtSeries))) i
  simp only [Matrix.mulVec, dotProduct, coeffVec_apply] at h2
  rw [h2, coeff_mul_congr (B := (i : ℕ) + 1) (f' := (poleSeries ι U)⁻¹)
    (g' := poleSeries ι (unitU w L' jtSeries)) (fun k hk => hV k (by have := i.2; omega))
    (fun _ _ => rfl) (by omega)]

theorem row_sum_identity {w : ℕ} (A B : PowerSeries KK) (j : Fin (w + 1)) :
    ∑ l : Fin (w + 1), PowerSeries.coeff (w - (l : ℕ)) A *
        (if (j : ℕ) ≤ l then PowerSeries.coeff ((l : ℕ) - j) B else 0) =
      PowerSeries.coeff (w - (j : ℕ)) (A * B) := by
  have hj := j.2
  rw [Fin.sum_univ_eq_sum_range (fun l => PowerSeries.coeff (w - l) A *
    (if (j : ℕ) ≤ l then PowerSeries.coeff (l - (j : ℕ)) B else 0)) (w + 1)]
  rw [← Finset.sum_subset (s₁ := Finset.Ico (j : ℕ) (w + 1)) (s₂ := Finset.range (w + 1))]
  · rw [Finset.sum_Ico_eq_sum_range, mul_comm A B, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have : w + 1 - (j : ℕ) = (w - (j : ℕ)) + 1 := by omega
    rw [this]
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [Finset.mem_range] at ht
    rw [if_pos (by omega)]
    rw [show w - ((j : ℕ) + t) = w - (j : ℕ) - t by omega,
      show (j : ℕ) + t - (j : ℕ) = t by omega]
    ring
  · intro l hl
    simp only [Finset.mem_Ico] at hl
    simp only [Finset.mem_range]; omega
  · intro l hl hl2
    simp only [Finset.mem_range] at hl
    simp only [Finset.mem_Ico, not_and] at hl2
    have : ¬ (j : ℕ) ≤ l := fun h => absurd hl (hl2 h)
    simp [this]

theorem row_eq_series {w : ℕ} (ι : LambdaField →+* LaurentSeries KK) (U' : PowerSeries LambdaField)
    (h0 : PowerSeries.constantCoeff U' = 1) (hU : ∀ n ≤ w, Regular (ι (PowerSeries.coeff n U')))
    (hUi : ∀ n ≤ w, Regular (ι (PowerSeries.coeff n U'⁻¹)))
    (L' : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (q : Fin (w + 1) → Fin (w + 1) → PowerSeries KK) (ω : Fin (w + 1) → PowerSeries KK)
    (hQ : ∀ l j, ι (mulMat w U'⁻¹ l j) = ofPowerSeries ℤ KK (q l j))
    (hw : ∀ l, ι (borderW (mulMat w jtSeries) L' (Fin.last w) l) = ofPowerSeries ℤ KK (ω l))
    (j : Fin (w + 1)) :
    ∑ l, PowerSeries.constantCoeff (ω l) * PowerSeries.constantCoeff (q l j) =
      PowerSeries.coeff (w - (j : ℕ))
        (poleSeries ι (unitU w (antiT L') jtSeries) * (poleSeries ι U')⁻¹) := by
  have hω : ∀ l : Fin (w + 1), PowerSeries.constantCoeff (ω l) =
      PowerSeries.coeff (w - (l : ℕ)) (poleSeries ι (unitU w (antiT L') jtSeries)) := by
    intro l
    have h1 : borderW (mulMat w jtSeries) L' (Fin.last w) l =
        PowerSeries.coeff (w - (l : ℕ)) (unitU w (antiT L') jtSeries) := by
      rw [borderW_eq_unitU_antiT]
      simp [coeffVec_apply, Fin.val_rev]
    rw [coeff_poleSeries, ← h1, hw l]
    simpa using (HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (ω l) 0).symm
  have hV : ∀ k : ℕ, k ≤ w → PowerSeries.coeff k (poleSeries ι U'⁻¹) =
      PowerSeries.coeff k (poleSeries ι U')⁻¹ := fun k hk =>
    poleSeries_inv_le ι U' h0 w hU hUi hk
  have hq : ∀ l j : Fin (w + 1), PowerSeries.constantCoeff (q l j) =
      if (j : ℕ) ≤ l then PowerSeries.coeff ((l : ℕ) - j) (poleSeries ι U'⁻¹) else 0 := by
    intro l j
    rw [const_pole_matrix ι U' q hQ l j, mulMat_apply]
  simp only [hω, hq]
  rw [← row_sum_identity]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hjl : (j : ℕ) ≤ l
  · rw [if_pos hjl, if_pos hjl, hV _ (by have := l.2; omega)]
  · rw [if_neg hjl, if_neg hjl]

/-- **`Π_+ = Π_−`**: the products of the two occurrences agree through degree `w` when `G_C` is
common (`Ucp · Ucp'` agree through degree `w`); the exterior gauges swap between the readings. -/
theorem Pi_eq {w : ℕ} (Ū Ū' Cp Cp' Cm Cm' : PowerSeries KK)
    (hG : ∀ n ≤ w, PowerSeries.coeff n (Cp * Cp') = PowerSeries.coeff n (Cm * Cm'))
    (colp colm rowp rowm : Fin (w + 1) → KK)
    (hcp : ∀ i : Fin (w + 1), colp i = PowerSeries.coeff (i : ℕ) (Ū⁻¹ * Cp))
    (hrp : ∀ j : Fin (w + 1), rowp j = PowerSeries.coeff (w - (j : ℕ)) (Cp' * Ū'⁻¹))
    (hcm : ∀ i : Fin (w + 1), colm i = PowerSeries.coeff (i : ℕ) (Ū'⁻¹ * Cm))
    (hrm : ∀ j : Fin (w + 1), rowm j = PowerSeries.coeff (w - (j : ℕ)) (Cm' * Ū⁻¹))
    (k : Fin (w + 1)) : prodCoeff colp rowp k = prodCoeff colm rowm k := by
  have e1 : colp = fun i : Fin (w + 1) => PowerSeries.coeff (i : ℕ) (Ū⁻¹ * Cp) := funext hcp
  have e2 : rowp = fun j : Fin (w + 1) => PowerSeries.coeff (w - (j : ℕ)) (Cp' * Ū'⁻¹) :=
    funext hrp
  have e3 : colm = fun i : Fin (w + 1) => PowerSeries.coeff (i : ℕ) (Ū'⁻¹ * Cm) := funext hcm
  have e4 : rowm = fun j : Fin (w + 1) => PowerSeries.coeff (w - (j : ℕ)) (Cm' * Ū⁻¹) :=
    funext hrm
  have hk : (k : ℕ) ≤ w := Nat.lt_succ_iff.mp k.2
  rw [e1, e2, e3, e4, prodCoeff_series _ _ hk, prodCoeff_series _ _ hk]
  have f1 : Ū⁻¹ * Cp * (Cp' * Ū'⁻¹) = (Cp * Cp') * (Ū⁻¹ * Ū'⁻¹) := by ring
  have f2 : Ū'⁻¹ * Cm * (Cm' * Ū⁻¹) = (Cm * Cm') * (Ū⁻¹ * Ū'⁻¹) := by ring
  rw [f1, f2]
  exact coeff_mul_congr (B := (k : ℕ) + 1) (fun n hn => hG n (by omega)) (fun _ _ => rfl)
    (by omega)

/-- **`G_C` common to the two components, at the pole.**  For Schur-equal profiles `P`, `P'` (the
spanning components of the two readings) the products `Ucp · Ucp'` of the pole-value series of
`U_C` and `U_{C*}` agree through degree `span P`, if the coefficients are regular. -/
theorem G_pole_eq {r : ℕ} (P P' : Profile (r + 1)) (hS : P.schur = P'.schur)
    (ι : LambdaField →+* LaurentSeries KK) (hm : Prof.span P' = Prof.span P)
    (h1 : ∀ n ≤ Prof.span P, Regular (ι (PowerSeries.coeff n
      (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries))))
    (h2 : ∀ n ≤ Prof.span P, Regular (ι (PowerSeries.coeff n
      (unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries))))
    (h3 : ∀ n ≤ Prof.span P, Regular (ι (PowerSeries.coeff n
      (unitU (Prof.span P) (hm ▸ Prof.properPaddedInverse P') jtSeries))))
    (h4 : ∀ n ≤ Prof.span P, Regular (ι (PowerSeries.coeff n
      (unitU (Prof.span P) (antiT (hm ▸ Prof.properPaddedInverse P')) jtSeries)))) :
    ∀ n ≤ Prof.span P,
      PowerSeries.coeff n (poleSeries ι (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) *
        poleSeries ι (unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)) =
      PowerSeries.coeff n (poleSeries ι (unitU (Prof.span P) (hm ▸ Prof.properPaddedInverse P') jtSeries) *
        poleSeries ι (unitU (Prof.span P) (antiT (hm ▸ Prof.properPaddedInverse P')) jtSeries)) := by
  obtain ⟨hm', hG, -⟩ := common_values_of_schur_eq P P' hS
  intro n hn
  rw [← poleSeries_mul_le ι _ _ (Prof.span P) h1 h2 hn,
    ← poleSeries_mul_le ι _ _ (Prof.span P) h3 h4 hn, coeff_poleSeries, coeff_poleSeries]
  have := hG n hn
  unfold gOf at this
  rw [mul_comm (unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries),
    mul_comm (unitU (Prof.span P) (antiT (hm ▸ Prof.properPaddedInverse P')) jtSeries)] at this
  rw [this]

end SkewRestorationClock.Operators
