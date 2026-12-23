/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/PoleForeignRegular.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.PoleForeign
import SkewRestorationClock.Operators.GaugeRegular
import SkewRestorationClock.Operators.SourceBlock

/-!
# A head of another color is regular at the pole

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`): "The initial input evaluated at this pole is therefore the actual
intrinsic input ... all allowed child coefficients are nonzero there", in the form used when the
two readings of a spanning mate head carry different colors.

At the pole of one color, the full padded inverse of a profile `P'` whose Schur function has a
nonzero value there (a color not associate to the pole's) has regular entries
(`fullPadded_regular_foreign`): `L + χ⁻¹ U ⊗ U^*` with `L`, `U`, `U^*` regular (the proper square
has determinant free of the pole letter) and `χ⁻¹ = ∂s/s` regular since `s` has a nonzero value.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries Matrix HahnSeries

/-- A quotient of two regular series with nonzero constant coefficient of the denominator is
regular. -/
theorem regular_div_of_ne_zero {f g : LaurentSeries KK} (hf : Regular f) (hg : Regular g)
    (h0 : g.coeff 0 ≠ 0) : Regular (f / g) := by
  obtain ⟨φ, rfl⟩ := hf
  obtain ⟨γ, rfl⟩ := hg
  have hc : ((HahnSeries.ofPowerSeries ℤ KK) γ).coeff 0 = PowerSeries.constantCoeff γ := by
    have := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (R := KK) γ 0
    simpa using this
  have hγ : PowerSeries.constantCoeff γ ≠ 0 := by rwa [← hc]
  have hg0 : (HahnSeries.ofPowerSeries ℤ KK γ) ≠ 0 := fun h => h0 (by rw [h]; simp)
  have hinv : (HahnSeries.ofPowerSeries ℤ KK γ)⁻¹ = HahnSeries.ofPowerSeries ℤ KK γ⁻¹ := by
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, PowerSeries.inv_mul_cancel γ hγ, map_one]
  rw [div_eq_mul_inv, hinv, ← map_mul]
  exact ⟨_, rfl⟩

/-- **The inverse terminal Schur complement of a profile of another color is regular at the
pole.** -/
theorem chi_inv_regular_foreign {n : ℕ} (P' : Profile n) {w : ℕ} (hw0 : 0 < w)
    (hs' : Prof.span P' = w) (ι : LambdaField →+* LaurentSeries KK) (c : KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom ⟨w, hw0⟩ c p)
    (hnz : (ι (algebraMap Lambda LambdaField P'.schur)).coeff 0 ≠ 0) :
    Regular ((ι (coeff w (valueV w (hs' ▸ Prof.properPaddedInverse P') jtSeries)))⁻¹) := by
  subst hs'
  have e : (ι (coeff (Prof.span P') (valueV (Prof.span P') (Prof.properPaddedInverse P')
      jtSeries)))⁻¹ =
      ι (algebraMap Lambda LambdaField (MvPolynomial.pderiv (⟨Prof.span P', hw0⟩ : ℕ+) P'.schur)) /
        ι (algebraMap Lambda LambdaField P'.schur) := by
    rw [chi_value P' hw0]
    simp only [map_div₀]
    exact inv_div (α := LaurentSeries KK) _ _
  show Regular ((ι (coeff (Prof.span P') (valueV (Prof.span P') (Prof.properPaddedInverse P')
      jtSeries)))⁻¹)
  rw [e]
  refine regular_div_of_ne_zero ?_ ?_ hnz
  · erw [hι]; exact regular_of_expand _ _ _
  · erw [hι]; exact regular_of_expand _ _ _

/-- **The full padded inverse of a profile of another color is regular at the pole.** -/
theorem fullPadded_regular_foreign {n : ℕ} (P' : Profile n) {w : ℕ} (hw0 : 0 < w)
    (hs' : Prof.span P' = w) (ι : LambdaField →+* LaurentSeries KK) (c : KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom ⟨w, hw0⟩ c p)
    (hnz : (ι (algebraMap Lambda LambdaField P'.schur)).coeff 0 ≠ 0) (i j : Fin (w + 1)) :
    Regular (ι ((hs' ▸ Prof.fullPaddedInverse P') i j)) := by
  subst hs'
  have hjt : ∀ k : ℕ, Regular (ι (coeff k jtSeries)) := regular_jt_coeff ι _ c hι
  have hL := Prof.isPaddedInverse_properPaddedInverse P'
  have hLreg := paddedInv_regular_window hw0 ι c hι hL (Prof.properPadded_zero_notMem P')
  obtain ⟨hAt, h0t, -⟩ := board_antiT hL (Prof.properPadded_zero_notMem P')
    (Prof.properPadded_last_notMem P')
  have hLareg := paddedInv_regular_window hw0 ι c hι hAt h0t
  have hχ := chi_inv_regular_foreign P' hw0 rfl ι c hι hnz
  show Regular (ι (Prof.fullPaddedInverse P' i j))
  rw [Prof.fullPaddedInverse_eq_border, map_add, map_mul, map_mul, map_inv₀]
  refine Regular.add (hLreg _ _) (Regular.mul (Regular.mul hχ ?_) ?_)
  · simp only [coeffVec_apply]
    exact regular_unitU ι _ jtSeries hLreg (fun k => hjt k) _ (Fin.is_lt _)
  · simp only [coeffVec_apply]
    exact regular_unitU ι _ jtSeries hLareg (fun k => hjt k) _ (Fin.is_lt _)

end SkewRestorationClock.Operators
