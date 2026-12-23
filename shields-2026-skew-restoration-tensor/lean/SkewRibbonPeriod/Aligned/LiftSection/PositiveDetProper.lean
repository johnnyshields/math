-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveDetProper.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveDetProper.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveDetProper.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveDetCorner
import SkewRibbonPeriod.Aligned.LiftSection.EmptySection
import SkewRibbonPeriod.Aligned.LiftSection.PositiveContactNonzero

/-!
# Independence of the proper determinant of a row probe from the free series

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:positive-section`, `eq:exact-corner-transport`).

`PositiveProperDet` is the statement that the proper corner of every row probe
`Row_j ∘_η E` (the coefficient of the top pivot `h_{jq+u}` in `Φ_η(h_j)`) is the exact product
`(-1)^{r_j - 1} A^{j-1} Θ C^j B^{j-1}` of polynomials in the generators below `q`, and that its
value at the positive section `H† = L† / G†` equals its value at the raw labels `φ₀`, for all free
series `Y`, `S`.  The raw labels below `q` are unchanged by the section
(`coeff_positiveSectionH_low`), and the corner involves no label of index `q` or above.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- Evaluating at the raw series of `φ₀` is `φ₀`. -/
theorem evalSeries_rawSeries (φ₀ : Lambda →+* K) (f : Lambda) :
    evalSeries (rawSeries φ₀) f = φ₀ f := by
  have : evalSeries (rawSeries φ₀) = φ₀ := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun k => ?_)
    · have := RingHom.ext_rat ((evalSeries (rawSeries φ₀)).comp MvPolynomial.C)
        (φ₀.comp MvPolynomial.C)
      exact congrArg (fun f => f r) this
    · simp only [evalSeries, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, coeff_rawSeries]
      unfold hh hPos
      rw [dif_pos (by simp)]
      rfl
  rw [this]

/-- **The low labels of the positive section are the raw labels.** -/
theorem coeff_positiveSectionH_low {q : ℕ} {hq : q ≠ 0} {τ : ℕ} (hτ : τ ≠ 0)
    {g l Y S H₀ : PowerSeries K}
    (hg : PowerSeries.constantCoeff g = 1) (hY : PowerSeries.constantCoeff Y = 1) (hS : PowerSeries.constantCoeff S = 1)
    (hl : l = sectionLow q H₀ g) {m : ℕ} (hm : m < q) :
    PowerSeries.coeff m (positiveSectionH q hq τ g l Y S) = PowerSeries.coeff m H₀ := by
  have h1 := positiveSectionH_congr (hq := hq) (l := l) hg hτ hY hS
  have h2 : PowerSeries.X ^ q ∣ l * g⁻¹ - H₀ := by
    have hg0 : PowerSeries.constantCoeff g ≠ 0 := by simp [hg]
    have e : l * g⁻¹ - H₀ = (l - H₀ * g) * g⁻¹ := by
      have : g * g⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hg0
      calc l * g⁻¹ - H₀ = l * g⁻¹ - H₀ * (g * g⁻¹) := by rw [this, mul_one]
        _ = _ := by ring
    rw [e]
    refine Dvd.dvd.mul_right ?_ _
    rw [PowerSeries.X_pow_dvd_iff]
    intro k hk
    rw [map_sub, hl, coeff_sectionLow, ite_cond_eq_true _ _ (eq_true hk), sub_self]
  have h3 := dvd_add h1 h2
  rw [sub_add_sub_cancel, PowerSeries.X_pow_dvd_iff] at h3
  have := h3 m hm
  rw [map_sub, sub_eq_zero] at this
  exact this

/-- **The proper determinant of the row probes at the positive section** (statement;
`eq:phi`, `eq:exact-corner-transport`).  For every legal mark and row probe `Row_j ∘_η E`, the top
pivot coefficient of `Φ_η(h_j)` is `(-1)^{r_j - 1} A^{j-1} Θ C^j B^{j-1}`, uses only generators
below the period, and has the same value at every positive section as at the raw labels. -/
def PositiveProperDet : Prop :=
  ∀ (η : MarkedInner) (hη : η.IsLegal) (j : ℕ+),
    pderiv (pv (periodPNat η hη) η.width j) (compositionMap η (MvPolynomial.X j)) =
      (-1 : Lambda) ^ (((rowComposite η j).image Prod.fst).card - 1) *
        (normalizerRow η ^ ((j : ℕ) - 1) *
          (((toCornerMark η).normalTheta (toCornerMark_isLegal hη)) *
            ((toCornerMark η).normalC (toCornerMark_isLegal hη)) ^ (j : ℕ) *
            ((toCornerMark η).normalB (toCornerMark_isLegal hη)) ^ ((j : ℕ) - 1))) ∧
    IsBelow η.period.toNat
      (pderiv (pv (periodPNat η hη) η.width j) (compositionMap η (MvPolynomial.X j))) ∧
    ∀ (K : Type) (_ : Field K) (_ : CharZero K) (φ₀ : Lambda →+* K) (hq : η.period.toNat ≠ 0)
      (τ : ℕ) (g l Y S : PowerSeries K), τ ≠ 0 → PowerSeries.constantCoeff g = 1 → PowerSeries.constantCoeff Y = 1 →
      PowerSeries.constantCoeff S = 1 → l = sectionLow η.period.toNat (rawSeries φ₀) g →
      evalSeries (positiveSectionH η.period.toNat hq τ g l Y S)
          (pderiv (pv (periodPNat η hη) η.width j) (compositionMap η (MvPolynomial.X j))) =
        φ₀ (pderiv (pv (periodPNat η hη) η.width j) (compositionMap η (MvPolynomial.X j)))

theorem positiveProperDet : PositiveProperDet := by
  intro η hη j
  refine ⟨pderiv_compositionMap_X hη j, pderiv_compositionMap_X_isBelow hη j, ?_⟩
  intro K _ _ φ₀ hq τ g l Y S hτ hg hY hS hl
  rw [← evalSeries_rawSeries φ₀]
  exact evalSeries_eq_of_isBelow (pderiv_compositionMap_X_isBelow hη j)
    (fun m _ hm => coeff_positiveSectionH_low hτ hg hY hS hl hm)

end SkewRibbonPeriod
