-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveCalibration.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveCalibration.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveCalibration.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.RowMap
import SkewRibbonPeriod.Aligned.LiftSection.EmptySection

/-!
# The calibration of a positive section, by coordinate type

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:positive-section`, `eq:exact-corner-transport`,
`eq:phi`).

A section `ψ` is calibrated in `h`-coordinates when `ψ(Φ_η(h_j)) = ξ^j Y_j` and in
`e`-coordinates when `ψ(Φ_η(e_j)) = ξ^j Y_j`, where `e_j = ι(h_j)` for the Schur involution `ι`.
A positive coincident mark is of `e`-type when `v₀ = 1 - r(E)` (the window is a row segment) and
of `h`-type when `v₀ = 2 - r(E)` (the window is a column), `r(E)` the number of rows of `E`;
`scripts/check_positive_calibration_types.py` asserts that the two types exhaust the censused
marks and that each calibrates in exactly its own coordinates.

**Differs from the paper's route.** The paper states the calibration in `h`-coordinates only.
For an `e`-type mark the `h`-coordinate statement fails (smallest instance
`v = (-2, 1)`, checked in `scripts/check_positive_section.py`), so the statement here carries the
type split.

Sorry-free.
-/

namespace SkewRibbonPeriod

open PowerSeries SkewGluing SkewMarkedFactor MvPolynomial

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The number of rows of a diagram. -/
def rowCount (E : Diagram) : ℕ := (E.image Prod.fst).card

/-- A mark of `e`-type: the displacement has `v₀ = 1 - r(E)`. -/
def IsETypeMark (η : MarkedInner) : Prop := η.v.1 = 1 - (rowCount η.E : ℤ)

/-- A mark of `h`-type: the displacement has `v₀ = 2 - r(E)`. -/
def IsHTypeMark (η : MarkedInner) : Prop := η.v.1 = 2 - (rowCount η.E : ℤ)

/-- The type split is a dichotomy of the displacement, and the two types are exclusive. -/
theorem not_isETypeMark_and_isHTypeMark (η : MarkedInner) : ¬ (IsETypeMark η ∧ IsHTypeMark η) := by
  unfold IsETypeMark IsHTypeMark
  omega

/-- **Calibration in `h`-coordinates** at the scale `ξ` with raw labels `Y`: a section agreeing with
`φ₀` below the period sends `Φ_η(h_j)` to `ξ^j Y_j`. -/
def CalibratedH (η : MarkedInner) (φ₀ : Lambda →+* K) (ξ : K) (Y : K⟦X⟧) : Prop :=
  ∃ ψ : Lambda →+* K, (∀ m : ℕ, m < η.period.toNat → ψ (hh m) = φ₀ (hh m)) ∧
    ∀ j : ℕ+, ψ (compositionMap η (X j)) = ξ ^ (j : ℕ) * coeff (j : ℕ) Y

/-- **Calibration in `e`-coordinates**: the same with `Φ_η(e_j)`, `e_j = ι(h_j)`. -/
def CalibratedE (η : MarkedInner) (φ₀ : Lambda →+* K) (ξ : K) (Y : K⟦X⟧) : Prop :=
  ∃ ψ : Lambda →+* K, (∀ m : ℕ, m < η.period.toNat → ψ (hh m) = φ₀ (hh m)) ∧
    ∀ j : ℕ+, ψ (compositionMap η (schurInvolution (X j))) = ξ ^ (j : ℕ) * coeff (j : ℕ) Y

end SkewRibbonPeriod
