-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplRowTerminal.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplRowTerminal.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplRowTerminal.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplBaselineGrad

/-!
# The terminal gradient of the row record at a landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: `∇T_{M-1} = 0` at `τ = 0`
and `∇T_M = 0` at `τ = 1`, from the cutoff equations, the named inputs and the baseline
identity `BaselineJ` (whose gradient is the baseline gradient: the baseline is an identity of the
chart field and the Jacobi currents are outside constant).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing

variable {L : LandingData}

/-- **`∇T_{M-1} = 0` at `τ = 0`.** -/
theorem rowTerminal_zero (s t r : ℕ) (hr : r = L.μ.period.toNat) {k' : ℕ}
    (B₀ C₀ : Fin k' → ℕ) (β : ℕ) (hM : 3 ≤ L.M) (o : OutIn L)
    (d₀ d₁ : OutIn L → CoordField (LandingCoords L))
    (hCut : ∀ a, 1 ≤ a → a ≤ L.M - 1 → CutoffEq L s t r B₀ C₀ β 0 a o)
    (hPG : ∀ a, 1 ≤ a → a ≤ L.M - 1 →
      PurePGCutoffInput L s t (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) d₀ d₁ a o)
    (hAdj : ∀ a, 1 ≤ a → a ≤ L.M - 1 → AdjacentPrefixInput L s a)
    (hJ1 : jacobiForm (landingArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M 1 = 0)
    (hJ2 : jacobiForm (landingArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M 2 ≠ 0)
    (hBase : BaselineJ (landingArray L s) (landingR L) (landingRecord L s t r B₀ C₀ β) L.M 0) :
    letI : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
    partialField (inCoord L o) (landingRecord L s t r B₀ C₀ β (L.M - 1)) = 0 := by
  letI : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  have heq := rowPotential_heq s t r hr B₀ C₀ β (by omega) o d₀ d₁ hCut hPG hAdj
  exact splTerminalZero (partialField (inCoord L o)) L.M hM
    (fun a => jacobiForm (landingArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M a)
    (fun m => landingRecord L s t r B₀ C₀ β m) (d₀ o) (d₁ o) hJ1 hJ2
    (fun a => partialField_landingJacobi s o a) heq
    (by rw [baselineJ_zero_range _ _ _ L.M hM hBase hJ1, map_zero])

end SkewRibbonRecognition.Comparison
