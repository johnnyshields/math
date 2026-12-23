-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplRowTerminalOne.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplRowTerminalOne.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplRowTerminalOne.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplRecordTwist

/-!
# The terminal gradient of the row record at `τ = 1`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: `∇T_M = 0` at `τ = 1`
(`rowTerminal_one`), from the cutoff equations of cutoffs `0 … M - 1` and the baseline.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing

variable {L : LandingData}

/-- The row potential equation in the shape consumed by `cutoff_recursion_one`. -/
theorem rowPotential_heq_one (s t r : ℕ) (hr : r = L.μ.period.toNat) {k' : ℕ}
    (B₀ C₀ : Fin k' → ℕ) (β : ℕ) (hM : 1 ≤ L.M) (o : OutIn L)
    (d₀ d₁ : OutIn L → CoordField (LandingCoords L))
    (hCut : ∀ a, a ≤ L.M - 1 → CutoffEq L s t r B₀ C₀ β 1 a o)
    (hPG : ∀ a, a ≤ L.M - 1 →
      PurePGCutoffInput L s t (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) d₀ d₁ a o)
    (hAdj : ∀ a, a ≤ L.M - 1 → AdjacentPrefixInput L s a) :
    letI : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
    ∀ a, a ≤ L.M - 1 →
      partialField (inCoord L o)
          (∑ m ∈ Finset.range (a + 1),
            jacobiForm (landingArray L s)
              (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M (a + 2 - m) *
              landingRecord L s t r B₀ C₀ β m)
        + jacobiForm (landingArray L s)
            (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M (a + 1) * d₀ o
        + jacobiForm (landingArray L s)
            (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M a * d₁ o = 0 := by
  letI : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  intro a ha
  have h := cutoffEq_row_potential s t r hr B₀ C₀ β 1 a hM o d₀ d₁ (hCut a ha) (hPG a ha)
    (hAdj a ha)
  rw [map_sum]
  have hD : ∀ m ∈ Finset.range (a + 1),
      partialField (inCoord L o) (jacobiForm (landingArray L s)
        (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M (a + 2 - m) *
        landingRecord L s t r B₀ C₀ β m)
      = partialField (inCoord L o) (landingRecord L s t r B₀ C₀ β m) *
        jacobiForm (landingArray L s)
          (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M (a - m + 1 + 1) := by
    intro m hm
    have hm' := Finset.mem_range.mp hm
    rw [Derivation.leibniz, partialField_landingJacobi, smul_zero, add_zero, smul_eq_mul,
      mul_comm, show a - m + 1 + 1 = a + 2 - m by omega]
  rw [Finset.sum_congr rfl hD]
  linear_combination h

/-- **`∇T_M = 0` at `τ = 1`.** -/
theorem rowTerminal_one (s t r : ℕ) (hr : r = L.μ.period.toNat) {k' : ℕ}
    (B₀ C₀ : Fin k' → ℕ) (β : ℕ) (hM : 3 ≤ L.M) (o : OutIn L)
    (d₀ d₁ : OutIn L → CoordField (LandingCoords L))
    (hCut : ∀ a, a ≤ L.M - 1 → CutoffEq L s t r B₀ C₀ β 1 a o)
    (hPG : ∀ a, a ≤ L.M - 1 →
      PurePGCutoffInput L s t (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) d₀ d₁ a o)
    (hAdj : ∀ a, a ≤ L.M - 1 → AdjacentPrefixInput L s a)
    (hJ0 : jacobiForm (landingArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M 0 = 0)
    (hJ1 : jacobiForm (landingArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M 1 = 0)
    (hJ2 : jacobiForm (landingArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M 2 ≠ 0)
    (hBase : BaselineJ (landingArray L s) (landingR L) (landingRecord L s t r B₀ C₀ β) L.M 1) :
    letI : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
    partialField (inCoord L o) (landingRecord L s t r B₀ C₀ β L.M) = 0 := by
  letI : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  have heq := rowPotential_heq_one s t r hr B₀ C₀ β (by omega) o d₀ d₁ hCut hPG hAdj
  exact splTerminalOne (partialField (inCoord L o)) L.M hM
    (fun a => jacobiForm (landingArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M a)
    (fun m => landingRecord L s t r B₀ C₀ β m) (d₀ o) (d₁ o) hJ0 hJ1 hJ2
    (fun a => partialField_landingJacobi s o a) heq
    (by rw [baselineJ_one_range _ _ _ L.M hM hBase, map_zero])

end SkewRibbonRecognition.Comparison
