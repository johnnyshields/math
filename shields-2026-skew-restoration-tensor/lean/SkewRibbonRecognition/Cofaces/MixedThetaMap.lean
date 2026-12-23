-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedThetaMap.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedThetaMap.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedThetaMap.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.ResponseMap
import SkewRibbonRecognition.Comparison.ReturnedChart

/-!
# The mixed contact residual commutes with a ring homomorphism of the coefficients

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-whole-gradient` (evaluating the
wave ring at the base point): `Θ_β` of the mapped alphabet is the image of `Θ_β`.

* `mixedEll_map`, `mixedTheta_map`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

variable {K K' : Type*} [CommRing K] [CommRing K'] (φ : K →+* K') {k : ℕ}

theorem mixedEll_map (h : ℤ → K) (r : ℕ) (B₀ C₀ : Fin k → ℤ) (σ : Fin k)
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (b : Fin k) :
    mixedEll (fun m => φ (h m)) r B₀ C₀ σ b = PowerSeries.map φ (mixedEll h r B₀ C₀ σ b) := by
  unfold mixedEll
  rw [fixedBlock_map, ← map_nonsing_inv (PowerSeries.map φ) _ hD]
  rfl

theorem mixedTheta_map (h : ℤ → K) (r : ℕ) (B₀ C₀ : Fin k → ℤ) (σ : Fin k)
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (β : ℤ) :
    mixedTheta (fun m => φ (h m)) r B₀ C₀ σ β
      = PowerSeries.map φ (mixedTheta h r B₀ C₀ σ β) := by
  unfold mixedTheta
  simp only [mixedEll_map φ h r B₀ C₀ σ hD, map_sum, map_mul, respSeries_map]

end SkewRibbonRecognition.Comparison
