-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/FixedBlockUnitPt.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/FixedBlockUnitPt.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/FixedBlockUnitPt.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.ReturnedChart

/-!
# The fixed block is a unit when its constant block is nonvanishing at a point

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`: over a ring `R`
with a map `φ` to a field in which every element not killed by `φ` is a unit, the determinant of
the fixed block `D(u)` is a unit as soon as the determinant of its constant block does not vanish
at `φ`.

* `isUnit_fixedBlock_det_of_spec`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial

variable {R F : Type*} [CommRing R] [Field F] {k : ℕ}

theorem isUnit_fixedBlock_det_of_spec (φ : R →+* F) (hunit : ∀ x : R, φ x ≠ 0 → IsUnit x)
    (hR : ℤ → R) (r : ℕ) (B₀ C₀ : Fin k → ℤ)
    (hdet : (Matrix.of fun b c : Fin k => φ (hR (B₀ b - C₀ c))).det ≠ 0) :
    IsUnit (fixedBlock hR r B₀ C₀).det := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  apply hunit
  have h1 : PowerSeries.constantCoeff (fixedBlock hR r B₀ C₀).det =
      (Matrix.of fun b c : Fin k => hR (B₀ b - C₀ c)).det := by
    rw [RingHom.map_det]
    congr 1
    ext b c
    simp [fixedBlock, respSeries]
  rw [h1, RingHom.map_det]
  convert hdet using 2
  ext b c
  simp

end SkewRibbonRecognition.Comparison
