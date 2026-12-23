-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplFineRowGen.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplFineRowGen.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplFineRowGen.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplRowTerminalOne
import SkewRibbonRecognition.Comparison.SplFineAlias
import SkewRibbonRecognition.Comparison.FineWeight

/-!
# The fine response at an arbitrary position

The zero-coordinate, coherent-degree and weight facts of `fineF` (stated for an outside input) for
the response `coeffZ n (kindF κ (alphabet (fineH L t)) r s δ B₀ C₀ i)` at an arbitrary position `i`,
which is how the row record `[u^n] L_β` is read (`rowRecord_eq_coeffZ`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial PowerSeries

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgSFRG {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData} {k : ℕ} {s t : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ}

theorem partialField_kindF_of_zero
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (c : FineCoords L) (h1 : c ∉ eulerSet L) (h2 : c ∉ gSet L t) (n i : ℤ) (κ : Bool) :
    partialField c (coeffZ n (kindF κ (alphabet (fineH L t)) L.μ.period.toNat s δ B₀ C₀ i)) = 0 := by
  have hz := serDer_partialField_fineH_zero (t := t) c h1 h2
  have hz' : ∀ m, partialField c (alphabet (fineH L t) m) = 0 := fun m => by
    rw [der_alphabet_of_serDer (partialField c) (fineH L t) 0 0 (by rw [hz]; simp) m]
    simp [alphabet]
  rw [der_coeffZ, serDer_kindF_zero _ _ hz' _ _ _ _ _ _ hD]
  simp [coeffZ]

theorem fineEuler_kindF_true
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det) (n i : ℤ) :
    fineEuler L (coeffZ n (kindF true (alphabet (fineH L t)) L.μ.period.toNat s δ B₀ C₀ i)) = 0 := by
  rw [der_coeffZ, serDer_kindF_euler (fineEuler L) _ (fineEuler_alphabet_fineH t) _
    L.μ.period.toNat s δ B₀ C₀ hD]
  simp [coeffZ]

theorem fineWeight_kindF
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det) (n i : ℤ)
    (κ : Bool) :
    fineWeight L t (coeffZ n (kindF κ (alphabet (fineH L t)) L.μ.period.toNat s δ B₀ C₀ i))
      = (((s : ℤ) - (i - δ) + L.μ.period.toNat * n : ℤ) : CoordField (FineCoords L)) *
          coeffZ n (kindF κ (alphabet (fineH L t)) L.μ.period.toNat s δ B₀ C₀ i) :=
  der_coeffZ_of_weight _ L.μ.period.toNat _ _
    (serDerW_kindF _ _ (fineWeight_alphabet_fineH t) _ _ _ _ _ _ hD _) n

end SkewRibbonRecognition.Comparison
