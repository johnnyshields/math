-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplFineRowValue.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplFineRowValue.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplFineRowValue.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplFineRowGen
import SkewRibbonRecognition.Comparison.SplFineF0Pin

/-!
# The fine row value from the outside gradient

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, the aliases of the entire
row response `T`: with `E_m = T_m + G'_{(m-τ)r+δ+t}` (`fineE`), if the outside gradient of `E_m`
vanishes for `m ≤ N + 1`, then `E_m = 0` for `m ≤ N`.  The low coordinates are removed by
`partialField_rowRecord_alias` (the numerator and denominator mates), the clock partial by
coherent degree `0`, and the remaining rational constant by its nonzero weight
`(m - τ) r + δ`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial PowerSeries

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgSFRV {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData} {k : ℕ} {s t : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ}

/-- The neutral row record `T_m = [u^m] L_β` of the fine alphabet. -/
noncomputable def fineRec (L : LandingData) (t r s : ℕ) (B₀ C₀ : Fin k → ℤ) (β : ℤ) (m : ℕ) :
    CoordField (FineCoords L) :=
  PowerSeries.coeff m (rowRecordAt (alphabet (fineH L t)) r (s : ℤ) B₀ C₀ β)

/-- The denominator coefficient `G'_z`, `0` for `z < 0`. -/
noncomputable def fineGz (L : LandingData) (t : ℕ) (z : ℤ) : CoordField (FineCoords L) :=
  if 0 ≤ z then (fineBaseG L t).coeff z.toNat else 0

/-- `E_m = T_m + G'_{(m-τ)r+δ+t}`. -/
noncomputable def fineE (L : LandingData) (t r s : ℕ) (δ : ℤ) (B₀ C₀ : Fin k → ℤ) (β : ℤ)
    (τ m : ℕ) : CoordField (FineCoords L) :=
  fineRec L t r s B₀ C₀ β m + fineGz L t (((m : ℤ) - τ) * r + δ + t)

theorem partialField_fineGz_nonG (c : FineCoords L) (hc : c ∉ gSet L t) (z : ℤ) :
    partialField c (fineGz L t z) = 0 := by
  unfold fineGz
  split_ifs
  · exact partial_G_of_not_mem t c hc _
  · exact map_zero _

theorem partialField_fineGz_lowG {k₀ : ℕ} (hk : k₀ ∈ lowGPositions L t) (z : ℤ) :
    partialField (lowGC k₀ : FineCoords L) (fineGz L t z) = if z = (k₀ : ℤ) then 1 else 0 := by
  unfold fineGz
  by_cases hz : 0 ≤ z
  · rw [if_pos hz, partial_G_lowG hk]
    by_cases h : z.toNat = k₀
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  · rw [if_neg hz, map_zero, if_neg (by omega)]

theorem partialField_fineGz_outG (g : OutsideG L.μ.E L.μ.width) (z : ℤ) :
    partialField (outGC g : FineCoords L) (fineGz L t z)
      = if z = (g.val.toNat : ℤ) then 1 else 0 := by
  unfold fineGz
  by_cases hz : 0 ≤ z
  · rw [if_pos hz, partial_G_outG g]
    by_cases h : z.toNat = g.val.toNat
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  · rw [if_neg hz, map_zero, if_neg (by omega)]

theorem fineEuler_fineGz (z : ℤ) : fineEuler L (fineGz L t z) = 0 := by
  unfold fineGz
  split_ifs
  · exact fineEuler_baseG t _
  · exact map_zero _

theorem fineWeight_fineGz (z : ℤ) :
    fineWeight L t (fineGz L t z) = ((z - t : ℤ) : CoordField (FineCoords L)) * fineGz L t z := by
  unfold fineGz
  by_cases hz : 0 ≤ z
  · rw [if_pos hz, fineWeight_baseG]
    congr 2
    omega
  · rw [if_neg hz, map_zero, mul_zero]

end SkewRibbonRecognition.Comparison
