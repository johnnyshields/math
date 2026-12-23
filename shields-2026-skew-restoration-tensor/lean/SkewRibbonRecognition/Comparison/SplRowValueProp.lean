-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplRowValueProp.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplRowValueProp.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplRowValueProp.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplRowValueOne
import SkewRibbonRecognition.Comparison.LandingBridge

/-!
# `landingRowValue` from the row records

The identity `T_n(H_R) = -fineMap(G'_{(n-τ)r+δ+t})` for `0 ≤ n ≤ M - 1 + τ` is exactly
`landingRowValue` (`RowValue` of the landing's whole alphabet): the denominator coefficient of the
chart is the image of the fine one (`fineMap_fineGz`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial PowerSeries SkewGluing

attribute [local instance] Classical.propDecidable

variable {L : LandingData} {k : ℕ} {s t : ℕ}

theorem fineMap_fineGz (hmix : ¬ L.μ.case.IsMixed) (z : ℤ) :
    fineMap L (fineGz L t z) = if 0 ≤ z then (landingBaseG L s t).coeff z.toNat else 0 := by
  unfold fineGz
  split_ifs with hz
  · rw [← fineMap_baseG L s t hmix, Polynomial.coeff_map]
  · exact map_zero _

/-- **`landingRowValue` from the row records.**  If `T_n(H_R) = -fineMap(G'_{(n-τ)r+δ+t})` for
`0 ≤ n ≤ M - 1 + τ` at the row `β = s - δ + τ r`, with `B₀`, `C₀` the native lists, then the
landing satisfies `ph:row-value`. -/
theorem landingRowValue_of_records (hmix : ¬ L.μ.case.IsMixed)
    (B₀ C₀ : Fin (landingRows L).card → ℕ)
    (hB : (fun b => (B₀ b : ℤ)) = listOf (landingRows L) (landingRows L).card)
    (hC : (fun c => (C₀ c : ℤ)) = listOf (landingColsOrd L t) (landingRows L).card)
    (β τ : ℕ) (hτ : τ = if (s : ℤ) < L.δ then 1 else 0)
    (hβ : (β : ℤ) = (s : ℤ) - L.δ + τ * L.μ.period.toNat)
    (hRec : ∀ n ≤ L.M - 1 + τ,
      landingRecord L s t L.μ.period.toNat B₀ C₀ β n
        = -fineMap L (fineGz L t (((n : ℤ) - τ) * L.μ.period.toNat + L.δ + t))) :
    landingRowValue L s t := by
  unfold landingRowValue RowValue
  dsimp only
  rw [← hτ]
  intro n hn
  have h := hRec n hn
  unfold landingRecord at h
  rw [hB, hC, hβ] at h
  rw [h, fineMap_fineGz (s := s) hmix]

end SkewRibbonRecognition.Comparison
