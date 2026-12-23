/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSourceDec
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSourceBand
import SkewRestorationBash.Exit.RibbonOrdinaryAsymChain

/-!
# The source band decomposition from pin independence and one live-minus-zero identity

In each direction the band is one matrix at the live pins and one matrix at the zero pins.  If
in each direction some zero pin and some live pin have bands `Z` and `L` with `L = Z - U` for a
common `U`, the source band decomposition holds with `ZF σ := Z`.
-/

namespace SkewRestorationBash

open SkewGluing
open SkewCoframeRigidity.Coframe (CohField)

/-- The source band decomposition from a zero pin and a live pin in each direction. -/
theorem sourceBandDecomposition_of_pins {F : Diagram} {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew F) (hNF : span F = N + 1)
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width)
    (cF : OrdinaryRibbonGridCuts F (span χ.D) χ.ω.period.toNat χ.ω.width)
    (cFr : OrdinaryRibbonGridCuts (rotate F) (span χ.D) χ.ω.period.toNat χ.ω.width)
    (U : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
    (hpins : ∀ σ : Bool, ∃ k₀ k₁ : ℕ, 0 < k₀ ∧ k₀ < span χ.D ∧ 0 < k₁ ∧ k₁ < span χ.D ∧
      sourceBits χ.D σ k₀ = false ∧ sourceBits χ.D σ k₁ = true ∧
      oneTailBand (oneTailOriginalRead F hF hNF σ) χ.ω.period.toNat χ.ω.width k₁ =
        oneTailBand (oneTailOriginalRead F hF hNF σ) χ.ω.period.toNat χ.ω.width k₀ - U) :
    ∃ ZF : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField,
      OrdinarySourceBandDecomposition hF hNF (span χ.D) χ.ω.period.toNat χ.ω.width U ZF
        (sourceBits χ.D) := by
  choose k₀ k₁ h0 h0M h1 h1M hb0 hb1 hdiff using hpins
  refine ⟨fun σ => oneTailBand (oneTailOriginalRead F hF hNF σ) χ.ω.period.toNat χ.ω.width (k₀ σ),
    fun σ k hk hkM => ⟨fun hbk => ?_, fun hbk => ?_⟩⟩
  · -- a live pin: the band is the live band, which is the zero band minus `U`
    have heq : oneTailBand (oneTailOriginalRead F hF hNF σ) χ.ω.period.toNat χ.ω.width k =
        oneTailBand (oneTailOriginalRead F hF hNF σ) χ.ω.period.toNat χ.ω.width (k₁ σ) := by
      cases σ
      · exact source_band_eq_of_bits hχ hW hHH hI hph hF hNF hN cF hk hkM (h1 false) (h1M false)
          (by simpa [sourceBits] using hbk.trans (hb1 false).symm)
      · exact source_turned_band_eq_of_bits hχ hW hHH hI hph hF hNF hN cFr hk hkM (h1 true)
          (h1M true) (by simpa [sourceBits] using hbk.trans (hb1 true).symm)
    rw [heq, hdiff σ]
  · have heq : oneTailBand (oneTailOriginalRead F hF hNF σ) χ.ω.period.toNat χ.ω.width k =
        oneTailBand (oneTailOriginalRead F hF hNF σ) χ.ω.period.toNat χ.ω.width (k₀ σ) := by
      cases σ
      · exact source_band_eq_of_bits hχ hW hHH hI hph hF hNF hN cF hk hkM (h0 false) (h0M false)
          (by simpa [sourceBits] using hbk.trans (hb0 false).symm)
      · exact source_turned_band_eq_of_bits hχ hW hHH hI hph hF hNF hN cFr hk hkM (h0 true)
          (h0M true) (by simpa [sourceBits] using hbk.trans (hb0 true).symm)
    exact heq

end SkewRestorationBash
