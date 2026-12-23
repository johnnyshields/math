/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymSourceBits

/-!
# The corner values of the source at an interior pin

At an interior pin of either reading of the source of a two-tail mark with a spanning zero board,
the top corner of the band is the pole of the mark when the coarse bit is live and the pole of the
spanning zero board when it is not.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing
open SkewCoframeRigidity.Coframe (CohField)

/-- **The source corner values.** -/
theorem tts_source_corner_values {F : Diagram} {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hF : IsConnectedSkew F) (hNF : span F = N + 1)
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width) {k : ℕ} (hk : 0 < k)
    (hkM : k < span χ.D) :
    oneTailBand (oneTailOriginalRead F hF hNF false) χ.ω.period.toNat χ.ω.width k 0
        (Fin.last χ.ω.width) =
      (if ordinarySourceLiveBit χ.D k then -(noTailPanelMonic (cellProfile χ.ω.W).2)⁻¹
        else -(noTailPanelMonic (cellProfile (spZ χ.ω s t hTT.2.2)).2)⁻¹) ∧
    oneTailBand (oneTailOriginalRead F hF hNF true) χ.ω.period.toNat χ.ω.width k 0
        (Fin.last χ.ω.width) =
      (if ordinarySourceLiveBit (rotate χ.D) k then -(noTailPanelMonic (cellProfile χ.ω.W).2)⁻¹
        else -(noTailPanelMonic (cellProfile (spZ χ.ω s t hTT.2.2)).2)⁻¹) := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hp : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  obtain ⟨v, hv⟩ := hχ.2.1
  have ht : F = translate v (χ.ω.compose χ.D) := hv
  have hF0 : IsConnectedSkew (χ.ω.compose χ.D) := hω.1.isConnectedSkew_compose hχ.1.1
  have hNF0 : span (χ.ω.compose χ.D) = N + 1 := by rwa [ht, span_translate] at hNF
  obtain ⟨-, cF0, cFr0⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hχ.1.1 hI
  obtain ⟨hZc, hZs, hZr, hZcol⟩ := spZ_spec χ.ω s t hTT.2.2
  have h := two_tail_source_corner_values_spanning hω hHH hp hχ.1.1 hI hph hTT.1 hTT.2.1 hZc hZs
    hZr hZcol (N := N) (j := k) hk hkM hN hNF0 cF0 cFr0
  have e0 := oneTailBand_translate hF0 v (ht ▸ hF) hNF0 (ht ▸ hNF) false χ.ω.period.toNat
    χ.ω.width k
  have e1 := oneTailBand_translate hF0 v (ht ▸ hF) hNF0 (ht ▸ hNF) true χ.ω.period.toNat
    χ.ω.width k
  subst ht
  rw [e0, e1]
  exact h

end SkewRestorationBash
