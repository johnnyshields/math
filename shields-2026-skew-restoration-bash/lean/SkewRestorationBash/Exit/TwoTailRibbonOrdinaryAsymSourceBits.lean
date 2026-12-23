/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSourceBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSector
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSourceBits
import SkewRestorationBash.Exit.RibbonOrdinaryAsymLowerHH5
import SkewRestorationBash.Exit.RibbonOrdinaryAsymLiveCorner
import SkewRestorationBash.Exit.RibbonOrdinaryAsymCornerBits
import SkewRestorationBash.OrdinaryOneTailEntrance
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWCut
import SkewRestorationBash.Exit.RibbonOrdinaryAsymReflect
import SkewRestorationBash.TerminalNativeDictionary

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/RibbonOrdinaryAsymSourceBits.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSector`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# Source corner bits, the live direction

At a pin where the coarse bit of the source outer is live, the window of the source carries the
literal words of the mark, so its top corner is occupied.  The zero direction needs the corner of
a nonspanning window, stated as a proposition.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing
open SkewCoframeRigidity.Coframe (CohField)

-- TODO-COPIED from Exit/RibbonOrdinaryAsymSourceBits.lean, nonspanning-zero two-tail sector.
-- The zero-pin corner is vacant because the native zero board has an internal cut
-- (`two_tail_source_marked_corner`), not because of an end vacancy.

/-- At a zero-bit pin of the forward source, in the nonspanning two-tail sector, the top corner
of the band is vacant. -/
theorem tt_source_zero_pin_corner {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (hTT : TwoTailSector χ.ω s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width)
    (cF : OrdinaryRibbonGridCuts (χ.ω.compose χ.D) (span χ.D) χ.ω.period.toNat χ.ω.width)
    (cFr : OrdinaryRibbonGridCuts (rotate (χ.ω.compose χ.D)) (span χ.D) χ.ω.period.toNat
      χ.ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D) (hz : ordinarySourceLiveBit χ.D j = false) :
    oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
        χ.ω.width j 0 (Fin.last χ.ω.width) = 0 := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hp : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have h := (two_tail_source_corner_values hω hHH hp hχ.1.1 hI hph hTT.1 hTT.2.1 hTT.2.2 hj hjM
    hN hNF cF cFr).1
  simpa only [hz, Bool.false_eq_true, ite_false] using h

/-- In the nonspanning two-tail sector the source's corner bits are its coarse-step bits, in both
directions.  The source is a translate of the composition. -/
theorem tt_sourceCornerBitsAreLive_of_lower {F : Diagram} {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSector χ.ω s t)
    (hF : IsConnectedSkew F) (hNF : span F = N + 1)
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width)
    (cF : OrdinaryRibbonGridCuts F (span χ.D) χ.ω.period.toNat χ.ω.width)
    (cFr : OrdinaryRibbonGridCuts (rotate F) (span χ.D) χ.ω.period.toNat χ.ω.width) :
    SourceCornerBitsAreLive F χ.D hF hNF χ.ω.period.toNat χ.ω.width (span χ.D) := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hp : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  obtain ⟨v, hv⟩ := hχ.2.1
  have ht : F = translate v (χ.ω.compose χ.D) := hv
  have hχ0 : χ.IsSourceMinimal (χ.ω.compose χ.D) :=
    (Chart.isSourceMinimal_translate_iff χ (χ.ω.compose χ.D) v).mp (by rwa [← ht])
  have hF0 : IsConnectedSkew (χ.ω.compose χ.D) := hω.1.isConnectedSkew_compose hχ.1.1
  have hNF0 : span (χ.ω.compose χ.D) = N + 1 := by rwa [ht, span_translate] at hNF
  obtain ⟨-, cF0, cFr0⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hχ.1.1 hI
  have h0 := two_tail_sourceCornerBitsAreLive hχ0 hW hHH hI hph hTT.1 hTT.2.1 hTT.2.2 hF0 hNF0
    hN cF0 cFr0
  intro σ k hk hkM
  have e := oneTailBand_translate hF0 v (ht ▸ hF) hNF0 (ht ▸ hNF) σ χ.ω.period.toNat χ.ω.width k
  have h1 := h0 σ k hk hkM
  subst ht
  unfold readingCornerBits cornerBit at h1 ⊢
  rw [e]
  exact h1

end SkewRestorationBash
