/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSectorSp
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailLiveCornerBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpanningValues
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpanningWords
import SkewRestorationBash.Exit.RibbonOrdinaryAsymLowerHH5
import SkewRestorationBash.Exit.RibbonOrdinaryAsymLiveCorner
import SkewRestorationBash.Exit.RibbonOrdinaryAsymCornerBits
import SkewRestorationBash.OrdinaryOneTailEntrance
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWCut
import SkewRestorationBash.Exit.RibbonOrdinaryAsymReflect

/-!
TODO-COPIED: hand-written spanning-zero version of `Exit/RibbonOrdinaryAsymSourceBits.lean`
(phases `(s,t)` with `s < w`, `0 < t`, native zero board spanning, bundled as `TwoTailSectorSp`).
The zero-bit corner of the source is the pole of the spanning zero board, not zero, so the corner
bit is the live-pole predicate `ttCornerBit`.
-/

/-!
# Source live-pole corner bits, spanning-zero sector

At a pin of the source outer the top corner of the band is the pole of the mark when the coarse
bit is live and the different pole of the spanning zero board otherwise.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing
open SkewCoframeRigidity.Coframe (CohField)
open SkewRibbonPeriod (betaX betaY)

/-- The live-pole corner bits of the source are its coarse-step bits, in both directions. -/
theorem tts_sourceCornerBitsAreLive_of_lower {F : Diagram} {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hF : IsConnectedSkew F) (hNF : span F = N + 1)
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width)
    (cF : OrdinaryRibbonGridCuts F (span χ.D) χ.ω.period.toNat χ.ω.width)
    (cFr : OrdinaryRibbonGridCuts (rotate F) (span χ.D) χ.ω.period.toNat χ.ω.width) :
    TTSourceCornerBitsAreLive χ.ω.W F χ.D hF hNF χ.ω.period.toNat χ.ω.width (span χ.D) := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hp : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  obtain ⟨v, hv⟩ := hχ.2.1
  have ht : F = translate v (χ.ω.compose χ.D) := hv
  have hF0 : IsConnectedSkew (χ.ω.compose χ.D) := hω.1.isConnectedSkew_compose hχ.1.1
  have hNF0 : span (χ.ω.compose χ.D) = N + 1 := by rwa [ht, span_translate] at hNF
  obtain ⟨-, cF0, cFr0⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hχ.1.1 hI
  obtain ⟨hZc, hZs, hZr, hZcol⟩ := spZ_spec χ.ω s t hTT.2.2
  have hcorner := fun j hj hjM => two_tail_source_corner_values_spanning hω hHH hp hχ.1.1 hI hph
    hTT.1 hTT.2.1 hZc hZs hZr hZcol (N := N) (j := j) hj hjM hN hNF0 cF0 cFr0
  have hw : 0 < χ.ω.width := by
    have : (1 : ℤ) ≤ (χ.ω.width : ℤ) := hω.width_pos
    omega
  have hα := ttAlpha_spec hWc hw rfl
  have hsW : s ∈ betaX χ.ω.W := by
    have hc := (ordinary_source_hh_live_contacts hω hχ.1.1 hHH hp hph).1
    rw [SkewRibbonPeriod.mem_betaX_iff_Xw hWc]
    exact ⟨hph.1, by change s ≤ (χ.ω.width : ℤ); exact hph.2.1, hc⟩
  have hne := spanning_zero_monic_ne hWc hZc hZr hsW
  have hdiff : -(noTailPanelMonic (cellProfile (spZ χ.ω s t hTT.2.2)).2)⁻¹ ≠
      -(noTailPanelMonic (cellProfile χ.ω.W).2)⁻¹ := by
    intro h
    exact hne (inv_injective (neg_injective h))
  intro σ k hk hkM
  have e := oneTailBand_translate hF0 v (ht ▸ hF) hNF0 (ht ▸ hNF) σ χ.ω.period.toNat χ.ω.width k
  have h1 := hcorner k hk hkM
  subst ht
  unfold ttReadingCornerBits ttCornerBit
  rw [e]
  have hmon : noTailTopEval χ.ω.width (X - C (ttAlpha χ.ω.W χ.ω.width)) =
      noTailPanelMonic (cellProfile χ.ω.W).2 := hα
  rw [hmon]
  cases σ
  · cases hb : ordinarySourceLiveBit χ.D k
    · have := h1.1
      simp only [hb, Bool.false_eq_true, ite_false] at this
      simp [this, hdiff, sourceBits, hb]
    · have := h1.1
      simp only [hb, ite_true] at this
      simp [this, sourceBits, hb]
  · cases hb : ordinarySourceLiveBit (rotate χ.D) k
    · have := h1.2
      simp only [hb, Bool.false_eq_true, ite_false] at this
      simp [this, hdiff, sourceBits, hb]
    · have := h1.2
      simp only [hb, ite_true] at this
      simp [this, sourceBits, hb]

end SkewRestorationBash
