/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LiveSitePrivate
import SkewRestorationBash.Exit.ZeroHeadGradient

/-!
# The live-site exit, with the exclusion stated for the cap log-gradient

The first row of the difference of the two zero references of a mapped pair is the logarithmic
gradient of the ratio of the two true cap determinants.  So the marked-band exclusion of
`ribbonOrdinaryOneTailLiveSiteExit_of_excluded` can be stated for that gradient alone: the
hypothesis is `BalancedGradientExcluded` for the cap gradient of the actual caps of \(H\) and its
rotation, and it no longer ranges over arbitrary band decompositions.

**Conditional on `BalancedGradientExcluded` for the cap gradient.**  Intermediate form, not the
delivered closer.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Gradient

/-- The logarithmic gradient, before the unit is specialized, of the ratio of the coherent
determinants of two caps over the raw matrix before the pole, mapped to the physical raws. -/
noncomputable def capLogGradient {w : ℕ} (Ca Cb : OrdinaryGapBoard (rawBeforePole w))
    (q : Fin (w + 1)) : CohField :=
  biasLogGradient (ordinaryPhysicalBiasEval.comp (biasFixUnit w))
    (Ca.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
      (one_tail_raw_before_pole_map w)).toBias.coherentDet
    (Cb.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
      (one_tail_raw_before_pole_map w)).toBias.coherentDet q

/-- **The zero references of a mapped pair differ by the cap log-gradient.**  For a pair of
readings whose zero physical inverses are turns of one another, the first rows of the two
normalized zero references differ by the logarithmic gradient of the ratio of the two true cap
determinants. -/
theorem mapped_pair_zero_gradient {w : ℕ} {α : markedCapLowerField w}
    (Ra Rb : OrdinaryBalancedReading (rawBeforePole w) (ordinaryBalancedRaw w α))
    (hZ : ordinaryCapTurn Rb.zero.physicalInverse = Ra.zero.physicalInverse) (q : Fin (w + 1)) :
    (mappedReading Ra).normalized (mappedReading Ra).zero.physicalInverse 0 q -
        (mappedReading Rb).normalized (mappedReading Rb).zero.physicalInverse 0 q =
      capLogGradient Ra.cap Rb.cap q := by
  have hmap (B : OrdinaryGapBoard (rawBeforePole w)) :
      (B.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).physicalInverse =
          B.physicalInverse.map positiveRawEmbedding :=
    OrdinaryGapBoard.mapBy_physicalInverse _ _ B
  have htZ : ordinaryCapTurn (mappedReading Rb).zero.physicalInverse =
      (mappedReading Ra).zero.physicalInverse := by
    change ordinaryCapTurn ((Rb.zero.mapBy positiveRawEmbedding
        (one_tail_raw_before_pole_map w)).physicalInverse) =
      (Ra.zero.mapBy positiveRawEmbedding (one_tail_raw_before_pole_map w)).physicalInverse
    rw [hmap, hmap, ordinaryCapTurn_map, hZ]
  exact reading_pair_zero_gradient (mappedReading Ra) (mappedReading Rb) htZ q

end Gradient

section Exit

/-- **The one-tail live-site exit, conditional on the exclusion for the cap log-gradient.**  The
hypothesis is the exclusion at the greatest nonzero index of the cap log-gradient of \(H\) and its
rotation: if that gradient has a greatest nonzero index \(B\), then no adjacent private difference
of the first reading changes at offset \(B\) once none changes above it.  Intermediate form,
superseded by `ribbonOrdinaryOneTailLiveSiteExit_unconditional`, which proves the exclusion instead
of assuming it. -/
theorem ribbonOrdinaryOneTailLiveSiteExit_of_gradient_excluded
    (hExcl : ∀ (H : Diagram) (χ : Chart) (N : ℕ) (hH : IsConnectedSkew H) (hNH : span H = N + 1)
      (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
      (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1)),
      BalancedGradientExcluded χ.ω χ.D H hH hNH
        (fun q => capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
          (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard q)) :
    RibbonOrdinaryOneTailLiveSiteExit := by
  apply ribbonOrdinaryOneTailLiveSiteExit_of_private
  intro H χ s₀ N hχ hH hEq hI hW hHH hph hshort hNF hNH hna hlive
  obtain ⟨hM, hw0, -, -, hSH, cF, cFr, cH, cHr⟩ := ordinary_one_tail_original_grid hχ hW hI hH hEq
  have hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 (by omega)
  have hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 (by omega)
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hp : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  obtain ⟨α, hα⟩ := exists_marked_pole hω
  obtain ⟨j₀, hj₀, hjM₀, hlf₀⟩ := hlive
  have hna' : ∀ j, 0 < j → j < span χ.D →
      ordinarySourceLiveBit χ.D j = ordinarySourceLiveBit (rotate χ.D) j := by
    intro j hj hjM
    by_contra hne
    exact hna ⟨j, hj, hjM, hne⟩
  obtain ⟨U, hU, hUw, a, b, hwords₀, hax, hbY, hOB, hOC, hUm, hdis⟩ := live_site_exit_core hχ hW
    hHH hI hH hEq hph hshort hNF hNH α hα hj₀ hjM₀ hlf₀ hna' hd₀ hd₁
  obtain ⟨-, -, -, -, -, -, hZero, -, -⟩ := calibrated_caps_of_mate_flags hχ hW hHH hI hH hEq hph
    hshort hNF hNH α hα hd₀ hd₁ U hU hUw a b hOB hOC hUm
  rcases hdis with hsp | ⟨Ra, Rb, Sa, Sb, X, r, hbands, hup, -, -, -, -, -, -, hcapA, -, -, -,
    hcapB, hturn⟩
  · exact absurd hsp hZero
  refine ordinary_private_stationary_of_marked_bands_gradient hω hp hph hχ.1.1 hI hM hH hEq hNF hNH
    ((mappedReading Ra).normalized (mappedReading Ra).zero.physicalInverse)
    ((mappedReading Rb).normalized (mappedReading Rb).zero.physicalInverse)
    (liveSiteCorrection Ra Rb) X (fun k => eloopBit (ordinarySourceLiveBit χ.D k))
    (fun q => capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
      (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard q)
    (fun q => ?_) hbands hup (hExcl H χ N hH hNH hd₀ hd₁)
  rw [← hcapA, ← hcapB, ← mapped_pair_zero_gradient Ra Rb hturn q]
  rfl

end Exit

end SkewRestorationBash
