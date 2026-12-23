/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpOtherCorner
import SkewRestorationBash.Exit.RibbonOrdinaryAsymPairSumChain
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymCornerBits
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymCornerProps

/-!
# The two single-live pins of the mate

One asymmetric reflected source pair puts a pin where exactly the forward reading of the mate is
live, and a pin where exactly the turned reading is live.  At the first the turned corner is the
pole of the spanning zero board, at the second the forward one.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **The two single-live pins.** -/
theorem tts_mixed_pins {χ : Chart} {s t : ℤ} {N : ℕ} {H : Diagram}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D))
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2) :
    ∃ kf kt : ℕ,
      (0 < kf ∧ kf < span χ.D ∧
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width kf 0
          (Fin.last χ.ω.width) = -(noTailTopEval χ.ω.width (X - C α))⁻¹ ∧
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width kf 0
          (Fin.last χ.ω.width) = -(noTailPanelMonic (cellProfile (spZ χ.ω s t hTT.2.2)).2)⁻¹) ∧
      (0 < kt ∧ kt < span χ.D ∧
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width kt 0
          (Fin.last χ.ω.width) = -(noTailPanelMonic (cellProfile (spZ χ.ω s t hTT.2.2)).2)⁻¹ ∧
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width kt 0
          (Fin.last χ.ω.width) = -(noTailTopEval χ.ω.width (X - C α))⁻¹) := by
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hEq
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by rw [← hNF]; exact hSF
  have hSrc : TTSourceCornerBitsAreLive χ.ω.W (χ.ω.compose χ.D) χ.D hF hNF χ.ω.period.toNat
      χ.ω.width (span χ.D) :=
    tts_sourceCornerBitsAreLive_of_lower hχ hW hHH hI hph hTT hF hNF hN cF cFr
  have hm := (tts_ordinary_cornerBits_match χ.ω.W hF hH hEq hNF hNH hN hw0 hpw cF cFr cH cHr).congr_source
    (fun σ k hk hkM => hSrc σ k hk hkM)
  have hreflM := tts_cornerBits_reflect_of_cornerReflection χ.ω.W
    (ordinaryCornerReflection_of_grid hH hNH hN hw0 hpw cH cHr)
  have hAs' : sourceBits χ.D false j ≠ sourceBits χ.D true j := by
    simpa [sourceBits] using hAs
  have hneM : ttReadingCornerBits χ.ω.W (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width
      false j ≠
      ttReadingCornerBits χ.ω.W (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width true j := by
    rcases hm j hj hjM with h | h
    · rw [h, h]; exact hAs'
    · rw [h, h]; simpa using hAs'.symm
  obtain ⟨⟨kf, hkf, hkfM, hbf, hbf'⟩, ⟨kt, hkt, hktM, hbt, hbt'⟩⟩ :=
    single_live_pins hreflM hj hjM hneM
  have hωL : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hωL.nonemptyMark.2.1
  have hαt : α = ttAlpha χ.ω.W χ.ω.width := root_unique hw0 hα (ttAlpha_spec hWc hw0 rfl)
  have hcorner : ∀ σ k, ttReadingCornerBits χ.ω.W (oneTailOriginalRead H hH hNH)
      χ.ω.period.toNat χ.ω.width σ k = true ↔
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k 0
        (Fin.last χ.ω.width) = -(noTailTopEval χ.ω.width (X - C α))⁻¹ := by
    intro σ k
    unfold ttReadingCornerBits ttCornerBit
    rw [← hαt]
    exact decide_eq_true_iff
  have hdiffAt : ∀ k, 0 < k → k < span χ.D →
      ttReadingCornerBits χ.ω.W (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width
        false k ≠ ttReadingCornerBits χ.ω.W (oneTailOriginalRead H hH hNH) χ.ω.period.toNat
        χ.ω.width true k →
      ordinarySourceLiveBit χ.D k ≠ ordinarySourceLiveBit (rotate χ.D) k := by
    intro k hk hkM hne hs
    apply hne
    rcases hm k hk hkM with h | h
    · rw [h false, h true]; simpa [sourceBits] using hs
    · rw [h false, h true]; simpa [sourceBits] using hs.symm
  obtain ⟨hZc, hZs, -, -⟩ := spZ_spec χ.ω s t hTT.2.2
  let αZ := ttAlpha (spZ χ.ω s t hTT.2.2) χ.ω.width
  have hαZ : noTailTopEval χ.ω.width (X - C αZ) =
      noTailPanelMonic (cellProfile (spZ χ.ω s t hTT.2.2)).2 :=
    ttAlpha_spec hZc hw0 (hZs.trans rfl)
  have hZkf := tts_other_corner hχ hW hHH hI hH hEq hph hTT hF hNF hNH hkf hkfM
    (hdiffAt kf hkf hkfM (by rw [hbf, hbf']; simp)) α αZ hα hαZ false ((hcorner false kf).mp hbf)
  have hZkt := tts_other_corner hχ hW hHH hI hH hEq hph hTT hF hNF hNH hkt hktM
    (hdiffAt kt hkt hktM (by rw [hbt, hbt']; simp)) α αZ hα hαZ true ((hcorner true kt).mp hbt)
  exact ⟨kf, kt, ⟨hkf, hkfM, (hcorner false kf).mp hbf, by simpa using hZkf⟩,
    ⟨hkt, hktM, by simpa using hZkt, (hcorner true kt).mp hbt⟩⟩

end SkewRestorationBash
