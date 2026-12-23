/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymPairSumChain
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpOtherCorner
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSectorSp
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailLiveCornerBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpanningCalibration
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailReferenceProducts
import SkewRestorationBash.Exit.TwoTailSpMateSingleLiveWords
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymSourceBits
import SkewRestorationBash.Exit.TwoTailSpMateSinglePinBand
import SkewRestorationBash.Exit.TwoTailSpMateLiveRowPoly
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymSourceCleared
import SkewRestorationBash.Exit.RibbonOrdinaryAsymPairSum

/-!
TODO-COPIED: the first two theorems of `Exit/RibbonOrdinaryAsymPairSumChain.lean` in the
spanning-zero two-tail sector (phases `(s,t)`, bundled as `TwoTailSectorSp`); the corner bits are the
live-pole bits `ttReadingCornerBits`, and the corner of the non-live head is the pole of the zero board.
-/

/-!
# The sum of the mate's live bands

The live band of each reading of the mate is read at a pin where that reading alone is live; the
sum of the two live bands is the sum of the source's, by the live reference sum.
-/

open scoped Matrix BigOperators Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- The centers of the two source caps are the coframes of the mark and of its half-turn. -/
theorem tts_source_center_rel {χ : Chart} {s t : ℤ} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s t) (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2) :
    (∀ i ≤ χ.ω.width, PowerSeries.coeff i (PowerSeries.map positiveRawEmbedding
        (cellPhysicalCoframe (rotate χ.ω.W) : PowerSeries PhysicalCoframeField)) =
      PowerSeries.coeff i (capCenterCoh (rotate (χ.ω.compose χ.D)) χ.ω.width α)) ∧
    (∀ i ≤ χ.ω.width, PowerSeries.coeff i (PowerSeries.map positiveRawEmbedding
        (cellPhysicalCoframe (rotate (rotate χ.ω.W)) : PowerSeries PhysicalCoframeField)) =
      PowerSeries.coeff i (capCenterCoh (χ.ω.compose χ.D) χ.ω.width α)) := by
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  obtain ⟨hM, hw0, hpw, hSF, -, cF, cFr, -, -⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hF rfl
  have hωL : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hωL.nonemptyMark.2.1
  have hWr : IsConnectedSkew (rotate χ.ω.W) := isConnectedSkew_rotate hWc
  have hp2 : 2 ≤ χ.ω.period := by
    have h := hχ.1.two_le_period
    have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := hχ.1.2.2.2.period_toNat_cast
    rw [← hpZ]; exact_mod_cast h
  have hcap : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
    simpa using cF.2 0 (by omega)
  have hcapT : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1) := by
    simpa using cFr.2 0 (by omega)
  have hαr : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile (rotate χ.ω.W)).2 := by
    rw [hα]
    exact (ordinary_no_tail_monic_of_connected_whole_eq hWr hWc span_rotate
      (cellSchur_rotate χ.ω.W)).symm
  let A := OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcap
  let B := OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcapT
  obtain ⟨a, b₀, -, -, hA, hB, -, -⟩ := two_tail_source_cap_flags hωL hHH hp2 hχ.1.1 hph hTT.2.1 hNF A B
  refine ⟨?_, ?_⟩
  · intro i hi
    exact capCenterCoh_coeff B hWr span_rotate α hαr _ _ hB i hi
  · intro i hi
    rw [SkewGluing.rotate_rotate]
    exact capCenterCoh_coeff A hWc rfl α hα _ _ hA i hi

/-- **The sum of the live bands of the mate is the sum of the source's.**  `Lm σ` is the common
live band of the reading `σ` of the mate, and the source's live bands are `ZF σ - U`. -/
theorem tts_mate_live_band_sum {χ : Chart} {s t : ℤ} {N : ℕ} {H : Diagram}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t) (hTT : TwoTailSectorSp χ.ω s t)
    (hshort : s < χ.ω.widthZ)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (r : Fin (χ.ω.width + 1) → Polynomial (markedCapLowerField χ.ω.width))
    (ZF : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
    (hF : IsConnectedSkew (χ.ω.compose χ.D))
    (hdec : ∀ σ k, 0 < k → k < span χ.D → sourceBits χ.D σ k = true →
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ) χ.ω.period.toNat χ.ω.width k =
        ZF σ - poleTensor α r)
    (Lm : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
    (hLm : ∀ σ k, 0 < k → k < span χ.D →
      ttReadingCornerBits χ.ω.W (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width σ k =
        true →
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k = Lm σ) :
    Lm false + Lm true =
      (ZF false - poleTensor α r) + (ZF true - poleTensor α r) := by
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
  have hreflF := tts_cornerBits_reflect_of_cornerReflection χ.ω.W
    (ordinaryCornerReflection_of_grid hF hNF hN hw0 hpw cF cFr)
  have hreflS : ∀ k, 0 < k → k < span χ.D →
      sourceBits χ.D true k = sourceBits χ.D false (span χ.D - k) := by
    intro k hk hkM
    rw [← hSrc true k hk hkM, ← hSrc false (span χ.D - k) (by omega) (by omega)]
    exact hreflF k hk hkM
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
  obtain ⟨⟨pf, hpf, hpfM, hsf, -⟩, ⟨pt, hpt, hptM, hst, -⟩⟩ :=
    single_live_pins hreflS hj hjM hAs'
  -- the corner values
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
  have hdecL := hdec
  -- the pole and the calibration
  have hcapH : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa using cH.2 0 (by omega)
  have hcapHr : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa using cHr.2 0 (by omega)
  -- mate identities
  have hZkf := tts_other_corner hχ hW hHH hI hH hEq hph hTT hF hNF hNH hkf hkfM
    (hdiffAt kf hkf hkfM (by rw [hbf, hbf']; simp)) α αZ hα hαZ false ((hcorner false kf).mp hbf)
  have hZkt := tts_other_corner hχ hW hHH hI hH hEq hph hTT hF hNF hNH hkt hktM
    (hdiffAt kt hkt hktM (by rw [hbt, hbt']; simp)) α αZ hα hαZ true ((hcorner true kt).mp hbt)
  obtain ⟨hmf, -⟩ := tts_mate_single_pin_band hχ hW hHH hI hH hEq hph hTT hshort hNF hNH hj hjM hAs α hα
    hcapH hcapHr hkf hkfM
  obtain ⟨-, hmt⟩ := tts_mate_single_pin_band hχ hW hHH hI hH hEq hph hTT hshort hNF hNH hj hjM hAs α hα
    hcapH hcapHr hkt hktM
  obtain ⟨Lf, hLf, hidf⟩ := hmf ⟨(hcorner false kf).mp hbf, by simpa using hZkf⟩
  obtain ⟨Lt, hLt, hidt⟩ := hmt ⟨by simpa using hZkt, (hcorner true kt).mp hbt⟩
  -- source identities
  obtain ⟨hcf, hct⟩ := tts_source_center_rel hχ hW hHH hI hph hTT hNF α hα
  have hsrcf := tts_source_cleared_live_forward hχ hW hHH hI hph hTT hNF α hα hpf hpfM
    (by simpa [sourceBits] using hsf)
  have hsrct := tts_source_cleared_live_turned hχ hW hHH hI hph hTT hNF α hα hpt hptM
    (by simpa [sourceBits] using hst)
  have hbandF := hdec false pf hpf hpfM hsf
  have hbandT := hdec true pt hpt hptM hst
  -- the words of the four caps
  have z : ∀ (D : Diagram) (hD : IsConnectedSkew D) (hh : χ.ω.width < span D)
      (cut : OrdinaryRibbonGridCuts D (span χ.D) χ.ω.period.toNat χ.ω.width),
      hwd D χ.ω.width = 1 := by
    intro D hD hh cut
    apply (physical_square_cut_after_iff_word_height hD hh).mp
    simpa only [Nat.zero_mul, Nat.zero_add] using cut.2 0 (show 0 < span χ.D by omega)
  have hwF : χ.ω.width < span (χ.ω.compose χ.D) := by
    have := Nat.mul_pos (show 0 < span χ.D by omega) (show 0 < χ.ω.period.toNat by omega)
    omega
  have hwH : χ.ω.width < span H := by rw [hSH]; omega
  have hwFr : χ.ω.width < span (rotate (χ.ω.compose χ.D)) := by rwa [span_rotate]
  have hwHr : χ.ω.width < span (rotate H) := by rwa [span_rotate]
  have hbandpair := ordinary_one_tail_original_band_pair hF hH hEq hNF hNH hN hpw
    (show 0 < span χ.D by omega)
  refine (live_pair_sum_cohfield hF hH hEq hw0 hwF (z _ hF hwF cF)
    (z _ (isConnectedSkew_rotate hF) hwFr cFr) (z _ hH hwH cH)
    (z _ (isConnectedSkew_rotate hH) hwHr cHr) α (balancedRaw_embed_ne_zero hw0 α)
    (Lf := Lf) (Lt := Lt) (Lf' := cellPhysicalCoframe (rotate χ.ω.W))
    (Lt' := cellPhysicalCoframe (rotate (rotate χ.ω.W))) hLf hLt hcf hct
    (I := oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0)
    (J := oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 0)
    (I' := oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
      χ.ω.width 0)
    (J' := oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
      χ.ω.width 0)
    hbandpair (V := Lm false) (W := Lm true) (V' := ZF false - poleTensor α r)
    (W' := ZF true - poleTensor α r) ?_ ?_ ?_ ?_)
  · rw [← hLm false kf hkf hkfM hbf]; exact hidf
  · rw [← hLm true kt hkt hktM hbt]; exact hidt
  · rw [← hbandF]; exact hsrcf
  · rw [← hbandT]; exact hsrct

