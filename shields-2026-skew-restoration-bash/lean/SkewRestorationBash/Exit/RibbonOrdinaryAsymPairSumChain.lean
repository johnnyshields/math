/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MateSinglePinBand
import SkewRestorationBash.Exit.MateLiveRowPoly
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSourceCleared
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWeakLiftMate

/-!
# The sum of the mate's live bands

The live band of each reading of the mate is read at a pin where that reading alone is live; the
sum of the two live bands is the sum of the source's, by the live reference sum.
-/

open scoped Matrix BigOperators Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- With reflected bits and one asymmetric pin, each reading has a pin where it alone is live. -/
theorem single_live_pins {b : Bool → ℕ → Bool} {M j : ℕ}
    (hrefl : ∀ k, 0 < k → k < M → b true k = b false (M - k))
    (hj : 0 < j) (hjM : j < M) (hne : b false j ≠ b true j) :
    (∃ k, 0 < k ∧ k < M ∧ b false k = true ∧ b true k = false) ∧
    (∃ k, 0 < k ∧ k < M ∧ b true k = true ∧ b false k = false) := by
  have h1 : b true (M - j) = b false j := by
    rw [hrefl (M - j) (by omega) (by omega)]; congr 1; omega
  have h2 : b true j = b false (M - j) := hrefl j hj hjM
  cases hf : b false j <;> cases ht : b true j
  · exact absurd (hf.trans ht.symm) hne
  · refine ⟨⟨M - j, by omega, by omega, ?_, ?_⟩, ⟨j, hj, hjM, ht, hf⟩⟩
    · rw [← h2]; exact ht
    · rw [h1]; exact hf
  · refine ⟨⟨j, hj, hjM, hf, ht⟩, ⟨M - j, by omega, by omega, ?_, ?_⟩⟩
    · rw [h1]; exact hf
    · rw [← h2]; exact ht
  · exact absurd (hf.trans ht.symm) hne

/-- The shifted raw is nonzero after embedding in the coherent field. -/
theorem balancedRaw_embed_ne_zero {w : ℕ} (hw : 0 < w) (α : markedCapLowerField w) :
    positiveRawEmbedding (ordinaryBalancedRaw w α) ≠ 0 := by
  intro h
  have h0 : ordinaryBalancedRaw w α = 0 := positiveRawEmbedding.injective (by rw [h, map_zero])
  apply Polynomial.X_sub_C_ne_zero α
  apply marked_cap_raw_eval_injective hw
  rw [map_sub, map_zero,
    show markedCapRawEval w X = physicalCoframeLetters w from Polynomial.aeval_X _,
    show markedCapRawEval w (C α) = algebraMap (markedCapLowerField w) PhysicalCoframeField α from
      Polynomial.aeval_C (physicalCoframeLetters w) α]
  exact h0

/-- The centers of the two source caps are the coframes of the mark and of its half-turn. -/
theorem source_center_rel {χ : Chart} {s : ℤ} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s 0)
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
  obtain ⟨a, -, hA, hB, -, -⟩ := ordinary_one_tail_source_cap_flags hωL hHH hp2 hχ.1.1 hph hNF A B
  refine ⟨?_, ?_⟩
  · intro i hi
    exact capCenterCoh_coeff B hWr span_rotate α hαr _ _ hB i hi
  · intro i hi
    rw [SkewGluing.rotate_rotate]
    exact capCenterCoh_coeff A hWc rfl α hα _ _ hA i hi

/-- **The sum of the live bands of the mate is the sum of the source's.**  `Lm σ` is the common
live band of the reading `σ` of the mate, and the source's live bands are `ZF σ - U`. -/
theorem mate_live_band_sum {χ : Chart} {s : ℤ} {N : ℕ} {H : Diagram}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s 0)
    (hshort : s < χ.ω.widthZ)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (r : Fin (χ.ω.width + 1) → Polynomial (markedCapLowerField χ.ω.width))
    (ZF : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
    (hF : IsConnectedSkew (χ.ω.compose χ.D))
    (hdec : OrdinarySourceBandDecomposition hF hNF (span χ.D) χ.ω.period.toNat χ.ω.width
      (poleTensor α r) ZF (sourceBits χ.D))
    (Lm : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
    (hLm : ∀ σ k, 0 < k → k < span χ.D →
      readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width σ k = true →
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k = Lm σ) :
    Lm false + Lm true =
      (ZF false - poleTensor α r) + (ZF true - poleTensor α r) := by
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hEq
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by rw [← hNF]; exact hSF
  have hSrc : SourceCornerBitsAreLive (χ.ω.compose χ.D) χ.D hF hNF χ.ω.period.toNat
      χ.ω.width (span χ.D) :=
    sourceCornerBitsAreLive_of_lower hχ hW hHH hI hph hF hNF hN cF cFr
  have hm := (ordinary_cornerBits_match hF hH hEq hNF hNH hN hw0 hpw cF cFr cH cHr).congr_source
    (fun σ k hk hkM => hSrc σ k hk hkM)
  have hreflM := cornerBits_reflect_of_cornerReflection
    (ordinaryCornerReflection_of_grid hH hNH hN hw0 hpw cH cHr)
  have hreflF := cornerBits_reflect_of_cornerReflection
    (ordinaryCornerReflection_of_grid hF hNF hN hw0 hpw cF cFr)
  have hreflS : ∀ k, 0 < k → k < span χ.D →
      sourceBits χ.D true k = sourceBits χ.D false (span χ.D - k) := by
    intro k hk hkM
    rw [← hSrc true k hk hkM, ← hSrc false (span χ.D - k) (by omega) (by omega)]
    exact hreflF k hk hkM
  have hAs' : sourceBits χ.D false j ≠ sourceBits χ.D true j := by
    simpa [sourceBits] using hAs
  have hneM : readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width false j ≠
      readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width true j := by
    rcases hm j hj hjM with h | h
    · rw [h, h]; exact hAs'
    · rw [h, h]; simpa using hAs'.symm
  obtain ⟨⟨kf, hkf, hkfM, hbf, hbf'⟩, ⟨kt, hkt, hktM, hbt, hbt'⟩⟩ :=
    single_live_pins hreflM hj hjM hneM
  obtain ⟨⟨pf, hpf, hpfM, hsf, -⟩, ⟨pt, hpt, hptM, hst, -⟩⟩ :=
    single_live_pins hreflS hj hjM hAs'
  -- the corner values
  have hcorner : ∀ σ k, readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat
      χ.ω.width σ k = true ↔
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k 0
        (Fin.last χ.ω.width) ≠ 0 := by
    intro σ k
    unfold readingCornerBits cornerBit
    simp
  have hcornerF : ∀ σ k, readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat
      χ.ω.width σ k = false ↔
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k 0
        (Fin.last χ.ω.width) = 0 := by
    intro σ k
    unfold readingCornerBits cornerBit
    simp
  have hdecL := hdec
  -- the pole and the calibration
  have hcapH : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa using cH.2 0 (by omega)
  have hcapHr : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa using cHr.2 0 (by omega)
  -- mate identities
  obtain ⟨hmf, -⟩ := mate_single_pin_band hχ hW hHH hI hH hEq hph hshort hNF hNH hj hjM hAs α hα
    hcapH hcapHr hkf hkfM
  obtain ⟨-, hmt⟩ := mate_single_pin_band hχ hW hHH hI hH hEq hph hshort hNF hNH hj hjM hAs α hα
    hcapH hcapHr hkt hktM
  obtain ⟨Lf, hLf, hidf⟩ := hmf ⟨(hcorner false kf).mp hbf, (hcornerF true kf).mp hbf'⟩
  obtain ⟨Lt, hLt, hidt⟩ := hmt ⟨(hcornerF false kt).mp hbt', (hcorner true kt).mp hbt⟩
  -- source identities
  obtain ⟨hcf, hct⟩ := source_center_rel hχ hW hHH hI hph hNF α hα
  have hsrcf := source_cleared_live_forward hχ hW hHH hI hph hNF α hα hpf hpfM
    (by simpa [sourceBits] using hsf)
  have hsrct := source_cleared_live_turned hχ hW hHH hI hph hNF α hα hpt hptM
    (by simpa [sourceBits] using hst)
  have hbandF := (hdec false pf hpf hpfM).1 hsf
  have hbandT := (hdec true pt hpt hptM).1 hst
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

/-- **`ZeroBitPairSum` for zero references satisfying the live-bit band equation.** -/
theorem zeroBitPairSum_of_chain {χ : Chart} {s : ℤ} {N : ℕ} {H : Diagram}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s 0)
    (hshort : s < χ.ω.widthZ)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (r : Fin (χ.ω.width + 1) → Polynomial (markedCapLowerField χ.ω.width))
    (ZF : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
    (hF : IsConnectedSkew (χ.ω.compose χ.D))
    (hdec : OrdinarySourceBandDecomposition hF hNF (span χ.D) χ.ω.period.toNat χ.ω.width
      (poleTensor α r) ZF (sourceBits χ.D))
    (Zm : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
    (hKB : ∀ σ k, 0 < k → k < span χ.D →
      readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width σ k = true →
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k =
        Zm σ - poleTensor α r) :
    ZeroBitPairSum ZF Zm := by
  refine zeroBitPairSum_of_live_sum ZF Zm (fun σ => Zm σ - poleTensor α r) (poleTensor α r)
    (fun σ => by simp) ?_
  exact mate_live_band_sum hχ hW hHH hI hH hEq hph hshort hNF hNH hj hjM hAs α hα r ZF hF hdec
    (fun σ => Zm σ - poleTensor α r) hKB

/-- The corner of the zero reference of the forward reading vanishes: the live band has corner
`-1/π` and the pole has corner `1/π`. -/
theorem zm_false_corner {χ : Chart} {s : ℤ} {N : ℕ} {H : Diagram}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s 0)
    (hshort : s < χ.ω.widthZ)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (r : Fin (χ.ω.width + 1) → Polynomial (markedCapLowerField χ.ω.width))
    (hr : noTailTopEval χ.ω.width (r (Fin.last χ.ω.width)) = 1)
    (Zm : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
    (hKB : ∀ σ k, 0 < k → k < span χ.D →
      readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width σ k = true →
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k =
        Zm σ - poleTensor α r) :
    Zm false 0 (Fin.last χ.ω.width) = 0 := by
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  have hωL : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hωL.nonemptyMark.2.1
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hEq
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by rw [← hNF]; exact hSF
  have hSrc : SourceCornerBitsAreLive (χ.ω.compose χ.D) χ.D hF hNF χ.ω.period.toNat
      χ.ω.width (span χ.D) :=
    sourceCornerBitsAreLive_of_lower hχ hW hHH hI hph hF hNF hN cF cFr
  have hm := (ordinary_cornerBits_match hF hH hEq hNF hNH hN hw0 hpw cF cFr cH cHr).congr_source
    (fun σ k hk hkM => hSrc σ k hk hkM)
  have hreflM := cornerBits_reflect_of_cornerReflection
    (ordinaryCornerReflection_of_grid hH hNH hN hw0 hpw cH cHr)
  have hAs' : sourceBits χ.D false j ≠ sourceBits χ.D true j := by
    simpa [sourceBits] using hAs
  have hneM : readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width false j ≠
      readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width true j := by
    rcases hm j hj hjM with h | h
    · rw [h, h]; exact hAs'
    · rw [h, h]; simpa using hAs'.symm
  obtain ⟨⟨kf, hkf, hkfM, hbf, hbf'⟩, -⟩ := single_live_pins hreflM hj hjM hneM
  have hcorner : ∀ σ k, readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat
      χ.ω.width σ k = true ↔
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k 0
        (Fin.last χ.ω.width) ≠ 0 := by
    intro σ k
    unfold readingCornerBits cornerBit
    simp
  have hcornerF : ∀ σ k, readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat
      χ.ω.width σ k = false ↔
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k 0
        (Fin.last χ.ω.width) = 0 := by
    intro σ k
    unfold readingCornerBits cornerBit
    simp
  have hcapH : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa using cH.2 0 (by omega)
  have hcapHr : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa using cHr.2 0 (by omega)
  obtain ⟨hforward, -⟩ := mate_single_live_words hχ hW hHH hI hH hEq hph hshort hNF hNH hj hjM hAs
    α hα hcapH hcapHr hkf hkfM
  obtain ⟨m, U, hU, -, hconn, hspanU, hschur, hwords⟩ :=
    hforward ⟨(hcorner false kf).mp hbf, (hcornerF true kf).mp hbf'⟩
  have hfit : kf * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show kf + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this; omega
  have hl : HasPhysicalSquareCutBefore H (kf * χ.ω.period.toNat) := cH.1 kf hkf hkfM.le
  have hrc : HasPhysicalSquareCutBefore H (kf * χ.ω.period.toNat + (χ.ω.width + 1)) := by
    rw [← Nat.add_assoc]; exact cH.2 kf hkfM
  obtain ⟨hcv, -⟩ := mate_live_corner hH hNH hconn hspanU hkf (by omega) hfit hl hrc hwords
  have hmon : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile (betaRealize U hU)).2 :=
    hα.trans (ordinary_one_tail_monic_of_whole hWc hconn hschur.symm)
  have hb := congrFun (congrFun (hKB false kf hkf hkfM hbf) 0) (Fin.last χ.ω.width)
  rw [hcv, ← hmon] at hb
  have hZ : Zm false 0 (Fin.last χ.ω.width) =
      -(noTailTopEval χ.ω.width (X - C α))⁻¹ + (poleTensor α r) 0 (Fin.last χ.ω.width) := by
    rw [hb]
    simp
  rw [hZ]
  simp [poleTensor, Matrix.vecMulVec_apply, hr]

theorem zeroConnection_sub {R : Type*} [CommRing R] {w : ℕ}
    (A B : Matrix (Fin (w + 1)) (Fin (w + 1)) R) :
    zeroConnection (A - B) = zeroConnection A - zeroConnection B := by
  ext i j
  simp only [zeroConnection, Shields.toeplitzLower_apply, Matrix.sub_apply]
  split_ifs
  · simp [columnCoefficients, Matrix.sub_mulVec]
    split_ifs <;> simp
  · simp

theorem zeroConnection_add {R : Type*} [CommRing R] {w : ℕ}
    (A B : Matrix (Fin (w + 1)) (Fin (w + 1)) R) :
    zeroConnection (A + B) = zeroConnection A + zeroConnection B := by
  ext i j
  simp only [zeroConnection, Shields.toeplitzLower_apply, Matrix.add_apply]
  split_ifs
  · simp [columnCoefficients, Matrix.add_mulVec]
    split_ifs <;> simp
  · simp

/-- The outgoing identity of the turned zero reference follows from that of the forward one, the
pair sum and the common outgoing row of the source. -/
theorem outgoing_true_of_false {w : ℕ}
    (r : Fin (w + 1) → Polynomial (markedCapLowerField w))
    (ZF Zm : Bool → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hOutS : OutgoingCommon r ZF) (hsum : ZeroBitPairSum ZF Zm)
    (hOf : Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
            (fun i => noTailTopEval w (r i)) *
              ordinaryStrideShift CohField (w + 1) w * Zm false +
            Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
              (fun i => noTailTopEval w (r i)) * zeroConnection (Zm false) =
          Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
            (fun i => noTailTopEval w (r i)) *
              ordinaryStrideShift CohField (w + 1) w * ZF false +
            Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
              (fun i => noTailTopEval w (r i)) * zeroConnection (ZF false)) :
    ∀ σ, Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
            (fun i => noTailTopEval w (r i)) *
              ordinaryStrideShift CohField (w + 1) w * Zm σ +
            Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
              (fun i => noTailTopEval w (r i)) * zeroConnection (Zm σ) =
          Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
            (fun i => noTailTopEval w (r i)) *
              ordinaryStrideShift CohField (w + 1) w * ZF false +
            Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
              (fun i => noTailTopEval w (r i)) * zeroConnection (ZF false) := by
  intro σ
  cases σ
  · exact hOf
  · set u := Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
      (fun i => noTailTopEval w (r i)) with hu
    set S := ordinaryStrideShift CohField (w + 1) w with hS
    have hZ : Zm true = (ZF false + ZF true) - Zm false := by
      have : Zm false + Zm true = ZF false + ZF true := hsum
      rw [← this]; abel
    have hO : u * S * ZF false + u * zeroConnection (ZF false) =
        u * S * ZF true + u * zeroConnection (ZF true) := hOutS
    rw [hZ, zeroConnection_sub, zeroConnection_add, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.mul_add, Matrix.mul_add]
    calc _ = (u * S * ZF false + u * zeroConnection (ZF false)) +
          (u * S * ZF true + u * zeroConnection (ZF true)) -
          (u * S * Zm false + u * zeroConnection (Zm false)) := by abel
      _ = _ := by rw [← hO, hOf]; abel

/-- The zero references are polynomial in the top raw, given the pencil identity at a zero-bit pin,
the pair sum and polynomial source references. -/
theorem zm_poly_of_pencil {χ : Chart} {s : ℤ} {N : ℕ} {H : Diagram}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s 0)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    (ZF Zm : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
    (hsum : ZeroBitPairSum ZF Zm)
    (hP : ∀ k₀, 0 < k₀ → k₀ < span χ.D →
      readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width false k₀ =
        false →
      readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width true k₀ =
        true →
      Zm false =
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k₀)
    (hZp : ∀ σ, ∃ Zp : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1))
      (Polynomial (markedCapLowerField χ.ω.width)), ZF σ = Zp.map (noTailTopEval χ.ω.width)) :
    ∃ Zpm : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1))
        (Polynomial (markedCapLowerField χ.ω.width)),
      ∀ σ, Zm σ = (Zpm σ).map (noTailTopEval χ.ω.width) := by
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hEq
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by rw [← hNF]; exact hSF
  have hSrc : SourceCornerBitsAreLive (χ.ω.compose χ.D) χ.D hF hNF χ.ω.period.toNat
      χ.ω.width (span χ.D) :=
    sourceCornerBitsAreLive_of_lower hχ hW hHH hI hph hF hNF hN cF cFr
  have hm := (ordinary_cornerBits_match hF hH hEq hNF hNH hN hw0 hpw cF cFr cH cHr).congr_source
    (fun σ k hk hkM => hSrc σ k hk hkM)
  have hreflM := cornerBits_reflect_of_cornerReflection
    (ordinaryCornerReflection_of_grid hH hNH hN hw0 hpw cH cHr)
  have hAs' : sourceBits χ.D false j ≠ sourceBits χ.D true j := by
    simpa [sourceBits] using hAs
  have hneM : readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width false j ≠
      readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width true j := by
    rcases hm j hj hjM with h | h
    · rw [h, h]; exact hAs'
    · rw [h, h]; simpa using hAs'.symm
  obtain ⟨-, ⟨kt, hkt, hktM, hbt, hbt'⟩⟩ := single_live_pins hreflM hj hjM hneM
  have hz : oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width kt 0
      (Fin.last χ.ω.width) = 0 := by
    unfold readingCornerBits cornerBit at hbt'
    simpa using hbt'
  have hTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero hH).symm.trans (by exact_mod_cast hNH)
  have hg : wholeCreationCoefficients (cellProfile H).2 hTop 0 = 1 :=
    embedded_creation_coefficient_zero _ _ _ (whole_proper_cols_ne_zero _ hTop)
  have hcapH : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa using cH.2 0 (by omega)
  obtain ⟨m, rr, cc, V, Vp, Gh, -, -, hVp, -, hGg, hband⟩ :=
    pin_board_fin (by omega) hpw hH hNH hN cH hcapH hkt hktM hTop hg hz
  have hpoly0 : oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width kt =
      (normalizedInverse Gh (embeddedNegativeInverse rr cc Vp)).map
        (noTailTopEval χ.ω.width) := by
    rw [hband, hGg, ← hVp, ← embed_map_ring, normalizedInverse_map_ring]
  obtain ⟨ZpF, hZpF⟩ := hZp false
  obtain ⟨ZpT, hZpT⟩ := hZp true
  refine ⟨fun σ => if σ then ZpF + ZpT - normalizedInverse Gh (embeddedNegativeInverse rr cc Vp)
    else normalizedInverse Gh (embeddedNegativeInverse rr cc Vp), fun σ => ?_⟩
  have h0 : Zm false = (normalizedInverse Gh (embeddedNegativeInverse rr cc Vp)).map
      (noTailTopEval χ.ω.width) := (hP kt hkt hktM hbt' hbt).trans hpoly0
  cases σ
  · simpa using h0
  · have hZ : Zm true = (ZF false + ZF true) - Zm false := by
      have : Zm false + Zm true = ZF false + ZF true := hsum
      rw [← this]; abel
    simp only [if_true]
    rw [hZ, h0, hZpF, hZpT, Matrix.map_sub _ (map_sub _), Matrix.map_add _ (map_add _)]

end SkewRestorationBash
