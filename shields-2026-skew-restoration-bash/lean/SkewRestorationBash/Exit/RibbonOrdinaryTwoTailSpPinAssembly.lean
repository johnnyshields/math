/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpLiveBands
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpLiveSum
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpPair
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpLive
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpPinFlags

/-!
# The pin words from the live data

`tts_pin_words_of_comparisons` takes the reference sum, the live and opposite live hypotheses and the
paired comparison at every pin.  They are produced here from the live bands of the two readings
(`tts_live_bands_candidates`), the window boards (`tts_read_band_board`), the live band sum of the
mate (`tts_mate_live_band_sum`) and the original paired band comparison, for the choices
`f = sourceBits D false`, `fo = sourceBits D true` of the source bits and
`a`, `ao` the live-pole corner bits of the two readings of the mate.

Sorry-free.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewRibbonPeriod (betaX betaY)
open SkewCoframeRigidity.Coframe (CohField)

/-- Matching bit pairs have the source's pair counts. -/
theorem tts_bitCount_of_match {M : ℕ} {b bF : Bool → ℕ → Bool} (h : OrdinaryBitPairsMatch M b bF)
    {k : ℕ} (hk : 0 < k) (hkM : k < M) :
    bitCount (b false k) + bitCount (b true k) = bitCount (bF false k) + bitCount (bF true k) := by
  rcases h k hk hkM with h | h
  · rw [h false, h true]
  · rw [h false, h true]; simp only [Bool.not_false, Bool.not_true]; omega

open Classical in
/-- **The pin words of the spanning-zero sector from the live data.**  Instantiation of
`tts_pin_words_of_comparisons`: the window boards `L`, `Lo` are the boards of the windows of the two
readings of the mate; `f`, `fo` are the source bits and `a`, `ao` the live-pole corner bits of the
mate.  Inputs: the calibrated overlap `U` with its words (`hcal`) and whole (`hWU`), the candidate
boards `V`, `Z`, `Vo` with their flags and the gap laws (`hgap`, `hgap₁`, `hgap₂`), the source live
bands `ZF σ - pole` and the constant zero bands `Z₁`, `Z₂` of the source (`hdec`, `hZ₁`, `hZ₂`), and
the absence of a double zero (`hnd`). -/
theorem tts_pin_words_of_live_data {χ : Chart} {N : ℕ} {s t : ℤ} {H : Diagram}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t) (hshort : s < χ.ω.widthZ)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    {j₀ : ℕ} (hj₀ : 0 < j₀) (hjM₀ : j₀ < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j₀ ≠ ordinarySourceLiveBit (rotate χ.D) j₀)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    {U : Diagram} (hU : IsConnectedSkew U) (hUw : span U = χ.ω.width)
    (hWU : cellSchur χ.ω.W = cellSchur U) (sF tF : Fin (χ.ω.width + 1))
    (hcal : OrdinaryCapCalibratedWords H U (span χ.D) χ.ω.period.toNat χ.ω.width
      (sF.val : ℤ) (tF.val : ℤ))
    (V Z Vo : OrdinaryGapBoard (physicalRawMatrix (χ.ω.width + 1)))
    (hs : sF ∈ V.rows) (ht : tF ∈ V.cols) (hZr : Z.rows = V.rows.erase sF)
    (hZc : Z.cols = V.cols.erase tF)
    (hV : ∀ i : Fin (χ.ω.width + 1),
      (i ∈ V.rows ↔ (i.val : ℤ) ∈ betaX U) ∧ (i ∈ V.cols ↔ (i.val : ℤ) ∈ betaY U))
    (hVo : ∀ i : Fin (χ.ω.width + 1),
      (i ∈ Vo.rows ↔ i.rev ∈ V.cols) ∧ (i ∈ Vo.cols ↔ i.rev ∈ V.rows))
    (G Go : (Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)ˣ)
    (hG : ∃ hg : wholeCreationCoefficients (cellProfile H).2
        (oneTailOriginalRead H hH hNH false).top 0 = 1, G = toeplitzGaugeUnit (χ.ω.width + 1) hg)
    (hGo : ∃ hg : wholeCreationCoefficients (cellProfile (rotate H)).2
        (oneTailOriginalRead H hH hNH true).top 0 = 1, Go = toeplitzGaugeUnit (χ.ω.width + 1) hg)
    (B : PowerSeries CohField) (hB : PowerSeries.constantCoeff B = 1)
    (r : Fin (χ.ω.width + 1) → Polynomial (markedCapLowerField χ.ω.width))
    (ZF : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
    (hF : IsConnectedSkew (χ.ω.compose χ.D))
    (hdec : ∀ σ k, 0 < k → k < span χ.D → sourceBits χ.D σ k = true →
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ) χ.ω.period.toNat χ.ω.width k =
        ZF σ - poleTensor α r)
    (Z₁ Z₂ : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
    (hZ₁ : ∀ k, 0 < k → k < span χ.D → sourceBits χ.D false k = false →
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
        χ.ω.width k = Z₁)
    (hZ₂ : ∀ k, 0 < k → k < span χ.D → sourceBits χ.D true k = false →
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
        χ.ω.width k = Z₂)
    (c₁ c₂ cU : CohField) (hn₁ : c₁ ≠ 0) (hn₂ : c₂ ≠ 0) (hnU : cU ≠ 0)
    (hgap₁ : (ZF false - poleTensor α r) - Z₁ = c₁ • coframeTensor χ.ω.width 1 B)
    (hgap₂ : (ZF true - poleTensor α r) - Z₂ = c₂ • coframeTensor χ.ω.width 1 B)
    (hgap : normalizedInverse G V.physicalInverse - normalizedInverse G Z.physicalInverse =
      cU • coframeTensor χ.ω.width 1 B)
    (hnd : ∀ j : ℤ, 0 < j → j < (span χ.D : ℤ) →
      sourceBits χ.D false j.toNat = true ∨ sourceBits χ.D true j.toNat = true) :
    OrdinaryPinWords H U (span χ.D) χ.ω.period.toNat χ.ω.width (sF.val : ℤ) (tF.val : ℤ) := by
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ := ordinary_one_tail_original_grid hχ hW hI hH hEq
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by omega
  have hp0 : 0 < χ.ω.period.toNat := by omega
  have hHr := isConnectedSkew_rotate hH
  have hSrcAll : ∀ (hF' : IsConnectedSkew (χ.ω.compose χ.D)),
      TTSourceCornerBitsAreLive χ.ω.W (χ.ω.compose χ.D) χ.D hF' hNF χ.ω.period.toNat
        χ.ω.width (span χ.D) := fun hF' =>
    tts_sourceCornerBitsAreLive_of_lower hχ hW hHH hI hph hTT hF' hNF hN cF cFr
  have hSrc := hSrcAll hF
  have hm := (tts_ordinary_cornerBits_match χ.ω.W hF hH hEq hNF hNH hN hw0 hpw cF cFr cH cHr
    ).congr_source (fun σ k hk hkM => hSrc σ k hk hkM)
  have hbands := tts_live_bands_candidates hχ hW hHH hI hH hEq hph hTT hNF hNH hSrcAll hj₀ hjM₀ hAs
    α hα hU hUw hWU hcal V Vo hV hVo
  -- the cap gauges
  obtain ⟨hgF, hGe⟩ := hG
  obtain ⟨hgR, hGoe⟩ := hGo
  subst hGe
  subst hGoe
  -- window boards
  have hBd : ∀ j : ℕ, 0 < j → j < span χ.D → ∃ B' : OrdinaryGapBoard (physicalRawMatrix (χ.ω.width + 1)),
      ∀ x : Fin (χ.ω.width + 1),
        (x ∈ B'.rows ↔ Xw H ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1) ∧
        (x ∈ B'.cols ↔ Yw H ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1) := fun j hj hjM => by
    obtain ⟨-, B', hB', -⟩ := tts_read_band_board (D := H) hH (oneTailOriginalRead H hH hNH false).top
      hN hpw cH hj hjM
    exact ⟨B', hB'⟩
  have hBdo : ∀ j : ℕ, 0 < j → j < span χ.D → ∃ B' : OrdinaryGapBoard (physicalRawMatrix (χ.ω.width + 1)),
      ∀ x : Fin (χ.ω.width + 1),
        (x ∈ B'.rows ↔ Xw (rotate H) ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1) ∧
        (x ∈ B'.cols ↔ Yw (rotate H) ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1) := fun j hj hjM => by
    obtain ⟨-, B', hB', -⟩ := tts_read_band_board (D := rotate H) hHr
      (oneTailOriginalRead H hH hNH true).top hN hpw cHr hj hjM
    exact ⟨B', hB'⟩
  haveI : Nonempty (OrdinaryGapBoard (physicalRawMatrix (χ.ω.width + 1))) := ⟨V⟩
  choose! L0 hL0 using hBd
  choose! Lo0 hLo0 using hBdo
  have hspanH : (span H : ℤ) = ((span χ.D : ℕ) : ℤ) * ((χ.ω.period.toNat : ℕ) : ℤ) + χ.ω.width := by
    rw [hNH]; exact_mod_cast hN
  -- the flags of the window boards in terms of the beta lists
  have hL : ∀ j : ℤ, 0 < j → j < (span χ.D : ℤ) → ∀ c : Fin (χ.ω.width + 1),
      (c ∈ (L0 j.toNat).rows ↔ j * (χ.ω.period.toNat : ℤ) + (c.val : ℤ) ∈ betaX H) ∧
        (c ∈ (L0 j.toNat).cols ↔ j * (χ.ω.period.toNat : ℤ) + (c.val : ℤ) ∈ betaY H) := by
    intro j hj hjM c
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = n := ⟨j.toNat, (Int.toNat_of_nonneg hj.le).symm⟩
    have hn : 0 < n := by exact_mod_cast hj
    have hnM : n < span χ.D := by exact_mod_cast hjM
    have hfl := hL0 n hn hnM c
    simp only [Int.toNat_natCast]
    have hxpos : (1 : ℤ) ≤ (n : ℤ) * (χ.ω.period.toNat : ℤ) + c.val := by
      have : (1 : ℤ) ≤ (n : ℤ) * (χ.ω.period.toNat : ℤ) := by
        have := Nat.mul_pos hn hp0
        exact_mod_cast this
      omega
    have hxle : (n : ℤ) * (χ.ω.period.toNat : ℤ) + c.val < (span H : ℤ) := by
      have hc : (c.val : ℤ) ≤ χ.ω.width := by exact_mod_cast Nat.lt_succ_iff.mp c.isLt
      have h1 : ((n + 1 : ℕ) : ℤ) * (χ.ω.period.toNat : ℤ) ≤ ((span χ.D : ℕ) : ℤ) * (χ.ω.period.toNat : ℤ) :=
        Nat.mul_le_mul_right _ hnM |> fun h => by exact_mod_cast h
      push_cast at h1
      nlinarith
    have hcast : (((n * χ.ω.period.toNat + c.val : ℕ)) : ℤ) =
        (n : ℤ) * (χ.ω.period.toNat : ℤ) + c.val := by push_cast; ring
    rw [hcast] at hfl
    refine ⟨hfl.1.trans ?_, hfl.2.trans ?_⟩
    · rw [SkewRibbonPeriod.mem_betaX_iff_Xw hH]
      exact ⟨fun h => ⟨hxpos, hxle.le, h⟩, fun h => h.2.2⟩
    · rw [SkewRibbonPeriod.mem_betaY_iff_Yw hH]
      exact ⟨fun h => ⟨by omega, hxle, h⟩, fun h => h.2.2⟩
  have hmS : OrdinaryBitPairsMatch (span χ.D)
      (ttReadingCornerBits χ.ω.W (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width)
      (fun σ k => sourceBits χ.D σ k) := hm
  -- window bands of the readings in terms of the window boards
  have hbandL : ∀ n : ℕ, 0 < n → n < span χ.D →
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width n =
        normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hgF) (L0 n).physicalInverse :=
    fun n hn hnM => tts_read_band_of_flags hH (oneTailOriginalRead H hH hNH false).top hN hpw cH hn
      hnM hgF (L0 n) (hL0 n hn hnM)
  have hbandLo : ∀ n : ℕ, 0 < n → n < span χ.D →
      oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width n =
        normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hgR) (Lo0 n).physicalInverse :=
    fun n hn hnM => tts_read_band_of_flags hHr (oneTailOriginalRead H hH hNH true).top hN hpw cHr hn
      hnM hgR (Lo0 n) (hLo0 n hn hnM)
  have hint : ∀ j : ℤ, 0 < j → j < (span χ.D : ℤ) → 0 < j.toNat ∧ j.toNat < span χ.D := by
    intro j hj hjM; omega
  have hlive : ∀ j : ℤ, 0 < j → j < (span χ.D : ℤ) →
      ttCornerBit χ.ω.W (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j.toNat =
        true → (L0 j.toNat).rows = V.rows ∧ (L0 j.toNat).cols = V.cols := by
    intro j hj hjM hb
    obtain ⟨hn, hnM⟩ := hint j hj hjM
    obtain ⟨hg', hband⟩ := (hbands j.toNat hn hnM).1 hb
    exact tts_hlive_of_live_band _ V (L0 j.toNat) _ hband (hbandL j.toNat hn hnM)
  have hliveOpp : ∀ j : ℤ, 0 < j → j < (span χ.D : ℤ) →
      ttCornerBit χ.ω.W (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width j.toNat =
        true → normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hgR) (Lo0 j.toNat).physicalInverse =
          normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hgR) Vo.physicalInverse := by
    intro j hj hjM hb
    obtain ⟨hn, hnM⟩ := hint j hj hjM
    obtain ⟨hg', hband⟩ := (hbands j.toNat hn hnM).2 hb
    exact tts_hliveOpp_of_live_band _ Vo (Lo0 j.toNat) _ hband (hbandLo j.toNat hn hnM)
  have hcount : ∀ j : ℤ, 0 < j → j < (span χ.D : ℤ) →
      bitCount (ttCornerBit χ.ω.W (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat
        χ.ω.width j.toNat) +
      bitCount (ttCornerBit χ.ω.W (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat
        χ.ω.width j.toNat) =
      bitCount (sourceBits χ.D false j.toNat) + bitCount (sourceBits χ.D true j.toNat) := by
    intro j hj hjM
    obtain ⟨hn, hnM⟩ := hint j hj hjM
    exact tts_bitCount_of_match hmS hn hnM
  have hpair : ∀ j : ℤ, 0 < j → j < (span χ.D : ℤ) →
      ((if sourceBits χ.D false j.toNat = true then ZF false - poleTensor α r else Z₁) +
        (if sourceBits χ.D true j.toNat = true then ZF true - poleTensor α r else Z₂)) =
      normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hgF) (L0 j.toNat).physicalInverse +
        normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hgR) (Lo0 j.toNat).physicalInverse := by
    intro j hj hjM
    obtain ⟨hn, hnM⟩ := hint j hj hjM
    refine tts_hpair_of_bands hF hH hEq hNF hNH hN hpw hnM _ _ _ _ (hbandL j.toNat hn hnM)
      (hbandLo j.toNat hn hnM) (ZF false - poleTensor α r) (ZF true - poleTensor α r) Z₁ Z₂
      (sourceBits χ.D false j.toNat) (sourceBits χ.D true j.toNat) ?_ ?_
    · cases hb : sourceBits χ.D false j.toNat
      · exact hZ₁ j.toNat hn hnM hb
      · exact hdec false j.toNat hn hnM hb
    · cases hb : sourceBits χ.D true j.toNat
      · exact hZ₂ j.toNat hn hnM hb
      · exact hdec true j.toNat hn hnM hb
  have href : ZF false - poleTensor α r + (ZF true - poleTensor α r) =
      normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hgF) V.physicalInverse +
        normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hgR) Vo.physicalInverse := by
    have hsum := tts_mate_live_band_sum hχ hW hHH hI hH hEq hph hTT hshort hNF hNH hj₀ hjM₀ hAs α hα r ZF hF
      hdec (fun σ => if σ then normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hgR) Vo.physicalInverse
        else normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hgF) V.physicalInverse) (by
      intro σ k hk hkM hb
      cases σ
      · obtain ⟨hg', hband⟩ := (hbands k hk hkM).1 hb
        exact hband
      · obtain ⟨hg', hband⟩ := (hbands k hk hkM).2 hb
        exact hband)
    simp only [Bool.false_eq_true, if_false, if_true] at hsum
    exact hsum.symm
  exact tts_pin_words_of_comparisons hH hU hp0 hUw hspanH V Z Vo (fun j => L0 j.toNat)
    (fun j => Lo0 j.toNat) sF tF hs ht hZr hZc hV hL _ _ B hB _ _ Z₁ Z₂ c₁ c₂ cU hn₁ hn₂ hnU hgap₁ hgap₂
    hgap href (fun j => sourceBits χ.D false j.toNat) (fun j => sourceBits χ.D true j.toNat)
    (fun j => ttCornerBit χ.ω.W (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j.toNat)
    (fun j => ttCornerBit χ.ω.W (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width j.toNat)
    hnd hcount hlive hliveOpp hpair

end SkewRestorationBash
