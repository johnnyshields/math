/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpPinFlagsAll
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpDoubleZeroPins
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpGapEq
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpDirect
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpPinBoards
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpFlagWords
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpSourcePackage
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpProductTensor
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpLiveHeads
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpLiveSum
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWordsAssemble
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymOneTail

/-!
# The pin words of the mate with a spanning zero board

The direct route of `rs:asymmetric-two-tail`: every live head is the live board of the calibrated
overlap, the source live and zero bands differ by a nonzero multiple of the common cap row, the
live reference sum holds, and at each pin the pair of the mate has the sum of the source's pair.  At
a pin with a live source bit the pencil returns the other head as the zero board, and a pin with two
zero bits has the head of an asymmetric pin (the connected-zero clause).
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)
open SkewRibbonPeriod (betaX betaY)

/-- **The pin words.** -/
theorem tts_pin_words_all {χ : Chart} {s t : ℤ} {N : ℕ} {H : Diagram}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D))
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j) :
    ∀ (U : Diagram) (x y : ℤ), IsConnectedSkew U → span U = χ.ω.width →
      OrdinaryCapCalibratedWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y →
      OrdinaryPinWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y := by
  intro U₀ x₀ y₀ hU₀ hU₀w hcal₀
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hEq
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by rw [← hNF]; exact hSF
  have hα := ttAlpha_spec hWc hw0 (rfl : span χ.ω.W = χ.ω.width)
  obtain ⟨hZc, hZs, hZr, hZcol⟩ := spZ_spec χ.ω s t hTT.2.2
  obtain ⟨A, B, Us, hUsc, hUsw, a, b, hOmA, hOmB, hsch, hxs, hx0, hxw, hy0, hyw, hlo, hhi⟩ :=
    tt_calibrated_original_caps_spanning hχ hW hHH hI hH hEq hph hTT.1 hTT.2.1 hZc hZs hZr hZcol
      hj hjM hAs
  have hω' := hω
  -- the slots
  have hx : ((a.val : ℤ)) ∈ betaX Us := by
    rw [← (OneTailClosedFlags.ofSpan Us hUsc hUsw).row_labels]
    exact Finset.mem_image_of_mem _ hOmA.1
  have hyB : ((b.val : ℤ)) ∈ betaX (rotate Us) := by
    rw [← (OneTailClosedFlags.ofSpan (rotate Us) (isConnectedSkew_rotate hUsc)
      (span_rotate.trans hUsw)).row_labels]
    exact Finset.mem_image_of_mem _ hOmB.1
  have hyB' : ((χ.ω.width : ℤ) - b.val) ∈ betaY Us := by
    have := (SkewRibbonPeriod.mem_betaX_rotate hUsc _).mp hyB
    have e : (span Us : ℤ) = χ.ω.width := by exact_mod_cast hUsw
    rwa [e] at this
  let t' : Fin (χ.ω.width + 1) := ⟨χ.ω.width - b.val, by have := b.isLt; omega⟩
  have hsx : ((a : Fin (χ.ω.width + 1)).val : ℤ) = (a.val : ℤ) := rfl
  have hty : (t'.val : ℤ) = (χ.ω.width : ℤ) - b.val := by
    have hbl := b.isLt
    change ((χ.ω.width - b.val : ℕ) : ℤ) = _
    rw [Nat.cast_sub (by omega)]
  have hy : (t'.val : ℤ) ∈ betaY Us := by rw [hty]; exact hyB'
  have hcal : OrdinaryCapCalibratedWords H Us (span χ.D) χ.ω.period.toNat χ.ω.width
      (a.val : ℤ) ((χ.ω.width : ℤ) - b.val) := ⟨hlo, hhi⟩
  have hTop := (oneTailOriginalRead H hH hNH false).top
  have hTopR := (oneTailOriginalRead H hH hNH true).top
  -- the candidate boards and their gap
  obtain ⟨V, Z, Vo, Zo, hV, hZr', hZc', hVo, hZo, hVt, hVt', hZt, hZt'⟩ :=
    tts_candidate_boards hUsc hUsw (s := a) (t := t') hx hy
  obtain ⟨hgF, hgR, g, h, hgG, hhG, hgc, hhc, cU, hcU, hgap⟩ :=
    tts_candidate_gap (H := H) (H₂ := rotate H) rfl hH hUsc hTop hTopR hN hpw (by omega) cH cHr
      hUsw hSH hx hyB' hcal a t' hsx hty V Z Vo Zo hV hZr' hZc' hVo hZo
      hVt hZt
  -- boards of the mate at every pin
  obtain ⟨L, Lo, hLb⟩ := tts_pin_boards hH hNH hN hpw cH cHr V hgF hgR
  -- the source package
  obtain ⟨hgFs, hgRs, gs, hs_, F₁, Z₁, F₂, Z₂, hgsG, hhsG, hgsc, hhsc,
      ⟨c₁, c₂, hc₁, hc₂, hF1, hF2⟩, hsrc⟩ :=
    tts_source_package hχ hW hHH hI hH hEq hph hTT hF hNF hj hjM hAs (ttAlpha χ.ω.W χ.ω.width) hα
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hconv := creation_product_eq hω.1 hp2 hχ.1.1 hM hF hH rfl hEq.symm hNF hNH hpw
    (by have := Nat.mul_le_mul_right χ.ω.period.toNat (show 1 ≤ span χ.D by omega); omega)
    (by simpa using cF.1 1 (by omega) (by omega)) (by simpa using cFr.1 1 (by omega) (by omega))
    (by simpa using cH.1 1 (by omega) (by omega)) (by simpa using cHr.1 1 (by omega) (by omega))
  have hT := tts_tensor_eq_of_conv χ.ω.width gs hs_ g h _ _ _ _ hgsc hhsc hgc hhc hconv
  have hB : PowerSeries.constantCoeff ((h : PowerSeries CohField) * (g : PowerSeries CohField)) = 1 := by
    rw [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hgc 0, hhc 0, hgF, hgR, one_mul]
  have hgap₁ : F₁ - Z₁ = c₁ • coframeTensor χ.ω.width 1
      ((h : PowerSeries CohField) * (g : PowerSeries CohField)) := by rw [hF1, hT]
  have hgap₂ : F₂ - Z₂ = c₂ • coframeTensor χ.ω.width 1
      ((h : PowerSeries CohField) * (g : PowerSeries CohField)) := by rw [hF2, hT]
  have hgap' : normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hgF) V.physicalInverse -
      normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hgF) Z.physicalInverse =
      cU • coframeTensor χ.ω.width 1 ((h : PowerSeries CohField) * (g : PowerSeries CohField)) :=
    hgap
  -- the bits and the live words
  have hSrc0 := tts_sourceCornerBitsAreLive_of_lower hχ hW hHH hI hph hTT hF hNF hN cF cFr
  have hm := (tts_ordinary_cornerBits_match χ.ω.W hF hH hEq hNF hNH hN hw0 hpw cF cFr cH cHr).congr_source
    (fun σ k hk hkM => hSrc0 σ k hk hkM)
  have hcorner : ∀ σ k, ttReadingCornerBits χ.ω.W (oneTailOriginalRead H hH hNH)
      χ.ω.period.toNat χ.ω.width σ k = true ↔
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k 0
        (Fin.last χ.ω.width) =
        -(noTailTopEval χ.ω.width (X - C (ttAlpha χ.ω.W χ.ω.width)))⁻¹ := by
    intro σ k
    unfold ttReadingCornerBits ttCornerBit
    exact decide_eq_true_iff
  obtain ⟨hlw1, hlw2⟩ := tts_live_words hχ hW hHH hI hH hEq hph hTT hF hNF hNH hj hjM hAs
    (ttAlpha χ.ω.W χ.ω.width) hα hUsc hUsw A B a b hOmA hOmB hsch
  have hUrw : span (rotate Us) = χ.ω.width := span_rotate.trans hUsw
  have hVoR := tts_turned_cand_flags hUsc hUsw V Vo hV hVo
  -- the band of a live head is the band of the candidate
  have hliveF : ∀ k : ℕ, 0 < k → k < span χ.D →
      ttReadingCornerBits χ.ω.W (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width false k
        = true → (L k).rows = V.rows ∧ (L k).cols = V.cols := by
    intro k hk hkM hb
    have hw := hlw1 k hk hkM ((hcorner false k).mp hb)
    have hLk := (hLb (k : ℤ) (by exact_mod_cast hk) (by exact_mod_cast hkM)).1
    simp only [Int.toNat_natCast] at hLk
    exact tts_board_flags_of_words hUsc hUsw (L k) V (k * χ.ω.period.toNat) hV hLk hw
  have hliveT : ∀ k : ℕ, 0 < k → k < span χ.D →
      ttReadingCornerBits χ.ω.W (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width true k
        = true → (Lo k).rows = Vo.rows ∧ (Lo k).cols = Vo.cols := by
    intro k hk hkM hb
    have hw := hlw2 k hk hkM ((hcorner true k).mp hb)
    have hLk := (hLb (k : ℤ) (by exact_mod_cast hk) (by exact_mod_cast hkM)).2.1
    simp only [Int.toNat_natCast] at hLk
    exact tts_board_flags_of_words (isConnectedSkew_rotate hUsc) hUrw (Lo k) Vo
      (k * χ.ω.period.toNat) hVoR hLk hw
  -- the live reference sum
  have hband := fun (k : ℕ) (hk : 0 < k) (hkM : k < span χ.D) =>
    hLb (k : ℤ) (by exact_mod_cast hk) (by exact_mod_cast hkM)
  have href : F₁ + F₂ =
      normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hgF) V.physicalInverse +
        normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hgR) Vo.physicalInverse := by
    have hs := tts_mate_live_band_sum hχ hW hHH hI hH hEq hph hTT hTT.1 hNF hNH hj hjM hAs
      (ttAlpha χ.ω.W χ.ω.width) hα (fun _ => 0) (fun σ => if σ then F₂ else F₁) hF
      (by
        intro σ k hk hkM hb
        have hz : poleTensor (ttAlpha χ.ω.W χ.ω.width) (fun _ : Fin (χ.ω.width + 1) => (0 : Polynomial (markedCapLowerField χ.ω.width))) = 0 := by
          unfold poleTensor
          ext i j
          simp [Matrix.vecMulVec_apply]
        rw [hz, sub_zero]
        cases σ
        · have hb' : ordinarySourceLiveBit χ.D k = true := by simpa [sourceBits] using hb
          simpa [hb'] using (hsrc k hk hkM).1
        · have hb' : ordinarySourceLiveBit (rotate χ.D) k = true := by simpa [sourceBits] using hb
          simpa [hb'] using (hsrc k hk hkM).2)
      (fun σ => if σ then normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hgR) Vo.physicalInverse
        else normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hgF) V.physicalInverse)
      (by
        intro σ k hk hkM hb
        cases σ
        · have e := (hband k hk hkM).2.2.1
          simp only [Int.toNat_natCast] at e
          have hfl := hliveF k hk hkM hb
          simp only [Bool.false_eq_true, ite_false]
          rw [e, tts_phys_eq_of_flags (L k) V hfl.1 hfl.2]
        · have e := (hband k hk hkM).2.2.2
          simp only [Int.toNat_natCast] at e
          have hfl := hliveT k hk hkM hb
          simp only [ite_true]
          rw [e, tts_phys_eq_of_flags (Lo k) Vo hfl.1 hfl.2])
    simp only [Bool.false_eq_true, ite_false, ite_true] at hs
    have hz : poleTensor (ttAlpha χ.ω.W χ.ω.width)
        (fun _ : Fin (χ.ω.width + 1) => (0 : Polynomial (markedCapLowerField χ.ω.width))) = 0 := by
      unfold poleTensor
      ext i j
      simp [Matrix.vecMulVec_apply]
    rw [hz, sub_zero, sub_zero] at hs
    exact hs.symm
  -- the interface of the pin flags
  have hp0 : 0 < χ.ω.period.toNat := by omega
  have hbd : ∀ j : ℕ, 0 < j → j < span χ.D → ∀ c : ℕ, c ≤ χ.ω.width →
      1 ≤ j * χ.ω.period.toNat + c ∧ j * χ.ω.period.toNat + c < N + 1 := by
    intro j hj0 hjM c hc
    have hMul := Nat.mul_le_mul_right χ.ω.period.toNat (show j + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at hMul
    have h1 : 1 ≤ j * χ.ω.period.toNat := Nat.mul_pos hj0 hp0
    omega
  have hLw : ∀ j : ℤ, 0 < j → j < (span χ.D : ℕ) → ∀ c : Fin (χ.ω.width + 1),
      (c ∈ (L j).rows ↔ j * (χ.ω.period.toNat : ℤ) + (c.val : ℤ) ∈ betaX H) ∧
        (c ∈ (L j).cols ↔ j * (χ.ω.period.toNat : ℤ) + (c.val : ℤ) ∈ betaY H) := by
    intro j hj0 hjM c
    obtain ⟨hfl, -, -, -⟩ := hLb j hj0 hjM
    have hjn : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg hj0.le
    have e : (((j.toNat * χ.ω.period.toNat + c.val : ℕ)) : ℤ) =
        j * (χ.ω.period.toNat : ℤ) + c.val := by
      push_cast; rw [hjn]
    have hb := hbd j.toNat (by omega) (by omega) c.val (by have := c.isLt; omega)
    have hspanH : (span H : ℤ) = N + 1 := by exact_mod_cast hNH
    rw [(hfl c).1, (hfl c).2, ← e, SkewRibbonPeriod.mem_betaX_iff_Xw hH,
      SkewRibbonPeriod.mem_betaY_iff_Yw hH, hspanH]
    constructor
    · constructor
      · intro h; exact ⟨by exact_mod_cast hb.1, by have := hb.2; omega, h⟩
      · intro h; exact h.2.2
    · constructor
      · intro h; exact ⟨by positivity, by have := hb.2; omega, h⟩
      · intro h; exact h.2.2
  have hpair : ∀ j : ℤ, 0 < j → j < (span χ.D : ℕ) →
      ((if ordinarySourceLiveBit χ.D j then F₁ else Z₁) +
        (if ordinarySourceLiveBit (rotate χ.D) j then F₂ else Z₂)) =
        normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hgF) (L j).physicalInverse +
          normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hgR) (Lo j).physicalInverse := by
    intro j hj0 hjM
    have hjn : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg hj0.le
    have hk0 : 0 < j.toNat := by omega
    have hkM : j.toNat < span χ.D := by omega
    have hpairBand := ordinary_one_tail_original_band_pair hF hH hEq hNF hNH hN hpw hkM
    dsimp only at hpairBand
    obtain ⟨hs1, hs2⟩ := hsrc j.toNat hk0 hkM
    obtain ⟨-, -, e1, e2⟩ := hLb j hj0 hjM
    rw [hs1, hs2, e1, e2] at hpairBand
    rw [hjn] at hpairBand
    exact hpairBand.symm
  have hcount : ∀ j : ℤ, 0 < j → j < (span χ.D : ℕ) →
      bitCount (ttReadingCornerBits χ.ω.W (oneTailOriginalRead H hH hNH) χ.ω.period.toNat
        χ.ω.width false j.toNat) +
      bitCount (ttReadingCornerBits χ.ω.W (oneTailOriginalRead H hH hNH) χ.ω.period.toNat
        χ.ω.width true j.toNat) =
      bitCount (ordinarySourceLiveBit χ.D j) + bitCount (ordinarySourceLiveBit (rotate χ.D) j) := by
    intro j hj0 hjM
    have hjn : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg hj0.le
    have hk0 : 0 < j.toNat := by omega
    have hkM : j.toNat < span χ.D := by omega
    rcases hm j.toNat hk0 hkM with h | h
    · rw [h false, h true]
      simp only [sourceBits, Bool.false_eq_true, ite_false, ite_true, hjn]
    · rw [h false, h true]
      simp only [sourceBits, Bool.false_eq_true, ite_false, ite_true, hjn, Bool.not_false,
        Bool.not_true]
      ring
  -- the pins with two zero bits
  have hrfl : ∀ k, 0 < k → k < span χ.D → ordinarySourceLiveBit (rotate χ.D) k =
      ordinarySourceLiveBit χ.D ((span χ.D - k : ℕ) : ℤ) := by
    intro k hk hkM
    rw [ordinary_source_live_bit_reflect hχ.1.1 hI hk hkM, Nat.cast_sub hkM.le]
  have hdz : ∀ jj : ℤ, 0 < jj → jj < (span χ.D : ℕ) →
      ordinarySourceLiveBit χ.D jj = false → ordinarySourceLiveBit (rotate χ.D) jj = false →
      ∃ k : ℤ, 0 < k ∧ k < (span χ.D : ℕ) ∧
        (ordinarySourceLiveBit χ.D k = true ∨ ordinarySourceLiveBit (rotate χ.D) k = true) ∧
        (L k).rows = (L jj).rows ∧ (L k).cols = (L jj).cols := by
    intro jj hjj0 hjjM hf hfo
    have hjn : ((jj.toNat : ℕ) : ℤ) = jj := Int.toNat_of_nonneg hjj0.le
    have hk0 : 0 < jj.toNat := by omega
    have hkM : jj.toNat < span χ.D := by omega
    rw [← hjn] at hf hfo
    have hgapeq := tts_source_gaps_equal hχ hW hHH hI hph hTT hF hNF hN hj hjM hAs F₁ Z₁ F₂ Z₂
      hsrc _ hB c₁ c₂ hgap₁ hgap₂
    obtain ⟨hZc, hZs, -, -⟩ := spZ_spec χ.ω s t hTT.2.2
    have hαZ : noTailTopEval χ.ω.width
        (X - C (ttAlpha (spZ χ.ω s t hTT.2.2) χ.ω.width)) =
        noTailPanelMonic (cellProfile (spZ χ.ω s t hTT.2.2)).2 :=
      ttAlpha_spec hZc hw0 (hZs.trans rfl)
    have hLm : ∀ σ k, 0 < k → k < span χ.D →
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k 0
          (Fin.last χ.ω.width) =
          -(noTailTopEval χ.ω.width (X - C (ttAlpha χ.ω.W χ.ω.width)))⁻¹ →
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k =
          (if σ then normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hgR) Vo.physicalInverse
            else normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hgF) V.physicalInverse) := by
      intro σ k hk hkM hb
      cases σ
      · have e := (hband k hk hkM).2.2.1
        simp only [Int.toNat_natCast] at e
        have hfl := hliveF k hk hkM ((hcorner false k).mpr hb)
        simp only [Bool.false_eq_true, ite_false]
        rw [e, tts_phys_eq_of_flags (L k) V hfl.1 hfl.2]
      · have e := (hband k hk hkM).2.2.2
        simp only [Int.toNat_natCast] at e
        have hfl := hliveT k hk hkM ((hcorner true k).mpr hb)
        simp only [ite_true]
        rw [e, tts_phys_eq_of_flags (Lo k) Vo hfl.1 hfl.2]
    obtain ⟨k, hk, hkx⟩ := tts_double_zero_pins hχ hW hHH hI hH hEq hph hTT hF hNF hNH hj hjM hAs
      hk0 hkM hf hfo (ttAlpha χ.ω.W χ.ω.width) _ hα hαZ F₁ Z₁ F₂ Z₂ hsrc hgapeq
      (fun σ => if σ then normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hgR) Vo.physicalInverse
        else normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) hgF) V.physicalInverse)
      hLm (by simpa using href)
    have hkpos : 0 < k ∧ k < span χ.D := by omega
    refine ⟨(k : ℤ), by exact_mod_cast hkpos.1, by exact_mod_cast hkpos.2, ?_, ?_, ?_⟩
    · rcases hk with rfl | rfl
      · cases hb : ordinarySourceLiveBit χ.D (k : ℤ) <;>
          cases hb' : ordinarySourceLiveBit (rotate χ.D) (k : ℤ)
        · exact absurd (hb.trans hb'.symm) hAs
        · exact Or.inr rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
      · have hu := hrfl j hj hjM
        have hv := hrfl (span χ.D - j) hkpos.1 hkpos.2
        have hsub : span χ.D - (span χ.D - j) = j := by omega
        rw [hsub] at hv
        cases hb : ordinarySourceLiveBit χ.D (j : ℤ) <;>
          cases hb' : ordinarySourceLiveBit (rotate χ.D) (j : ℤ)
        · exact absurd (hb.trans hb'.symm) hAs
        · left; rw [← hu]; exact hb'
        · right; rw [hv]; exact hb
        · exact absurd (hb.trans hb'.symm) hAs
    · refine Finset.ext fun c => ?_
      have h1 := (hLb (k : ℤ) (by exact_mod_cast hkpos.1) (by exact_mod_cast hkpos.2)).1 c
      have h2 := (hLb jj hjj0 hjjM).1 c
      simp only [Int.toNat_natCast] at h1
      rw [h1.1, h2.1]
      exact (hkx c).1.symm
    · refine Finset.ext fun c => ?_
      have h1 := (hLb (k : ℤ) (by exact_mod_cast hkpos.1) (by exact_mod_cast hkpos.2)).1 c
      have h2 := (hLb jj hjj0 hjjM).1 c
      simp only [Int.toNat_natCast] at h1
      rw [h1.2, h2.2]
      exact (hkx c).2.symm
  have hmain := tts_pin_words_of_comparisons_all hH hUsc hp0 hUsw
    (by have : (span H : ℤ) = (span χ.D : ℤ) * χ.ω.period.toNat + χ.ω.width := by
          exact_mod_cast hSH
        exact this)
    V Z Vo L Lo a t' ((hV a).1.mpr hx) ((hV t').2.mpr hy) hZr' hZc' hV hLw
    (toeplitzGaugeUnit (χ.ω.width + 1) hgF) (toeplitzGaugeUnit (χ.ω.width + 1) hgR)
    ((h : PowerSeries CohField) * (g : PowerSeries CohField)) hB F₁ F₂ Z₁ Z₂ c₁ c₂ cU hc₁ hc₂ hcU
    hgap₁ hgap₂ hgap' href
    (fun j => ordinarySourceLiveBit χ.D j) (fun j => ordinarySourceLiveBit (rotate χ.D) j)
    (fun j => ttReadingCornerBits χ.ω.W (oneTailOriginalRead H hH hNH) χ.ω.period.toNat
      χ.ω.width false j.toNat)
    (fun j => ttReadingCornerBits χ.ω.W (oneTailOriginalRead H hH hNH) χ.ω.period.toNat
      χ.ω.width true j.toNat)
    hcount
    (fun j hj0 hjM ha => by
      have hjn : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg hj0.le
      have hfl := hliveF j.toNat (by omega) (by omega) ha
      rw [hjn] at hfl
      exact hfl)
    (fun j hj0 hjM ha => by
      have hjn : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg hj0.le
      have hfl := hliveT j.toNat (by omega) (by omega) ha
      rw [hjn] at hfl
      rw [tts_phys_eq_of_flags (Lo j) Vo hfl.1 hfl.2])
    hpair hdz
  -- transfer to the given overlap
  obtain ⟨hXY, hxa, hyb⟩ := calibration_unique hcal₀ hlo hhi
  intro j' hj' hjM' c hc0 hcw
  rw [hxa, hyb]
  have hXYc := hXY c hc0 hcw
  rw [hXYc.1, hXYc.2]
  rcases hmain j' hj' hjM' c hc0 hcw with h | h
  · exact Or.inl h
  · right
    rw [hty] at h
    exact h

end SkewRestorationBash
