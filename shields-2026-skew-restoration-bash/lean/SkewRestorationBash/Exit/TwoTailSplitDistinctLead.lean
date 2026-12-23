/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitDistinctOcc
import SkewRestorationBash.Exit.TwoTailSplitSourcePair
import SkewRestorationBash.Exit.TwoTailSplitFlagsOuter

/-!
# The leading block of the pin window at distinct end primes

At equal end spans with distinct end primes, each reading of the connected mate carries exactly one
of the two end roots at the first interior pin: the sum of the two mate windows has, at each root,
the residue of one source occurrence, so exactly one reading is occupied there, and a reading
cannot be occupied at both roots because its corner would be both `-1/m_L` and `-1/m_R`.  The cap
gauge of each reading at its own root is the right coframe of its board, the two mate caps have the
ranks of the two boards because their sum is the source sum, and the leading words of the window
follow from the caps as in the equal-prime case.

Sorry-free.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)

section DistinctLead

/-- **The leading words of a window whose cap has the flags of its pole board.** -/
theorem tts_lead_words_of_pole {N B p : ℕ} (D : NoTailRead N) (hD : IsConnectedSkew D.diagram)
    (hB1 : B + 1 ≤ N + 1) (hc : HasPhysicalSquareCutBefore D.diagram (B + 1))
    (hJ : 1 * p + (B + 1) ≤ N + 1) (hp0 : 0 < p) (cap : OneTailActualCap D.diagram B)
    (β : markedCapLowerField B) {r : ℕ} {E : BetaDiagram (r + 1)}
    {P : Matrix (Fin (B + 1)) (Fin (B + 1)) PhysicalCoframeField}
    (Pole : ConnectedMarkedPole (w := B) E
      (liveCapGaugeResidue β cap.lowerInverse cap.no_zero) β P)
    (hgR : PowerSeries.trunc (B + 1) (liveCapGaugeResidue β cap.lowerInverse cap.no_zero :
      PowerSeries (markedCapLowerField B)) = PowerSeries.trunc (B + 1) Pole.right)
    (hcard : cap.cols.card = r + 1)
    (hE : ∀ x : Fin (B + 1),
      (strideWindow hJ x ∈ Set.range (wholeProperRows (cellProfile D.diagram).2 D.top) ↔
        (x.val : ℤ) ∈ Set.range E.row) ∧
      (strideWindow hJ x ∈ Set.range (wholeProperCols (cellProfile D.diagram).2 D.top) ↔
        (x.val : ℤ) ∈ Set.range E.col)) :
    ∃ t' : ℕ, (∀ x : ℕ, x ≤ B → (Xw D.diagram ((1 * p + x : ℕ) : ℤ) = 1 ↔
      1 ≤ x ∧ Xw D.diagram (x : ℤ) = 1)) ∧ 1 ≤ t' ∧ t' ≤ B ∧
      Yw D.diagram ((1 * p : ℕ) : ℤ) = 1 ∧ Yw D.diagram (t' : ℤ) = 1 ∧
      ∀ x : ℕ, x ≤ B → 1 ≤ x → (Yw D.diagram ((1 * p + x : ℕ) : ℤ) = 1 ↔
        Yw D.diagram (x : ℤ) = 1 ∧ x ≠ t') := by
  obtain ⟨t', ht', hfl⟩ := tts_end_flags_of_pole cap β Pole hgR hcard (strideWindow hJ) hE
  obtain ⟨h1, h2, h3, h4, h5⟩ := tts_leading_words D hD hB1 hc hJ hp0 cap t' ht' hfl
  exact ⟨t'.val, h1, h2, by have := t'.isLt; omega, h3, h4, h5⟩

end DistinctLead

/-- **The leading block of the pin-1 window of each mate reading, with distinct end primes.**  For
`B = width − cf.val`, each reading has a column `t'` such that the window has the rows of the cap
and the columns of the cap with `t'` replaced by `0`, on `x ≤ B`. -/
def TtsDistinctLeadWords : Prop :=
  ∀ (H : Diagram) (χ : Chart) (N : ℕ) (s t : ℤ),
    χ.IsSourceMinimal (χ.ω.compose χ.D) → χ.ω.W.Nonempty → χ.ω.case = .a →
    SkewRibbonPeriod.interior χ.D = ∅ → ∀ (hH : IsConnectedSkew H),
    cellSchur (χ.ω.compose χ.D) = cellSchur H → χ.ω.IsPhases s t → TwoTailSector χ.ω s t →
    span (χ.ω.compose χ.D) = N + 1 → ∀ (hNH : span H = N + 1),
    (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false) →
    (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit (rotate χ.D) j = false) →
    ∀ (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
      (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
      (cf ct : Fin (χ.ω.width + 1)),
    BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf →
    BlockCorner.ReaderStart (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr)
      ct →
    t < (cf.val : ℤ) → (χ.ω.width : ℤ) - s < ct.val → cf.val = ct.val →
    TtsSplitCuts χ cf ct →
    (∀ (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF' : span (χ.ω.compose χ.D) = N + 1),
      TtsEndDistinct χ hF hNF' cf.val) →
    ∀ σ : Bool, ∃ t' : ℕ,
      (∀ x : ℕ, x ≤ χ.ω.width - cf.val →
        (Xw (oneTailOriginalRead H hH hNH σ).diagram ((1 * χ.ω.period.toNat + x : ℕ) : ℤ) = 1 ↔
          1 ≤ x ∧ Xw (oneTailOriginalRead H hH hNH σ).diagram (x : ℤ) = 1)) ∧
      1 ≤ t' ∧ t' ≤ χ.ω.width - cf.val ∧
      Yw (oneTailOriginalRead H hH hNH σ).diagram ((1 * χ.ω.period.toNat : ℕ) : ℤ) = 1 ∧
      Yw (oneTailOriginalRead H hH hNH σ).diagram (t' : ℤ) = 1 ∧
      ∀ x : ℕ, x ≤ χ.ω.width - cf.val → 1 ≤ x →
        (Yw (oneTailOriginalRead H hH hNH σ).diagram ((1 * χ.ω.period.toNat + x : ℕ) : ℤ) = 1 ↔
          Yw (oneTailOriginalRead H hH hNH σ).diagram (x : ℤ) = 1 ∧ x ≠ t')

set_option maxHeartbeats 6400000 in
-- The end components, both roots, both readings and the caps are assembled in one context.
/-- **The leading block of the pin-1 window of each mate reading, with distinct end primes.** -/
theorem tts_distinct_lead_words : TtsDistinctLeadWords := by
  intro H χ N s t hχ hW hHH hI hH hs hph hTT hNF hNH hz0 hz1 hcut hcutr cf ct hcf hct htf hst hcc
    hcuts hD
  classical
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  obtain ⟨hs0, ht0, hnon⟩ := hTT
  have hDF := hD hF hNF
  obtain ⟨b, a, hf, hl, htb, hbs, hba, haw, DL, DR, hDL, hDR, hspL, hspR, hXL, hYL, hXR, hYR,
      hfwd, htrn⟩ := tts_end_beta_flags hχ hW hHH hph ht0 hs0 hnon
  let A := OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut
  let Bc := OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr
  obtain ⟨b1, a1, hf1, hl1, -, -, -, c1, hc1, hR1⟩ :=
    tts_split_readerStart hχ hW hHH hph ht0 hs0 hnon hNF A Bc
  obtain ⟨b2, a2, hf2, hl2, -, -, -, -, c2, hc2, hR2⟩ :=
    tts_split_readerStart_turned hχ hW hHH hph ht0 hs0 hnon hNF A Bc
  have ec1 : c1 = cf := readerStart_unique hR1 hcf
  have ec2 : c2 = ct := readerStart_unique hR2 hct
  have ea : a1 = a := placedWeak_first_unique hl1 hl
  have eb : b2 = b := placedWeak_last_unique hf2 hf
  have hcfa : (cf.val : ℤ) = a := by rw [← ec1, hc1, ea]
  have hctb : (ct.val : ℤ) = (span χ.ω.W : ℤ) - b := by rw [← ec2, hc2, eb]; rfl
  have hwspan : (span χ.ω.W : ℤ) = (χ.ω.width : ℤ) := rfl
  have hab : a = (χ.ω.width : ℤ) - b := by omega
  have hb0 : 0 ≤ b := hf.ordered
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  obtain ⟨b', a', hf', hl', -, -, -, hmc⟩ :=
    tts_split_mate_cuts hχ hW hHH hph ht0 hs0 hnon hNF hF hH hs hcut hcutr
  have e1 : b' = b := placedWeak_last_unique hf' hf
  have e2 : a' = a := placedWeak_first_unique hl' hl
  rw [e1, e2] at hmc
  obtain ⟨hd₀, hd₁⟩ := hmc hab
  have hp0 : 0 < χ.ω.period.toNat := by omega
  have hBpos : 0 < b.toNat := by omega
  have hBw : b.toNat ≤ χ.ω.width := by omega
  have haN : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
  have hbN : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb0
  have hcfN : cf.val = a.toNat := by omega
  have hctN : ct.val = a.toNat := by omega
  have hwab : χ.ω.width = a.toNat + b.toNat := by omega
  have hBcf : χ.ω.width - cf.val = b.toNat := by omega
  have hNsp : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hSF
  have hspos : 0 < span χ.D * χ.ω.period.toNat := Nat.mul_pos (by omega) hp0
  have hspLN : span DL = b.toNat := by omega
  have hspRN : span DR = b.toNat := by omega
  have hrDL := isConnectedSkew_rotate hDL
  have hrDR := isConnectedSkew_rotate hDR
  obtain ⟨W1, W2, W3, W4, W5, W6⟩ := tts_split_trail_words hχ hW hHH hI hph ht0 hs0 hz0 hM hf
    htb hbs hba haw hDL hDR hspL hspR hXL hYL hXR hYR hab
  have cutAF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) a.toNat := by
    rw [← hcfN]
    exact physical_cut_of_bal A hcut (by omega) hcf.bal0
  have cutAT : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) a.toNat := by
    rw [← hctN]
    exact physical_cut_of_bal Bc hcutr (by omega) hct.bal0
  -- the end Schur functions differ
  have hNe : cellSchur DL ≠ cellSchur DR := by
    have hDa : TtsEndDistinct χ hF hNF a.toNat := hcfN ▸ hDF
    exact tts_schur_ne_of_distinct hDa hDL hDR hspLN hspRN hwab.symm (by omega) (by omega)
      cutAF hcut cutAT hcutr W1 W3
  have hMp : 2 * χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat := Nat.mul_le_mul_right _ hM
  have hJ : 1 * χ.ω.period.toNat + (b.toNat + 1) ≤ N + 1 := by omega
  have hBp : b.toNat < χ.ω.period.toNat := by omega
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNsp
  have hN' : span χ.D * χ.ω.period.toNat ≤ N + 1 := by omega
  have hB1 : b.toNat + 1 ≤ N + 1 := by omega
  have h₀ : 0 + (b.toNat + 1) ≤ N + 1 := by omega
  have hpos1 : 0 < 1 * χ.ω.period.toNat := by omega
  -- the two source readings and their roots
  obtain ⟨αf, αt, Pf, Pt, rf, lf, rt, lt, hαf, hαt, hPf, hPt, hρf, hρt, hResf, hRest, hc1, hc2,
      cutsF, cutsFr⟩ := tts_split_source_pair_of hχ hW hHH hI hph ht0 hs0 hnon hz0 hM hNF hf hl
    htb hba haw hDL hDR hspL hspR hXL hYL hXR hYR hab
  let rdS := oneTailOriginalRead (χ.ω.compose χ.D) hF hNF
  let rdH := oneTailOriginalRead H hH hNH
  let capS : ∀ σ : Bool, OneTailActualCap (rdS σ).diagram b.toNat
    | false => OneTailActualCap.ofCut (χ.ω.compose χ.D) b.toNat cutsF.1
    | true => OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) b.toNat cutsFr.1
  let capH : ∀ σ : Bool, OneTailActualCap (rdH σ).diagram b.toNat
    | false => OneTailActualCap.ofCut H b.toNat hd₀
    | true => OneTailActualCap.ofCut (rotate H) b.toNat hd₁
  have hconnS : ∀ σ : Bool, IsConnectedSkew (rdS σ).diagram := by
    intro σ; cases σ
    · exact hF
    · exact isConnectedSkew_rotate hF
  have hconnH : ∀ σ : Bool, IsConnectedSkew (rdH σ).diagram := by
    intro σ; cases σ
    · exact hH
    · exact isConnectedSkew_rotate hH
  have hcL : ∀ σ : Bool, HasPhysicalSquareCutBefore (rdS σ).diagram (b.toNat + 1) ∧
      HasPhysicalSquareCutBefore (rdS σ).diagram (1 * χ.ω.period.toNat) ∧
      HasPhysicalSquareCutBefore (rdS σ).diagram (1 * χ.ω.period.toNat + (b.toNat + 1)) := by
    intro σ; cases σ
    · exact ⟨cutsF.1, cutsF.2.1, cutsF.2.2⟩
    · exact ⟨cutsFr.1, cutsFr.2.1, cutsFr.2.2⟩
  have hwL : ∀ σ : Bool, ∀ k : ℕ, k ≤ b.toNat →
      Xw (rdS σ).diagram ((1 * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw (cond σ (rotate DR) DL) k ∧
        Yw (rdS σ).diagram ((1 * χ.ω.period.toNat + k : ℕ) : ℤ) =
          Yw (cond σ (rotate DR) DL) k := by
    intro σ; cases σ
    · exact W5
    · exact W6
  have hspRrot : span (rotate DR) = b.toNat := by rw [span_rotate]; exact hspRN
  -- the forward window is regular at the root of the turned prime, and conversely
  obtain ⟨Pf0, hPf0, hZf⟩ := tts_window_regular_of_ne (a := 1 * χ.ω.period.toNat) (rdS false)
    (hconnS false) hBpos hpos1 h₀ hJ (hcL false).1 (hcL false).2.1 (hcL false).2.2 (capS false)
    hDL hrDR hspLN (hwL false) αt hαt (by rw [cellSchur_rotate]; exact hNe)
  obtain ⟨Pt0, hPt0, hZt⟩ := tts_window_regular_of_ne (a := 1 * χ.ω.period.toNat) (rdS true)
    (hconnS true) hBpos hpos1 h₀ hJ (hcL true).1 (hcL true).2.1 (hcL true).2.2 (capS true)
    hrDR hDL hspRrot (hwL true) αf hαf (by rw [cellSchur_rotate]; exact hNe.symm)
  have hPfe : Pf = Pf0 := by
    apply Matrix.map_injective (f := positiveRawEmbedding) positiveRawEmbedding.injective
    change Pf.map positiveRawEmbedding = Pf0.map positiveRawEmbedding
    rw [hPf, hPf0, tts_band_eq (rdS false) hJ]
  have hPte : Pt = Pt0 := by
    apply Matrix.map_injective (f := positiveRawEmbedding) positiveRawEmbedding.injective
    change Pt.map positiveRawEmbedding = Pt0.map positiveRawEmbedding
    rw [hPt, hPt0, tts_band_eq (rdS true) hJ]
  rw [← hPfe] at hZf
  rw [← hPte] at hZt
  have hSf0 : PowerSeries.constantCoeff (rf * lf) = 1 := by
    apply (algebraMap (markedCapLowerField b.toNat) PhysicalCoframeField).injective
    rw [map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hρf 0 (Nat.zero_le _)]
    simp
  have hSt0 : PowerSeries.constantCoeff (rt * lt) = 1 := by
    apply (algebraMap (markedCapLowerField b.toNat) PhysicalCoframeField).injective
    rw [map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hρt 0 (Nat.zero_le _)]
    simp
  have hFsf : HasClearedLiveMatrix (markedCapRawEval b.toNat) αf (Pf + Pt)
      (-coframeTensor b.toNat 1 (rf * lf)) :=
    cleared_live_matrix_add_zero (markedCapRawEval b.toNat) αf hResf hZt
  have hFst : HasClearedLiveMatrix (markedCapRawEval b.toNat) αt (Pf + Pt)
      (-coframeTensor b.toNat 1 (rt * lt)) := by
    have h := cleared_live_matrix_add_zero (markedCapRawEval b.toNat) αt hRest hZf
    rwa [add_comm] at h
  -- the mate cuts and the band sum
  obtain ⟨b', a', hf', hl', -, -, -, hpinH⟩ :=
    tts_split_mate_pin_cuts hχ hW hHH hI hph ht0 hs0 hnon hz0 hM hSF hH hs
  have e₁ : b' = b := placedWeak_last_unique hf' hf
  have e₂ : a' = a := placedWeak_first_unique hl' hl
  rw [e₁, e₂] at hpinH
  obtain ⟨hpinHf, hpinHr⟩ := hpinH hab
  have cutsH : TtsPinCuts H χ.ω.period.toNat b.toNat 1 :=
    ⟨hd₀, cH.1 1 one_pos (by omega), by rw [one_mul]; exact hpinHf⟩
  have cutsHr : TtsPinCuts (rotate H) χ.ω.period.toNat b.toNat 1 :=
    ⟨hd₁, cHr.1 1 one_pos (by omega), by rw [one_mul]; exact hpinHr⟩
  have cHσ : ∀ σ, TtsPinCuts (rdH σ).diagram χ.ω.period.toNat b.toNat 1
    | false => cutsH
    | true => cutsHr
  have hpair := ordinary_one_tail_original_band_pair hF hH hs hNF hNH hN hpw (j := 1)
    (by omega)
  have hJw : 1 * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by omega
  have hSmaps' : (Pf + Pt).map positiveRawEmbedding =
      oneTailBand (rdH false) χ.ω.period.toNat b.toNat 1 +
        oneTailBand (rdH true) χ.ω.period.toNat b.toNat 1 := by
    rw [Matrix.map_add _ (fun x y => map_add _ x y), hPf, hPt,
      tts_band_corner (rdH false) hBw hJw, tts_band_corner (rdH true) hBw hJw,
      tts_band_corner (rdS false) hBw hJw, tts_band_corner (rdS true) hBw hJw]
    ext x y
    have h := congrFun (congrFun hpair (Fin.castLE (by omega : b.toNat + 1 ≤ χ.ω.width + 1) x))
      (Fin.castLE (by omega : b.toNat + 1 ≤ χ.ω.width + 1) y)
    simp only [Matrix.add_apply, Matrix.submatrix_apply] at h ⊢
    exact h.symm
  have hSmaps : (Pf + Pt).map positiveRawEmbedding =
      (rdH false).Q.submatrix (strideWindow hJ) (strideWindow hJ) +
        (rdH true).Q.submatrix (strideWindow hJ) (strideWindow hJ) := by
    rw [hSmaps', tts_band_eq (rdH false) hJ, tts_band_eq (rdH true) hJ]
  -- one reading is occupied at each root
  obtain ⟨ρf, PF, rF, EF, PoleF, hPF, hEF, hmonF, hcorF, hTF, -⟩ := tts_one_occupied hBpos h₀ hJ
    rdH (fun σ => ⟨(cHσ σ).1, (cHσ σ).2.1, (cHσ σ).2.2⟩) capH αf (rf * lf) hSf0 (Pf + Pt)
    hFsf hSmaps
  obtain ⟨ρt, PT, rT, ET, PoleT, hPT, hET, hmonT, hcorT, hTT', -⟩ := tts_one_occupied hBpos h₀ hJ
    rdH (fun σ => ⟨(cHσ σ).1, (cHσ σ).2.1, (cHσ σ).2.2⟩) capH αt (rt * lt) hSt0 (Pf + Pt)
    hFst hSmaps
  -- the two roots are carried by different readings
  have hmonDL : noTailPanelMonic (cellProfile DL).2 = noTailTopEval b.toNat (X - C αf) := hαf.symm
  have hmonDR : noTailPanelMonic (cellProfile (rotate DR)).2 =
      noTailTopEval b.toNat (X - C αt) := hαt.symm
  have hne : ρf ≠ ρt := by
    intro heq
    subst heq
    have h1 := hcorF.symm.trans hcorT
    rw [neg_inj, inv_inj] at h1
    have h2 : noTailPanelMonic (cellProfile DL).2 = noTailPanelMonic (cellProfile (rotate DR)).2 :=
      hmonDL.trans (h1.trans hmonDR.symm)
    exact hNe ((ordinary_no_tail_same_monic_schur hDL hrDR h2).trans (cellSchur_rotate DR))
  -- the board ranks
  have hrF : rF = (cellProfile DL).1 :=
    ordinary_rank_eq_of_same_connected_monic _ _ completeIntoCohField
      ordinary_native_complete_eval_injective (hmonF.trans hαf)
  have hrT : rT = (cellProfile (rotate DR)).1 :=
    ordinary_rank_eq_of_same_connected_monic _ _ completeIntoCohField
      ordinary_native_complete_eval_injective (hmonT.trans hαt)
  -- the cap gauges
  have hgF := tts_pole_gauge_of_tensor PoleF (tts_cap_gauge_one (capH ρf) αf) (rf * lf) hSf0 hTF
  have hgT := tts_pole_gauge_of_tensor PoleT (tts_cap_gauge_one (capH ρt) αt) (rt * lt) hSt0 hTT'
  have hcrF := tts_creation_of_trunc (capH ρf) αf PoleF hgF
  have hcrT := tts_creation_of_trunc (capH ρt) αt PoleT hgT
  have hlF := tts_cap_card_le (capH ρf) αf PoleF.connected PoleF.width hcrF
  have hlT := tts_cap_card_le (capH ρt) αt PoleT.connected PoleT.width hcrT
  -- the cap ranks sum to the source cap ranks
  have hsum := tts_cap_rank_sum hF hH hs hNF hNH hN hpw hM hBw cutsF cutsFr cutsH cutsHr
    (OneTailActualCap.ofCut (χ.ω.compose χ.D) b.toNat cutsF.1)
    (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) b.toNat cutsFr.1)
    (OneTailActualCap.ofCut H b.toNat hd₀) (OneTailActualCap.ofCut (rotate H) b.toNat hd₁)
  have h1 := hc1 cutsF.1
  have h2 := hc2 cutsFr.1
  have hsumc : (capH ρf).cols.card + (capH ρt).cols.card = rF + 1 + (rT + 1) := by
    have : (capH false).cols.card + (capH true).cols.card = rF + 1 + (rT + 1) := by
      change (OneTailActualCap.ofCut H b.toNat hd₀).cols.card +
        (OneTailActualCap.ofCut (rotate H) b.toNat hd₁).cols.card = _
      omega
    cases ρf <;> cases ρt <;> simp at hne <;> omega
  have hcardF : (capH ρf).cols.card = rF + 1 := by omega
  have hcardT : (capH ρt).cols.card = rT + 1 := by omega
  intro σ
  rw [hBcf]
  have hσ : σ = ρf ∨ σ = ρt := by
    cases σ <;> cases ρf <;> cases ρt <;> simp at hne ⊢
  rcases hσ with rfl | rfl
  · exact tts_lead_words_of_pole (rdH σ) (hconnH σ) hB1 (cHσ σ).1 hJ hp0 (capH σ) αf PoleF hgF
      hcardF hEF
  · exact tts_lead_words_of_pole (rdH σ) (hconnH σ) hB1 (cHσ σ).1 hJ hp0 (capH σ) αt PoleT hgT
      hcardT hET

end SkewRestorationBash
