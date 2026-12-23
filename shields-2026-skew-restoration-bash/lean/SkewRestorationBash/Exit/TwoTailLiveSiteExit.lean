/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LiveSiteExit
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSector
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSourceBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCalibration
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailReferenceProducts
import SkewRestorationBash.Exit.LiveSiteCornerPins
import SkewRestorationBash.Exit.TwoTailOneTailLiveSiteWindows
import SkewRestorationBash.Exit.RibbonOrdinaryAsymCreationProduct
import SkewRestorationBash.Exit.LiveSitePole

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/LiveSiteExit.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSector`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# The mate of a nonasymmetric source with a live site, in the nonspanning case

For a source whose reflected coarse steps agree and which has a live interior step, the mate either
has the spanning pair of flags at that step or has paired readings of its two actual caps, and in
the second case its two marked bands at every interior pin are the zero references of those
readings, minus the live-site correction when the source bit is live, plus and minus a defect that
vanishes on and above the diagonal.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

section Exit

/-- **The nonspanning live-site case.** -/
theorem tt_live_site_exit_core {H : Diagram} {χ : Chart} {N : ℕ} {s₀ t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s₀ t) (hTT : TwoTailSector χ.ω s₀ t)
    (hshort : s₀ < χ.ω.widthZ)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (Polynomial.X - Polynomial.C α) =
      noTailPanelMonic (cellProfile χ.ω.W).2)
    {j₀ : ℕ} (hj₀ : 0 < j₀) (hjM₀ : j₀ < span χ.D)
    (hlf₀ : ordinarySourceLiveBit χ.D j₀ = true)
    (hna : ∀ j, 0 < j → j < span χ.D →
      ordinarySourceLiveBit χ.D j = ordinarySourceLiveBit (rotate χ.D) j)
    (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1)) :
    ∃ (U : Diagram) (hU : IsConnectedSkew U) (hUw : span U = χ.ω.width)
      (a b : Fin (χ.ω.width + 1)),
      (∀ k : ℕ, k ≤ χ.ω.width →
        Xw H ((j₀ * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw U (k : ℤ) ∧
          Yw H ((j₀ * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw U (k : ℤ)) ∧
      (a.val : ℤ) ∈ betaX U ∧ ((χ.ω.width : ℤ) - b.val) ∈ betaY U ∧
      (OneTailClosedFlags.ofSpan U hU hUw).OmitsRow
        (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard a ∧
      (OneTailClosedFlags.ofSpan (rotate U) (isConnectedSkew_rotate hU)
        (span_rotate.trans hUw)).OmitsRow
        (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard b ∧
      noTailTopEval χ.ω.width (Polynomial.X - Polynomial.C α) =
        noTailPanelMonic (cellProfile U).2 ∧
      (OrdinaryZeroSpans U (a.val : ℤ) ((χ.ω.width : ℤ) - b.val) ∨
      ∃ (Ra Rb Sa Sb : OrdinaryBalancedReading (rawBeforePole χ.ω.width)
          (ordinaryBalancedRaw χ.ω.width α))
        (X : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
        (r : Fin (χ.ω.width + 1) → Polynomial (markedCapLowerField χ.ω.width)),
        (∀ k, 0 < k → k < span χ.D →
          oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k =
            (mappedReading Ra).normalized (mappedReading Ra).zero.physicalInverse -
              eloopBit (ordinarySourceLiveBit χ.D k) • liveSiteCorrection Ra Rb + X k ∧
          oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width k =
            (mappedReading Rb).normalized (mappedReading Rb).zero.physicalInverse -
              eloopBit (ordinarySourceLiveBit χ.D k) • liveSiteCorrection Ra Rb - X k) ∧
        (∀ j ≤ span χ.D, ∀ x y : Fin (χ.ω.width + 1), x ≤ y → X j x y = 0) ∧
        noTailTopEval χ.ω.width (r (Fin.last χ.ω.width)) = 1 ∧
        (r (Fin.last χ.ω.width)).eval α = 1 ∧
        OrdinarySourceBandDecomposition (isConnectedSkew_of_isSourceMinimal hχ) hNF (span χ.D)
          χ.ω.period.toNat χ.ω.width (poleTensor α r)
          (fun σ => if σ then (mappedReading Sb).normalized (mappedReading Sb).zero.physicalInverse
            else (mappedReading Sa).normalized (mappedReading Sa).zero.physicalInverse)
          (sourceBits χ.D) ∧
        ZeroBitPairSum
          (fun σ => if σ then (mappedReading Sb).normalized (mappedReading Sb).zero.physicalInverse
            else (mappedReading Sa).normalized (mappedReading Sa).zero.physicalInverse)
          (fun σ => if σ then (mappedReading Rb).normalized (mappedReading Rb).zero.physicalInverse
            else (mappedReading Ra).normalized (mappedReading Ra).zero.physicalInverse) ∧
        (∀ σ k, 0 < k → k < span χ.D →
          readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width σ k =
            ordinarySourceLiveBit χ.D k) ∧
        MateDecomposition (M := span χ.D) (p := χ.ω.period.toNat) hH hNH α r
          (fun σ => if σ then (mappedReading Rb).normalized (mappedReading Rb).zero.physicalInverse
            else (mappedReading Ra).normalized (mappedReading Ra).zero.physicalInverse)
          (readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width) X ∧
        Ra.cap = (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard ∧
        (∀ i : Fin (χ.ω.width + 1), (i ∈ Ra.live.rows ↔ (i.val : ℤ) ∈ betaX U) ∧
          (i ∈ Ra.live.cols ↔ (i.val : ℤ) ∈ betaY U)) ∧
        Ra.zero.rows = Ra.live.rows.erase a ∧ Ra.zero.cols = Ra.live.cols.erase b.rev ∧
        Rb.cap = (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard ∧
        ordinaryCapTurn Rb.zero.physicalInverse = Ra.zero.physicalInverse) := by
  classical
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ := ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by rw [← hNF]; exact hSF
  have hlt₀ : ordinarySourceLiveBit (rotate χ.D) j₀ = true := (hna j₀ hj₀ hjM₀) ▸ hlf₀
  have hc₀ : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
    simpa using cF.2 0 (by omega)
  have hc₁ : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1) := by
    simpa using cFr.2 0 (by omega)
  obtain ⟨U, hU, hUw, a, b, hwords₀, hax, hbY, hOB, hOC, hUm, hmate⟩ := tt_mate_live_site_data hχ hW
    hHH hI hH hs hph hTT hshort hNF hNH α hα hj₀ hjM₀ hlf₀ hlt₀ hd₀ hd₁
  refine ⟨U, hU, hUw, a, b, hwords₀, hax, hbY, hOB, hOC, hUm, ?_⟩
  rcases hmate with hspan | ⟨Ra, Rb, ⟨-, -, hl, hr, hq1, hq2, hRL, hRZ, hRL', hRZ', -, -, -, -, hRcap,
    hRg, hRcap', hRg', hbf, hbt⟩, hVflags, hZrflags, hZcflags⟩
  · exact Or.inl hspan
  right
  obtain ⟨Sa, Sb, -, hSl, hSr, hSq1, hSq2, hSRL, hSRZ, hSRL', hSRZ', hSca, -, hScb, -, hScap, hSg,
    hScap', hSg', hdec⟩ := tt_source_band_decomposition_balanced hχ hW hHH hI hph hTT hshort hF hNF α hα
    hc₀ hc₁
  have hFTop := (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top
  have hHTop := (oneTailOriginalRead H hH hNH false).top
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hmp : χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat :=
    Nat.le_mul_of_pos_left _ (by omega)
  -- the creation product
  have cFp : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) χ.ω.period.toNat := by
    simpa using cF.1 1 one_pos (by omega)
  have cFrp : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) χ.ω.period.toNat := by
    simpa using cFr.1 1 one_pos (by omega)
  have cHp : HasPhysicalSquareCutBefore H χ.ω.period.toNat := by
    simpa using cH.1 1 one_pos (by omega)
  have cHrp : HasPhysicalSquareCutBefore (rotate H) χ.ω.period.toNat := by
    simpa using cHr.1 1 one_pos (by omega)
  have hconv := creation_product_eq (F := χ.ω.compose χ.D) (H := H) hω.1 (by
      have h := hχ.1.two_le_period
      have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := hχ.1.2.2.2.period_toNat_cast
      rw [← hpZ]; exact_mod_cast h) hχ.1.1 (by omega) hF hH rfl hs.symm hNF hNH hpw
    (by omega) cFp cFrp cHp cHrp
  have hw : χ.ω.width < N + 1 := by omega
  have hSchur : (cellProfile (χ.ω.compose χ.D)).2.schur = (cellProfile H).2.schur :=
    (cellSchur_of_isConnectedSkew hF).symm.trans (hs.trans (cellSchur_of_isConnectedSkew hH))
  have hpair := padded_whole_normalized_pair (cellProfile (χ.ω.compose χ.D)).2 (cellProfile H).2
    hFTop hHTop hSchur
  have hprod := gauge_product_coeff_eq hF hH hNF hNH hw hc₀ hc₁ hd₀ hd₁ Sa Sb Ra Rb hSg hSg' hRg
    hRg' hconv
  have hρ : coframeRow χ.ω.width (((mappedReading Sa).gauge : PowerSeries CohField) *
        ((mappedReading Sb).gauge : PowerSeries CohField)) =
      coframeRow χ.ω.width (((mappedReading Ra).gauge : PowerSeries CohField) *
        ((mappedReading Rb).gauge : PowerSeries CohField)) := by
    funext j
    exact hprod j.rev.val (Nat.lt_succ_iff.mp j.rev.isLt)
  have hcorr : liveSiteCorrection Sa Sb = liveSiteCorrection Ra Rb := by
    unfold liveSiteCorrection
    rw [hρ]
  -- the source windows
  have hdecF := hDecF_of_decomposition hdec
  let ε : ℕ → CohField := fun j =>
    if 0 < j ∧ j < span χ.D then eloopBit (ordinarySourceLiveBit χ.D j) else 0
  have hε : ∀ j, 0 < j → j < span χ.D → ε j = eloopBit (ordinarySourceLiveBit χ.D j) :=
    fun j hj hjM => if_pos ⟨hj, hjM⟩
  have hfit : ∀ j, j < span χ.D → j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    intro j hjM
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show j + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hSrc : ∀ j, 0 < j → j < span χ.D →
      padPath (paddedWholeCoframeCap (cellProfile (χ.ω.compose χ.D)).2 hFTop).normalized
          χ.ω.period.toNat (χ.ω.width + 1) j =
        (mappedReading Sa).normalized (mappedReading Sa).zero.physicalInverse -
          ε j • liveSiteCorrection Sa Sb ∧
      padPath (paddedWholeCoframeCap (cellProfile (χ.ω.compose χ.D)).2.rotate
          ((profile_rotate_top (cellProfile (χ.ω.compose χ.D)).2).trans hFTop)).normalized
          χ.ω.period.toNat (χ.ω.width + 1) j =
        (mappedReading Sb).normalized (mappedReading Sb).zero.physicalInverse -
          ε j • liveSiteCorrection Sa Sb := by
    intro j hj hjM
    have e1 := padWin_eq_band_false hF hNF hFTop (p := χ.ω.period.toNat) (w := χ.ω.width)
      (j := j) (hfit j hjM)
    have e2 := padWin_eq_band_true hF hNF hFTop (p := χ.ω.period.toNat) (w := χ.ω.width)
      (j := j) (hfit j hjM)
    have d1 := hdecF false j hj hjM
    have d2 := hdecF true j hj hjM
    have hs1 : sourceBits χ.D false j = ordinarySourceLiveBit χ.D j := rfl
    have hs2 : sourceBits χ.D true j = ordinarySourceLiveBit χ.D j :=
      (hna j hj hjM).symm
    rw [hs1] at d1
    rw [hs2] at d2
    rw [hε j hj hjM]
    exact ⟨e1.trans d1, e2.trans d2⟩
  -- the equality of the zero-reference sums at the live site
  have hpp : ∀ j,
      padPath (paddedWholeCoframeCap (cellProfile H).2 hHTop).normalized
          χ.ω.period.toNat (χ.ω.width + 1) j +
        padPath (paddedWholeCoframeCap (cellProfile H).2.rotate
          ((profile_rotate_top (cellProfile H).2).trans hHTop)).normalized
          χ.ω.period.toNat (χ.ω.width + 1) j =
      padPath (paddedWholeCoframeCap (cellProfile (χ.ω.compose χ.D)).2 hFTop).normalized
          χ.ω.period.toNat (χ.ω.width + 1) j +
        padPath (paddedWholeCoframeCap (cellProfile (χ.ω.compose χ.D)).2.rotate
          ((profile_rotate_top (cellProfile (χ.ω.compose χ.D)).2).trans hFTop)).normalized
          χ.ω.period.toNat (χ.ω.width + 1) j := by
    intro j
    rw [← padPath_add, ← padPath_add, hpair]
  have hz : (mappedReading Ra).normalized (mappedReading Ra).zero.physicalInverse +
        (mappedReading Rb).normalized (mappedReading Rb).zero.physicalInverse =
      (mappedReading Sa).normalized (mappedReading Sa).zero.physicalInverse +
        (mappedReading Sb).normalized (mappedReading Sb).zero.physicalInverse := by
    have eH : padPath (paddedWholeCoframeCap (cellProfile H).2 hHTop).normalized
          χ.ω.period.toNat (χ.ω.width + 1) j₀ =
        (mappedReading Ra).normalized (mappedReading Ra).zero.physicalInverse -
          liveSiteCorrection Ra Rb :=
      (padWin_eq_band_false hH hNH hHTop (p := χ.ω.period.toNat) (w := χ.ω.width)
        (j := j₀) (hfit j₀ hjM₀)).trans hbf
    have eH' : padPath (paddedWholeCoframeCap (cellProfile H).2.rotate
          ((profile_rotate_top (cellProfile H).2).trans hHTop)).normalized
          χ.ω.period.toNat (χ.ω.width + 1) j₀ =
        (mappedReading Rb).normalized (mappedReading Rb).zero.physicalInverse -
          liveSiteCorrection Ra Rb :=
      (padWin_eq_band_true hH hNH hHTop (p := χ.ω.period.toNat) (w := χ.ω.width)
        (j := j₀) (hfit j₀ hjM₀)).trans hbt
    obtain ⟨hf1, hf2⟩ := hSrc j₀ hj₀ hjM₀
    have hε₀ : ε j₀ = 1 := by
      rw [hε j₀ hj₀ hjM₀, hlf₀]
      simp [eloopBit]
    rw [hε₀, one_smul] at hf1 hf2
    have h := hpp j₀
    rw [eH, eH', hf1, hf2, hcorr] at h
    calc _ = ((mappedReading Ra).normalized (mappedReading Ra).zero.physicalInverse -
              liveSiteCorrection Ra Rb +
            ((mappedReading Rb).normalized (mappedReading Rb).zero.physicalInverse -
              liveSiteCorrection Ra Rb)) + (liveSiteCorrection Ra Rb + liveSiteCorrection Ra Rb) := by
          abel
      _ = _ := by rw [h]; abel
  -- the top corner of the mate at every pin
  obtain ⟨hZS0, hZS0'⟩ := mapped_reading_zero_corner hw0 Sa Sb hSl hSr hSRL hSRZ hSRL' hSRZ'
    hSq1 hSq2
  obtain ⟨hZR0, -⟩ := mapped_reading_zero_corner hw0 Ra Rb hl hr hRL hRZ hRL' hRZ' hq1 hq2
  have hρlast : coframeRow χ.ω.width (((mappedReading Sa).gauge : PowerSeries CohField) *
      ((mappedReading Sb).gauge : PowerSeries CohField)) (Fin.last χ.ω.width) = 1 := by
    change PowerSeries.coeff (Fin.last χ.ω.width).rev.val
      (((mappedReading Sa).gauge : PowerSeries CohField) *
        ((mappedReading Sb).gauge : PowerSeries CohField)) = 1
    rw [Fin.rev_last, Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_mul, (mappedReading Sa).unit_gauge, (mappedReading Sb).unit_gauge, one_mul]
  have hUS : liveSiteCorrection Sa Sb 0 (Fin.last χ.ω.width) =
      (positiveRawEmbedding (ordinaryBalancedRaw χ.ω.width α))⁻¹ := by
    unfold liveSiteCorrection
    simp [Matrix.vecMulVec_apply, hρlast]
  have hcor : ∀ j, 0 < j → j < span χ.D →
      padPath (paddedWholeCoframeCap (cellProfile H).2 hHTop).normalized
          χ.ω.period.toNat (χ.ω.width + 1) j 0 (Fin.last χ.ω.width) =
        (mappedReading Ra).normalized (mappedReading Ra).zero.physicalInverse 0
            (Fin.last χ.ω.width) -
          ε j * (positiveRawEmbedding (ordinaryBalancedRaw χ.ω.width α))⁻¹ := by
    intro j hj hjM
    rw [(live_site_corner_pins hF hH hs hNF hNH hFTop hHTop hN hpw hw0 cF cFr cH cHr
      (positiveRawEmbedding (ordinaryBalancedRaw χ.ω.width α))⁻¹ _ _ (liveSiteCorrection Sa Sb)
      hZS0 hZS0' hUS ε hSrc hj hjM).1, hZR0, zero_sub]
  have key := live_site_upper_zero hF hH hs hNF hNH hFTop hHTop hN hpw hM hw0 cF cFr cH cHr hc₀ hc₁
    hd₀ hd₁ (OneTailActualCap.ofCut _ _ hc₀) (OneTailActualCap.ofCut _ _ hc₁)
    (OneTailActualCap.ofCut _ _ hd₀) (OneTailActualCap.ofCut _ _ hd₁) Sa Sb Ra Rb hScap hScap'
    hRcap hRcap' hSg hSg' hRg hRg' ⟨hSl, hSr, hSRL, hSRZ, hSRL', hSRZ', hSq1, hSq2⟩
    ⟨hl, hr, hRL, hRZ, hRL', hRZ', hq1, hq2⟩ hconv ε (if_neg (fun h => absurd h.1 (lt_irrefl 0)))
    (if_neg (fun h => absurd h.2 (lt_irrefl _))) hSrc hz hcor
    (fun q j hj => live_site_hEdge hω.1 hp2 hχ.1.1 hI hH hs hFTop hHTop j hj q)
    (fun v hv ρ j hj => live_site_hSelf hω.1 hp2 hχ.1.1 hI hH hs hFTop hHTop j hj v hv ρ)
  obtain ⟨hH', hup⟩ := key
  have hbands : ∀ k, 0 < k → k < span χ.D →
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k =
        (mappedReading Ra).normalized (mappedReading Ra).zero.physicalInverse -
          eloopBit (ordinarySourceLiveBit χ.D k) • liveSiteCorrection Ra Rb +
          (fun j => if 0 < j ∧ j < span χ.D then
            padPath (paddedWholeCoframeCap (cellProfile H).2 hHTop).normalized
                χ.ω.period.toNat (χ.ω.width + 1) j -
              (mappedReading Ra).normalized (mappedReading Ra).zero.physicalInverse +
              ε j • liveSiteCorrection Ra Rb else 0) k ∧
      oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width k =
        (mappedReading Rb).normalized (mappedReading Rb).zero.physicalInverse -
          eloopBit (ordinarySourceLiveBit χ.D k) • liveSiteCorrection Ra Rb -
          (fun j => if 0 < j ∧ j < span χ.D then
            padPath (paddedWholeCoframeCap (cellProfile H).2 hHTop).normalized
                χ.ω.period.toNat (χ.ω.width + 1) j -
              (mappedReading Ra).normalized (mappedReading Ra).zero.physicalInverse +
              ε j • liveSiteCorrection Ra Rb else 0) k := by
    intro k hk hkM
    have eH : oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k =
        padPath (paddedWholeCoframeCap (cellProfile H).2 hHTop).normalized
          χ.ω.period.toNat (χ.ω.width + 1) k :=
      (padWin_eq_band_false hH hNH hHTop (p := χ.ω.period.toNat) (w := χ.ω.width)
        (j := k) (hfit k hkM)).symm
    have eH' : oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width k =
        padPath (paddedWholeCoframeCap (cellProfile H).2.rotate
          ((profile_rotate_top (cellProfile H).2).trans hHTop)).normalized
          χ.ω.period.toNat (χ.ω.width + 1) k :=
      (padWin_eq_band_true hH hNH hHTop (p := χ.ω.period.toNat) (w := χ.ω.width)
        (j := k) (hfit k hkM)).symm
    have h' : padPath (paddedWholeCoframeCap (cellProfile H).2.rotate
          ((profile_rotate_top (cellProfile H).2).trans hHTop)).normalized
          χ.ω.period.toNat (χ.ω.width + 1) k =
        (mappedReading Rb).normalized (mappedReading Rb).zero.physicalInverse -
          (padPath (paddedWholeCoframeCap (cellProfile H).2 hHTop).normalized
              χ.ω.period.toNat (χ.ω.width + 1) k -
            (mappedReading Ra).normalized (mappedReading Ra).zero.physicalInverse +
            ε k • liveSiteCorrection Ra Rb) - ε k • liveSiteCorrection Ra Rb := hH' k hk hkM
    beta_reduce
    rw [if_pos (show 0 < k ∧ k < span χ.D from ⟨hk, hkM⟩), ← hε k hk hkM, eH, eH', h']
    constructor <;> abel
  -- the corner bits of the mate are the bits of the source
  have hχ'0 : positiveRawEmbedding (ordinaryBalancedRaw χ.ω.width α) ≠ 0 :=
    balancedRaw_embed_ne_zero hw0 α
  have hbits : ∀ σ k, 0 < k → k < span χ.D →
      readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width σ k =
        ordinarySourceLiveBit χ.D k := by
    intro σ k hk hkM
    have hc := live_site_corner_pins hF hH hs hNF hNH hFTop hHTop hN hpw hw0 cF cFr cH cHr
      (positiveRawEmbedding (ordinaryBalancedRaw χ.ω.width α))⁻¹ _ _ (liveSiteCorrection Sa Sb)
      hZS0 hZS0' hUS ε hSrc hk hkM
    have e1 : oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k 0
        (Fin.last χ.ω.width) = -(ε k * (positiveRawEmbedding (ordinaryBalancedRaw χ.ω.width α))⁻¹) :=
      (congrArg (fun Q : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField =>
        Q 0 (Fin.last χ.ω.width))
        (padWin_eq_band_false hH hNH hHTop (p := χ.ω.period.toNat) (w := χ.ω.width)
          (j := k) (hfit k hkM))).symm.trans hc.1
    have e2 : oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width k 0
        (Fin.last χ.ω.width) = -(ε k * (positiveRawEmbedding (ordinaryBalancedRaw χ.ω.width α))⁻¹) :=
      (congrArg (fun Q : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField =>
        Q 0 (Fin.last χ.ω.width))
        (padWin_eq_band_true hH hNH hHTop (p := χ.ω.period.toNat) (w := χ.ω.width)
          (j := k) (hfit k hkM))).symm.trans hc.2
    have hεk := hε k hk hkM
    have hinv := inv_ne_zero hχ'0
    unfold readingCornerBits cornerBit
    cases σ
    · rw [e1, hεk]
      cases hb : ordinarySourceLiveBit χ.D k <;> simp [eloopBit, hinv]
    · rw [e2, hεk]
      cases hb : ordinarySourceLiveBit χ.D k <;> simp [eloopBit, hinv]
  -- the pole tensor
  obtain ⟨r, hr, hr₀, hpole⟩ := liveSiteCorrection_eq_poleTensor hc₀ hc₁ Sa Sb hSg hSg' hSca hScb
  have hpoleR : liveSiteCorrection Ra Rb = poleTensor α r := hcorr.symm.trans hpole
  refine ⟨Ra, Rb, Sa, Sb, fun j => if 0 < j ∧ j < span χ.D then
    padPath (paddedWholeCoframeCap (cellProfile H).2 hHTop).normalized
        χ.ω.period.toNat (χ.ω.width + 1) j -
      (mappedReading Ra).normalized (mappedReading Ra).zero.physicalInverse +
      ε j • liveSiteCorrection Ra Rb else 0, r, hbands, hup, hr, hr₀, ?_, hz, hbits, ?_, hRcap, hVflags, hZrflags, hZcflags, hRcap', hRZ⟩
  · rw [← hpole]
    exact hdec
  · intro σ k hk hkM
    obtain ⟨b1, b2⟩ := hbands k hk hkM
    rw [hbits σ k hk hkM, ← hpoleR]
    cases σ
    · exact b1
    · exact b2.trans (sub_eq_add_neg _ _)

end Exit

end SkewRestorationBash
