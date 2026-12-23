/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.BothLiveMate
import SkewRestorationBash.Exit.MateClearedLive
import SkewRestorationBash.Exit.MateOmitsRow
import SkewRestorationBash.Exit.MateShapeRotate
import SkewRestorationBash.Exit.MateLivePin
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWeakLiftMate
import SkewRestorationBash.Exit.RibbonOrdinaryAsymPairSumChain

/-!
# The reference sum of the zero references at a pin live in both readings

At a pin live in both readings of the source, the cleared live identities of the mate's two
readings and of the source's two readings feed `zeroBitPairSum_of_pair_sum`.  The pin's mate
words and cap flags come from `mate_both_live_flags`.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (CohField rowSet colSet)

/-- A reading's cleared live identity, stated on `oneTailBand`. -/
theorem band_cleared_of_flags {N p w j : ℕ} (D : NoTailRead N) (hDc : IsConnectedSkew D.diagram)
    {Wm : Diagram} (hWm : IsConnectedSkew Wm)
    (h1 : 1 ≤ j * p) (ht₁ : j * p + (w + 1) ≤ N + 1) (hw0 : 0 + (w + 1) ≤ N + 1)
    (hlt : w < N + 1)
    (hl : HasPhysicalSquareCutBefore D.diagram (j * p))
    (hr : HasPhysicalSquareCutBefore D.diagram (j * p + (w + 1)))
    (hcap : HasPhysicalSquareCutBefore D.diagram (w + 1))
    (hwords : ∀ k : ℕ, k ≤ w → Xw D.diagram ((j * p + k : ℕ) : ℤ) = Xw Wm (k : ℤ) ∧
      Yw D.diagram ((j * p + k : ℕ) : ℤ) = Yw Wm (k : ℤ))
    (hspan : span Wm = w) (hw : 0 < w) (α : markedCapLowerField w)
    (hα : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile Wm).2)
    (A : OneTailActualCap D.diagram w) (a' : Fin (w + 1))
    (ha : (OneTailClosedFlags.ofSpan Wm hWm hspan).OmitsRow A.physicalBoard a') :
    positiveRawEmbedding (ordinaryBalancedRaw w α) • oneTailBand D p w j =
      positiveRawEmbedding (ordinaryBalancedRaw w α) • oneTailBand D p w 0 -
        coframeTensor w 1 (PowerSeries.map positiveRawEmbedding
          ((cellPhysicalCoframe (rotate Wm) : PowerSeries PhysicalCoframeField) *
            (directedMarkedCap D.diagram w : PowerSeries PhysicalCoframeField))) := by
  have hg : wholeCreationCoefficients (cellProfile D.diagram).2 D.top 0 = 1 :=
    embedded_creation_coefficient_zero (wholeProperRows (cellProfile D.diagram).2 D.top)
      (wholeProperCols (cellProfile D.diagram).2 D.top) (wholeProperInverse (cellProfile D.diagram).2)
      (whole_proper_cols_ne_zero (cellProfile D.diagram).2 D.top)
  have h := mate_cleared_live_window (a := 0) hDc hWm D.top h1 ht₁ hw0 hlt hl hr hcap hwords hspan hw α hα
    A a' ha hg
  have e : ∀ jj (hb : jj * p + (w + 1) ≤ N + 1), oneTailBand D p w jj =
      (emptyRibbonPhysicalQ D.diagram D.top).submatrix (strideWindow hb) (strideWindow hb) :=
    fun jj hb => dite_eq_left hb
  have e0 : oneTailBand D p w 0 = (emptyRibbonPhysicalQ D.diagram D.top).submatrix
      (strideWindow hw0) (strideWindow hw0) := by
    rw [e 0 (by simpa using hw0)]
    have : ∀ (a a' : ℕ) (h : a = a') (hb : a + (w + 1) ≤ N + 1) (hb' : a' + (w + 1) ≤ N + 1),
        (emptyRibbonPhysicalQ D.diagram D.top).submatrix (strideWindow hb) (strideWindow hb) =
          (emptyRibbonPhysicalQ D.diagram D.top).submatrix (strideWindow hb') (strideWindow hb') := by
      intro a a' h hb hb'; subst h; rfl
    exact this _ _ (Nat.zero_mul p) _ _
  rw [e j ht₁, e0]
  exact h

/-- **`ZeroBitPairSum` at a pin that is live in both readings of the source.**  The bands of the
two readings of the mate and of the source at the pin are their references minus the pole. -/
theorem zeroBitPairSum_both_live {H : Diagram} {χ : Chart} {N : ℕ} {s₀ : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s₀ 0)
    (hshort : s₀ < χ.ω.widthZ)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (r : Fin (χ.ω.width + 1) → Polynomial (markedCapLowerField χ.ω.width))
    (ZF Zm : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hlf : ordinarySourceLiveBit χ.D j = true)
    (hlt : ordinarySourceLiveBit (rotate χ.D) j = true)
    (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1))
    (hZFf : oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D)
      (isConnectedSkew_of_isSourceMinimal hχ) hNF false) χ.ω.period.toNat χ.ω.width j =
        ZF false - poleTensor α r)
    (hZFt : oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D)
      (isConnectedSkew_of_isSourceMinimal hχ) hNF true) χ.ω.period.toNat χ.ω.width j =
        ZF true - poleTensor α r)
    (hZmf : oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j =
        Zm false - poleTensor α r)
    (hZmt : oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width j =
        Zm true - poleTensor α r) :
    ZeroBitPairSum ZF Zm := by
  classical
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  obtain ⟨hM, hw, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ := ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by rw [← hNF]; exact hSF
  have hMpos : 0 < span χ.D := by omega
  have hp0 : 0 < χ.ω.period.toNat := by omega
  have h1 : 1 ≤ j * χ.ω.period.toNat := Nat.mul_pos hj hp0
  have ht₁ : j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    have hMul := Nat.mul_le_mul_right χ.ω.period.toNat (show j + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at hMul
    omega
  have hw0 : 0 + (χ.ω.width + 1) ≤ N + 1 := by omega
  have hlt' : χ.ω.width < N + 1 := by omega
  have hl : HasPhysicalSquareCutBefore H (j * χ.ω.period.toNat) := cH.1 j hj hjM.le
  have hr : HasPhysicalSquareCutBefore H (j * χ.ω.period.toNat + (χ.ω.width + 1)) := by
    rw [← Nat.add_assoc]; exact cH.2 j hjM
  have hlr : HasPhysicalSquareCutBefore (rotate H) (j * χ.ω.period.toNat) := cHr.1 j hj hjM.le
  have hrr : HasPhysicalSquareCutBefore (rotate H) (j * χ.ω.period.toNat + (χ.ω.width + 1)) := by
    rw [← Nat.add_assoc]; exact cHr.2 j hjM
  obtain ⟨m₀, m₁, U₀, U₁, hm, ⟨⟨hcols0, s0, hs0mem, -, hrows0⟩, ⟨hcols1, s1, hs1mem, -, hrows1⟩⟩,
      ⟨hU₀, hU₁, hcW₀, hcW₁, hsp₀, hsp₁, hsch₀, hsch₁, hwords₀, hwords₁⟩, hU₀', hU₁', hprof⟩ :=
    mate_both_live_flags hχ hW hHH hI hH hs hph hshort hNF hNH α hα hj hjM hlf hlt hd₀ hd₁
  have hUs₀ : SkewCoframeRigidity.Coframe.span U₀ = χ.ω.width :=
    (betaRealize_span U₀ hU₀).symm.trans hsp₀
  have hUs₁ : SkewCoframeRigidity.Coframe.span U₁ = χ.ω.width :=
    (betaRealize_span U₁ hU₁).symm.trans hsp₁
  have hs0' : s0 ∈ insert (SkewCoframeRigidity.Coframe.span U₀) (rowSet U₀) := by
    rw [hUs₀]; exact hs0mem
  have hs1' : s1 ∈ insert (SkewCoframeRigidity.Coframe.span U₁) (rowSet U₁) := by
    rw [hUs₁]; exact hs1mem
  obtain ⟨-, hs0w⟩ := bounds_of_mem_insert_rowSet U₀ hs0'
  obtain ⟨-, hs1w⟩ := bounds_of_mem_insert_rowSet U₁ hs1'
  rw [hUs₀] at hs0w
  rw [hUs₁] at hs1w
  have ha₀ := omitsRow_of_cap_flags U₀ hU₀ hUs₀ (OneTailActualCap.ofCut H χ.ω.width hd₀)
    hrows0 hcols0 hs0mem hs0w hsp₀
  have ha₁ := omitsRow_of_cap_flags U₁ hU₁ hUs₁ (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁)
    hrows1 hcols1 hs1mem hs1w hsp₁
  have hα₀ : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile (betaRealize U₀ hU₀)).2 :=
    hα.trans (ordinary_one_tail_monic_of_whole hWc hcW₀ hsch₀.symm)
  have hα₁ : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile (betaRealize U₁ hU₁)).2 :=
    hα.trans (ordinary_one_tail_monic_of_whole hWc hcW₁ hsch₁.symm)
  have hbandF := band_cleared_of_flags (oneTailOriginalRead H hH hNH false) hH hcW₀ h1 ht₁ hw0 hlt'
    hl hr hd₀ hwords₀ hsp₀ hw α hα₀ (OneTailActualCap.ofCut H χ.ω.width hd₀) ⟨s0, by omega⟩ ha₀
  have hbandT := band_cleared_of_flags (oneTailOriginalRead H hH hNH true) (isConnectedSkew_rotate hH)
    hcW₁ h1 ht₁ hw0 hlt' hlr hrr hd₁ hwords₁ hsp₁ hw α hα₁
    (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁) ⟨s1, by omega⟩ ha₁
  -- the centers of the mate's caps
  have hLf : ∀ i ≤ χ.ω.width, PowerSeries.coeff i (PowerSeries.map positiveRawEmbedding
      (cellPhysicalCoframe (rotate (betaRealize U₀ hU₀)) : PowerSeries PhysicalCoframeField)) =
      PowerSeries.coeff i (capCenterCoh (rotate H) χ.ω.width α) := by
    rw [cellPhysicalCoframe_rotate_eq U₀ U₁ hU₀ hU₁ hprof]
    exact capCenterCoh_coeff (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁) hcW₁ hsp₁ α hα₁
      (OneTailClosedFlags.ofSpan (betaRealize U₁ hU₁) hcW₁ hsp₁) ⟨s1, by omega⟩ ha₁
  have hLt : ∀ i ≤ χ.ω.width, PowerSeries.coeff i (PowerSeries.map positiveRawEmbedding
      (cellPhysicalCoframe (rotate (betaRealize U₁ hU₁)) : PowerSeries PhysicalCoframeField)) =
      PowerSeries.coeff i (capCenterCoh H χ.ω.width α) := by
    have hrot : cellPhysicalCoframe (rotate (betaRealize U₁ hU₁)) =
        cellPhysicalCoframe (betaRealize U₀ hU₀) := by
      have e : cellPhysicalCoframe (rotate (betaRealize U₁ hU₁)) =
          cellPhysicalCoframe (rotate (betaRealize U₀.rotation hU₀.rotation)) := by
        unfold cellPhysicalCoframe
        rw [cellProfile_rotate (betaRealize_connected U₁ hU₁),
          cellProfile_rotate (betaRealize_connected U₀.rotation hU₀.rotation), hprof]
      rw [e, betaRealize_rotate_coframe U₀.rotation hU₀.rotation,
        SkewCofactorIndependence.BetaDiagram.rotation_rotation, betaRealize_coframe]
    rw [hrot]
    exact capCenterCoh_coeff (OneTailActualCap.ofCut H χ.ω.width hd₀) hcW₀ hsp₀ α hα₀
      (OneTailClosedFlags.ofSpan (betaRealize U₀ hU₀) hcW₀ hsp₀) ⟨s0, by omega⟩ ha₀
  -- the source
  obtain ⟨hcf, hct⟩ := source_center_rel hχ hW hHH hI hph hNF α hα
  have hsrcf := source_cleared_live_forward hχ hW hHH hI hph hNF α hα hj hjM hlf
  have hsrct := source_cleared_live_turned hχ hW hHH hI hph hNF α hα hj hjM hlt
  -- the words of the four caps
  have z : ∀ (D : Diagram) (hD : IsConnectedSkew D) (hh : χ.ω.width < span D)
      (cut : OrdinaryRibbonGridCuts D (span χ.D) χ.ω.period.toNat χ.ω.width),
      hwd D χ.ω.width = 1 := by
    intro D hD hh cut
    apply (physical_square_cut_after_iff_word_height hD hh).mp
    simpa only [Nat.zero_mul, Nat.zero_add] using cut.2 0 (show 0 < span χ.D by omega)
  have hwF : χ.ω.width < span (χ.ω.compose χ.D) := by
    have := Nat.mul_pos hMpos hp0
    omega
  have hwH : χ.ω.width < span H := by rw [hSH]; omega
  have hwFr : χ.ω.width < span (rotate (χ.ω.compose χ.D)) := by rwa [span_rotate]
  have hwHr : χ.ω.width < span (rotate H) := by rwa [span_rotate]
  have hbandpair := ordinary_one_tail_original_band_pair hF hH hs hNF hNH hN hpw hMpos
  refine zeroBitPairSum_of_pair_sum hF hH hs hw hwF (z _ hF hwF cF)
    (z _ (isConnectedSkew_rotate hF) hwFr cFr) (z _ hH hwH cH)
    (z _ (isConnectedSkew_rotate hH) hwHr cHr) α (balancedRaw_embed_ne_zero hw α)
    (Lf := cellPhysicalCoframe (rotate (betaRealize U₀ hU₀)))
    (Lt := cellPhysicalCoframe (rotate (betaRealize U₁ hU₁)))
    (Lf' := cellPhysicalCoframe (rotate χ.ω.W))
    (Lt' := cellPhysicalCoframe (rotate (rotate χ.ω.W))) hLf hLt hcf hct
    (I := oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0)
    (J := oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 0)
    (I' := oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
      χ.ω.width 0)
    (J' := oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
      χ.ω.width 0)
    hbandpair ZF Zm (fun σ => if σ then Zm true - poleTensor α r else Zm false - poleTensor α r)
    (poleTensor α r) ?_ ?_ ?_ ?_ ?_
  · intro σ; cases σ <;> simp
  · simp only [Bool.false_eq_true, ite_false]
    rw [← hZmf]; exact hbandF
  · simp only [ite_true]
    rw [← hZmt]; exact hbandT
  · rw [← hZFf]; exact hsrcf
  · rw [← hZFt]; exact hsrct


/-- **`ZeroBitPairSum` of the live-site branch from the band decompositions.**  At a pin live in
both readings of the source, the source decomposition and the live-bit band equation of the mate
supply the four pointwise band equations of `zeroBitPairSum_both_live`. -/
theorem zeroBitPairSum_live_site {H : Diagram} {χ : Chart} {N : ℕ} {s₀ : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s₀ 0)
    (hshort : s₀ < χ.ω.widthZ)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (r : Fin (χ.ω.width + 1) → Polynomial (markedCapLowerField χ.ω.width))
    (ZF Zm : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
    (hdec : OrdinarySourceBandDecomposition (isConnectedSkew_of_isSourceMinimal hχ) hNF
      (span χ.D) χ.ω.period.toNat χ.ω.width (poleTensor α r) ZF (sourceBits χ.D))
    (hKB : ∀ σ k, 0 < k → k < span χ.D →
      readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width σ k = true →
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k =
        Zm σ - poleTensor α r)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hlf : ordinarySourceLiveBit χ.D j = true)
    (hlt : ordinarySourceLiveBit (rotate χ.D) j = true)
    (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1)) :
    ZeroBitPairSum ZF Zm := by
  classical
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  obtain ⟨hM, hw, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ := ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by rw [← hNF]; exact hSF
  obtain ⟨S₀, F₀, F₁, -, -, -, -, -, -, hcorF, hcorT⟩ :=
    source_both_live_data hχ hW hHH hI hph hNF α hα hj hjM hlf hlt
  have hi := ordinary_one_tail_original_top_inventory hF hH hs hNF hNH hN hw hpw cF cFr cH cHr hj hjM
  have hcorH : ∀ τ, oneTailBand (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat χ.ω.width j 0
      (Fin.last χ.ω.width) = -(noTailTopEval χ.ω.width (X - C α))⁻¹ := by
    intro τ
    change (_ = _ ∧ _ = _) ∨ (_ = _ ∧ _ = _) at hi
    rcases hi with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · cases τ
      · exact h0.trans hcorF
      · exact h1.trans hcorT
    · cases τ
      · exact h0.trans hcorT
      · exact h1.trans hcorF
  have hbit : ∀ σ, readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width σ
      j = true := by
    intro σ
    unfold readingCornerBits cornerBit
    simp only [decide_eq_true_eq]
    rw [hcorH σ]
    exact bl_live_corner_ne_zero hw α
  refine zeroBitPairSum_both_live hχ hW hHH hI hH hs hph hshort hNF hNH α hα r ZF Zm hj hjM hlf hlt
    hd₀ hd₁ ?_ ?_ (hKB false j hj hjM (hbit false)) (hKB true j hj hjM (hbit true))
  · exact (hdec false j hj hjM).1 (by simpa [sourceBits] using hlf)
  · exact (hdec true j hj hjM).1 (by simpa [sourceBits] using hlt)

end SkewRestorationBash
