/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonLiveWindowMatchingFlags
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWindowWords
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWindowRecog
import SkewRestorationBash.Exit.RibbonOrdinaryAsymLiveWindow

/-!
# The realized window head of the matching export

At the pin of an occupied corner, the matching export gives a connected beta board `U` with the
flags of the window head.  Its realization `V` is a connected diagram of span `w` whose closed
words are the window's, whose coframe is `Rs`, and whose cap multiplier agrees with `Rs`.
-/

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction

/-- The realized head of the forward window: words, span, coframe. -/
theorem window_head_realized {ω : MarkedInner} {D H : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNH : span H = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (α : markedCapLowerField ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    (hcap : HasPhysicalSquareCutBefore H (ω.width + 1))
    (hlive : oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0)
    (Q Z F : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
    (hQ : Q.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j)
    (hpair : F = Q + Z) (hZ : HasClearedLiveMatrix (markedCapRawEval ω.width) α Z 0)
    (S : PowerSeries (markedCapLowerField ω.width)) (hS : PowerSeries.constantCoeff S = 1)
    (hF' : HasClearedLiveMatrix (markedCapRawEval ω.width) α F (-coframeTensor ω.width 1 S)) :
    ∃ (V : Diagram) (Rs q : PowerSeries (markedCapLowerField ω.width)),
      IsConnectedSkew V ∧ span V = ω.width ∧
      (∀ i : Fin (ω.width + 1), algebraMap (markedCapLowerField ω.width) PhysicalCoframeField
        (PowerSeries.coeff i.val Rs) = (cellPhysicalCoframe V).coeff i.val) ∧
      PowerSeries.constantCoeff q = 1 ∧
      PowerSeries.trunc (ω.width + 1)
        (liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
          (OneTailActualCap.ofCut H ω.width hcap).no_zero :
            PowerSeries (markedCapLowerField ω.width)) =
        PowerSeries.trunc (ω.width + 1) Rs ∧
      (∀ k : ℕ, k ≤ ω.width →
        Xw H ((j * ω.period.toNat + k : ℕ) : ℤ) = Xw V k ∧
        Yw H ((j * ω.period.toNat + k : ℕ) : ℤ) = Yw V k) := by
  obtain ⟨m, U, Rs, q, hRs, hq0, hg, -, hUc, s, r, c, V0, top, bot, σ, hcard, hAV, hVA,
    hcbot, hrtop, -, hσt, hσb, hUr, hUc', -, hflags⟩ :=
    matching_occurrence_coframes_of_window' hω hp hD hI hH hWhole hNH hN α hj hjM hcap hlive
      Q Z F hQ hpair hZ S hS hF'
  have hspanH : ((span H : ℕ) : ℤ) = ((N + 1 : ℕ) : ℤ) := by rw [hNH]
  have hTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero hH).symm.trans hspanH
  have hw : 0 < ω.width := by
    have := hω.width_pos
    have h : (0 : ℤ) < (ω.width : ℤ) := by change 0 < ω.widthZ; omega
    exact_mod_cast h
  have hp0 : 0 < ω.period.toNat := by
    have h2 : 2 ≤ ω.period.toNat := by
      have := hω.1.period_toNat_cast
      omega
    omega
  have hjb : j * ω.period.toNat + (ω.width + 1) ≤ N + 1 := by
    have := Nat.mul_le_mul_right ω.period.toNat (show j + 1 ≤ span D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  obtain ⟨hrows, hcols, -, -⟩ := hflags hTop hjb
  have hspanU : SkewCoframeRigidity.Coframe.span U = ω.width := by
    unfold SkewCoframeRigidity.Coframe.span SkewCofactorIndependence.BetaDiagram.largestLabel
    have hlast : U.col (Fin.last m) = 0 := by
      rw [hUc']
      have : (Fin.rev (Fin.last m) : Fin (m + 1)) = 0 := by simp
      rw [this, hσb, hcbot]; rfl
    rw [hUr, hlast]
    have : (Fin.rev (0 : Fin (m + 1)) : Fin (m + 1)) = Fin.last m := by simp
    rw [this, hσt, hrtop]
    simp
  refine ⟨betaRealize U hUc, Rs, q, betaRealize_connected U hUc,
    betaRealize_span_eq U hUc hspanU, ?_, hq0, hg, ?_⟩
  · intro i
    rw [betaRealize_coframe]
    exact hRs i
  · exact window_words_eq_realized H hH hTop (t := j * ω.period.toNat) (Nat.mul_pos hj hp0)
      hjb U hUc σ r c bot hσb hcbot (hσt ▸ hrtop) hUr hUc' hrows hcols

/-- The realized head of the turned window: words, span, coframe. -/
theorem window_head_realized_turned {ω : MarkedInner} {D H : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNH : span H = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (α : markedCapLowerField ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    (hcap : HasPhysicalSquareCutBefore (rotate H) (ω.width + 1))
    (hlive : oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0)
    (Q Z F : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
    (hQ : Q.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j)
    (hpair : F = Q + Z) (hZ : HasClearedLiveMatrix (markedCapRawEval ω.width) α Z 0)
    (S : PowerSeries (markedCapLowerField ω.width)) (hS : PowerSeries.constantCoeff S = 1)
    (hF' : HasClearedLiveMatrix (markedCapRawEval ω.width) α F (-coframeTensor ω.width 1 S)) :
    ∃ (V : Diagram) (Rs q : PowerSeries (markedCapLowerField ω.width)),
      IsConnectedSkew V ∧ span V = ω.width ∧
      (∀ i : Fin (ω.width + 1), algebraMap (markedCapLowerField ω.width) PhysicalCoframeField
        (PowerSeries.coeff i.val Rs) = (cellPhysicalCoframe V).coeff i.val) ∧
      PowerSeries.constantCoeff q = 1 ∧
      PowerSeries.trunc (ω.width + 1)
        (liveCapGaugeResidue α (OneTailActualCap.ofCut (rotate H) ω.width hcap).lowerInverse
          (OneTailActualCap.ofCut (rotate H) ω.width hcap).no_zero :
            PowerSeries (markedCapLowerField ω.width)) =
        PowerSeries.trunc (ω.width + 1) Rs ∧
      (∀ k : ℕ, k ≤ ω.width →
        Xw (rotate H) ((j * ω.period.toNat + k : ℕ) : ℤ) = Xw V k ∧
        Yw (rotate H) ((j * ω.period.toNat + k : ℕ) : ℤ) = Yw V k) := by
  obtain ⟨m, U, Rs, q, hRs, hq0, hg, -, hUc, s, r, c, V0, top, bot, σ, hcard, hAV, hVA,
    hcbot, hrtop, -, hσt, hσb, hUr, hUc', -, hflags⟩ :=
    matching_occurrence_coframes_of_window_turned hω hp hD hI hH hWhole hNH hN α hj hjM hcap hlive
      Q Z F hQ hpair hZ S hS hF'
  have hspanH : ((span (rotate H) : ℕ) : ℤ) = ((N + 1 : ℕ) : ℤ) := by
    rw [span_rotate, hNH]
  have hTop : (cellProfile (rotate H)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero (isConnectedSkew_rotate hH)).symm.trans hspanH
  have hw : 0 < ω.width := by
    have := hω.width_pos
    have h : (0 : ℤ) < (ω.width : ℤ) := by change 0 < ω.widthZ; omega
    exact_mod_cast h
  have hp0 : 0 < ω.period.toNat := by
    have h2 : 2 ≤ ω.period.toNat := by
      have := hω.1.period_toNat_cast
      omega
    omega
  have hjb : j * ω.period.toNat + (ω.width + 1) ≤ N + 1 := by
    have := Nat.mul_le_mul_right ω.period.toNat (show j + 1 ≤ span D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  obtain ⟨hrows, hcols, -, -⟩ := hflags hTop hjb
  have hspanU : SkewCoframeRigidity.Coframe.span U = ω.width := by
    unfold SkewCoframeRigidity.Coframe.span SkewCofactorIndependence.BetaDiagram.largestLabel
    have hlast : U.col (Fin.last m) = 0 := by
      rw [hUc']
      have : (Fin.rev (Fin.last m) : Fin (m + 1)) = 0 := by simp
      rw [this, hσb, hcbot]; rfl
    rw [hUr, hlast]
    have : (Fin.rev (0 : Fin (m + 1)) : Fin (m + 1)) = Fin.last m := by simp
    rw [this, hσt, hrtop]
    simp
  refine ⟨betaRealize U hUc, Rs, q, betaRealize_connected U hUc,
    betaRealize_span_eq U hUc hspanU, ?_, hq0, hg, ?_⟩
  · intro i
    rw [betaRealize_coframe]
    exact hRs i
  · exact window_words_eq_realized (rotate H) (isConnectedSkew_rotate hH) hTop (t := j * ω.period.toNat) (Nat.mul_pos hj hp0)
      hjb U hUc σ r c bot hσb hcbot (hσt ▸ hrtop) hUr hUc' hrows hcols

open SkewAreaInduction in
/-- At the pin of the live head, the realized head `V_j` itself is a valid reference shape:
`OrdinaryWindowHeadData` holds with `U := V_j`. -/
theorem window_head_data_self {ω : MarkedInner} {D H : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNH : span H = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (α : markedCapLowerField ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    (hcap : HasPhysicalSquareCutBefore H (ω.width + 1))
    (hlive : oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0)
    (Q Z F : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
    (hQ : Q.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j)
    (hpair : F = Q + Z) (hZ : HasClearedLiveMatrix (markedCapRawEval ω.width) α Z 0)
    (S : PowerSeries (markedCapLowerField ω.width)) (hS : PowerSeries.constantCoeff S = 1)
    (hF' : HasClearedLiveMatrix (markedCapRawEval ω.width) α F (-coframeTensor ω.width 1 S)) :
    ∃ Vj : Diagram, IsConnectedSkew Vj ∧ span Vj = ω.width ∧
      OrdinaryWindowHeadData (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j Vj := by
  obtain ⟨V, Rs, q, hV, hspan, -, -, -, hwords⟩ :=
    window_head_realized hω hp hD hI hH hWhole hNH hN α hj hjM hcap hlive Q Z F hQ hpair hZ S hS hF'
  exact ⟨V, hV, hspan, fun _ => ⟨V, hV, hspan, rfl, fun t _ => rfl, hwords⟩⟩

/-- At the pin of the live head, the corner is plain with `U := V_j`. -/
theorem occupiedCornerIsPlain_at_live_pin {ω : MarkedInner} {D H : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNH : span H = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (α : markedCapLowerField ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    (hcap : HasPhysicalSquareCutBefore H (ω.width + 1))
    (hlive : oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0)
    (Q Z F : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
    (hQ : Q.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j)
    (hpair : F = Q + Z) (hZ : HasClearedLiveMatrix (markedCapRawEval ω.width) α Z 0)
    (S : PowerSeries (markedCapLowerField ω.width)) (hS : PowerSeries.constantCoeff S = 1)
    (hF' : HasClearedLiveMatrix (markedCapRawEval ω.width) α F (-coframeTensor ω.width 1 S)) :
    ∃ U : Diagram, IsConnectedSkew U ∧ span U = ω.width ∧
      OccupiedCornerIsPlain (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j U := by
  obtain ⟨Vj, hV, hspan, hdata⟩ :=
    window_head_data_self hω hp hD hI hH hWhole hNH hN α hj hjM hcap hlive Q Z F hQ hpair hZ S hS hF'
  exact ⟨Vj, hV, hspan, occupiedCornerIsPlain_of_windowHead _ _ _ _ hV hspan
    (liveWindowHead_of_data _ _ _ _ hV hdata)⟩

end SkewRestorationBash
