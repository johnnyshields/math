/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonLiveWindowMatchingCleared
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWindowWords
import SkewRestorationBash.Exit.RibbonOrdinaryAsymPinAssembly
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWindowExportBundle
import SkewRestorationBash.Exit.RibbonOrdinaryAsymLiveWindow
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWindowRecog

/-!
# The window export bundled, turned reading

The cleared matching export at a pin, as `WindowExportData` with the reflected series
`Ls = q * gres⁻¹`, the window words of the realized head, and the cleared residue in the
export's own factors.
-/

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction

/-- The bundled export of the turned window at a pin. -/
theorem window_export_turned {ω : MarkedInner} {D H : Diagram} {N : ℕ}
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
    ∃ (m : ℕ) (U : SkewCofactorIndependence.BetaDiagram (m + 1)) (q : PowerSeries (markedCapLowerField ω.width))
      (h : WindowExportData ω.width
        (liveCapGaugeResidue α (OneTailActualCap.ofCut (rotate H) ω.width hcap).lowerInverse
          (OneTailActualCap.ofCut (rotate H) ω.width hcap).no_zero : PowerSeries (markedCapLowerField ω.width))
        S m U),
      PowerSeries.constantCoeff q = 1 ∧
      HasClearedLiveMatrix (markedCapRawEval ω.width) α Q
        (-coframeTensor ω.width ((↑(liveCapGaugeResidue α
          (OneTailActualCap.ofCut (rotate H) ω.width hcap).lowerInverse
          (OneTailActualCap.ofCut (rotate H) ω.width hcap).no_zero)⁻¹ : PowerSeries (markedCapLowerField ω.width)) * h.Rs) q) ∧
      (∀ k : ℕ, k ≤ ω.width →
        Xw (rotate H) ((j * ω.period.toNat + k : ℕ) : ℤ) = Xw (betaRealize U h.connected) k ∧
        Yw (rotate H) ((j * ω.period.toNat + k : ℕ) : ℤ) = Yw (betaRealize U h.connected) k) := by
  obtain ⟨m, U, Rs, q, hRs, hq0, hg, hP, hL, hcl, hUc, s, r, c, V0, top, bot, σ, hcard, hAV, hVA,
    hcbot, hrtop, -, hσt, hσb, hUr, hUc', -, hflags⟩ :=
    matching_occurrence_coframes_of_window_cleared_turned hω hp hD hI hH hWhole hNH hN α hj hjM hcap hlive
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
  refine ⟨m, U, q, ⟨hspanU, hUc, Rs, q * (↑(liveCapGaugeResidue α
    (OneTailActualCap.ofCut (rotate H) ω.width hcap).lowerInverse
    (OneTailActualCap.ofCut (rotate H) ω.width hcap).no_zero)⁻¹ : PowerSeries (markedCapLowerField ω.width)),
    fun i hi => hRs ⟨i, by omega⟩, fun i hi => hL ⟨i, by omega⟩, hg, hP⟩, hq0, hcl, ?_⟩
  exact window_words_eq_realized (rotate H) (isConnectedSkew_rotate hH) hTop (t := j * ω.period.toNat) (Nat.mul_pos hj hp0)
    hjb U hUc σ r c bot hσb hcbot (hσt ▸ hrtop) hUr hUc' hrows hcols

/-- The inputs of the turned window export at one pin. -/
structure TurnedPinInputs {ω : MarkedInner} {D H : Diagram} {N : ℕ}
    (hH : IsConnectedSkew H) (hNH : span H = N + 1) (α : markedCapLowerField ω.width)
    (hcap : HasPhysicalSquareCutBefore (rotate H) (ω.width + 1))
    (S : PowerSeries (markedCapLowerField ω.width)) (j : ℕ) where
  hj : 0 < j
  hjM : j < span D
  hlive : oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j 0
    (Fin.last ω.width) ≠ 0
  Q : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField
  Z : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField
  F : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField
  hQ : Q.map positiveRawEmbedding =
    oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j
  hpair : F = Q + Z
  hZ : HasClearedLiveMatrix (markedCapRawEval ω.width) α Z 0
  hF' : HasClearedLiveMatrix (markedCapRawEval ω.width) α F (-coframeTensor ω.width 1 S)

/-- The plain-corner statement at a pin with one live head, against the live head of another
pin. -/
theorem occupiedCornerIsPlain_pin_c1_turned {ω : MarkedInner} {D H : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNH : span H = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (α : markedCapLowerField ω.width)
    (hcap : HasPhysicalSquareCutBefore (rotate H) (ω.width + 1))
    (S : PowerSeries (markedCapLowerField ω.width)) (hS : PowerSeries.constantCoeff S = 1)
    {j k : ℕ} (Ij : TurnedPinInputs (D := D) hH hNH α hcap S j)
    (Ik : TurnedPinInputs (D := D) hH hNH α hcap S k) :
    ∃ U : Diagram, IsConnectedSkew U ∧ span U = ω.width ∧
      OccupiedCornerIsPlain (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width k U := by
  obtain ⟨mj, Uj, qj, hj', -, -, -⟩ := window_export_turned hω hp hD hI hH hWhole hNH hN α Ij.hj
    Ij.hjM hcap Ij.hlive Ij.Q Ij.Z Ij.F Ij.hQ Ij.hpair Ij.hZ S hS Ij.hF'
  obtain ⟨mk, Uk, qk, hk', -, -, hwords⟩ := window_export_turned hω hp hD hI hH hWhole hNH hN α
    Ik.hj Ik.hjM hcap Ik.hlive Ik.Q Ik.Z Ik.F Ik.hQ Ik.hpair Ik.hZ S hS Ik.hF'
  have hdata := ordinaryWindowHeadData_of_exports (oneTailOriginalRead H hH hNH true)
    ω.period.toNat ω.width k _ S Uj hj' (fun _ => ⟨mk, Uk, hk', hwords⟩)
  exact ⟨betaRealize Uj hj'.connected, betaRealize_connected Uj hj'.connected,
    betaRealize_span_eq Uj hj'.connected hj'.span_eq,
    occupiedCornerIsPlain_of_windowHead _ _ _ _ (betaRealize_connected Uj hj'.connected)
      (betaRealize_span_eq Uj hj'.connected hj'.span_eq)
      (liveWindowHead_of_data _ _ _ _ (betaRealize_connected Uj hj'.connected) hdata)⟩

end SkewRestorationBash
