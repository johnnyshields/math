/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MateSinglePinBand
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSectorSp
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailLiveCornerBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpanningCalibration
import SkewRestorationBash.Exit.TwoTailSpMateSingleLiveWords
import SkewRestorationBash.Exit.MateSingleLiveIdentity

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/MateSinglePinBand.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSectorSp`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# The cleared live identity at a singly live pin of the mate, in terms of the marked bands
-/

open scoped Matrix BigOperators Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (CohField rowSet colSet)

/-- The identity at a singly live pin of the mate, for the reading that is live there. -/
theorem tts_mate_single_pin_band {χ : Chart} {N : ℕ} {s t : ℤ} {H : Diagram}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t) (hTT : TwoTailSectorSp χ.ω s t)
    (hshort : s < χ.ω.widthZ)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    {j₀ : ℕ} (hj₀ : 0 < j₀) (hjM₀ : j₀ < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j₀ ≠ ordinarySourceLiveBit (rotate χ.D) j₀)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1))
    {k : ℕ} (hk : 0 < k) (hkM : k < span χ.D) :
    let p := χ.ω.period.toNat
    let w := χ.ω.width
    ((oneTailBand (oneTailOriginalRead H hH hNH false) p w k 0 (Fin.last w) =
      -(noTailTopEval w (X - C α))⁻¹ ∧
        oneTailBand (oneTailOriginalRead H hH hNH true) p w k 0 (Fin.last w) = -(noTailPanelMonic (cellProfile (spZ χ.ω s t hTT.2.2)).2)⁻¹) →
      ∃ L : PowerSeries PhysicalCoframeField,
        (∀ i ≤ w, PowerSeries.coeff i (PowerSeries.map positiveRawEmbedding L) =
          PowerSeries.coeff i (capCenterCoh (rotate H) w α)) ∧
        positiveRawEmbedding (ordinaryBalancedRaw w α) •
            oneTailBand (oneTailOriginalRead H hH hNH false) p w k =
          positiveRawEmbedding (ordinaryBalancedRaw w α) •
            oneTailBand (oneTailOriginalRead H hH hNH false) p w 0 -
          coframeTensor w 1 (PowerSeries.map positiveRawEmbedding
            (L * (directedMarkedCap H w : PowerSeries PhysicalCoframeField)))) ∧
    ((oneTailBand (oneTailOriginalRead H hH hNH false) p w k 0 (Fin.last w) = -(noTailPanelMonic (cellProfile (spZ χ.ω s t hTT.2.2)).2)⁻¹ ∧
        oneTailBand (oneTailOriginalRead H hH hNH true) p w k 0 (Fin.last w) =
      -(noTailTopEval w (X - C α))⁻¹) →
      ∃ L : PowerSeries PhysicalCoframeField,
        (∀ i ≤ w, PowerSeries.coeff i (PowerSeries.map positiveRawEmbedding L) =
          PowerSeries.coeff i (capCenterCoh H w α)) ∧
        positiveRawEmbedding (ordinaryBalancedRaw w α) •
            oneTailBand (oneTailOriginalRead H hH hNH true) p w k =
          positiveRawEmbedding (ordinaryBalancedRaw w α) •
            oneTailBand (oneTailOriginalRead H hH hNH true) p w 0 -
          coframeTensor w 1 (PowerSeries.map positiveRawEmbedding
            (L * (directedMarkedCap (rotate H) w : PowerSeries PhysicalCoframeField)))) := by
  intro p w
  have hωL : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hωL.nonemptyMark.2.1
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hEq
  have hN : N + 1 = span χ.D * p + w := by rw [← hNF]; exact hSF
  have hfit : k * p + (w + 1) ≤ N + 1 := by
    have := Nat.mul_le_mul_right p (show k + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this; omega
  have hw0b : 0 + (w + 1) ≤ N + 1 := by omega
  have hl : HasPhysicalSquareCutBefore H (k * p) := cH.1 k hk hkM.le
  have hr : HasPhysicalSquareCutBefore H (k * p + (w + 1)) := by
    rw [← Nat.add_assoc]; exact cH.2 k hkM
  have hlr : HasPhysicalSquareCutBefore (rotate H) (k * p) := cHr.1 k hk hkM.le
  have hrr : HasPhysicalSquareCutBefore (rotate H) (k * p + (w + 1)) := by
    rw [← Nat.add_assoc]; exact cHr.2 k hkM
  have hTopH : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero hH).symm.trans (by exact_mod_cast hNH)
  have hspanr : span (rotate H) = N + 1 := by rw [span_rotate]; exact hNH
  have hTopR : (cellProfile (rotate H)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero (isConnectedSkew_rotate hH)).symm.trans
      (by exact_mod_cast hspanr)
  have wc : ∀ (D : Diagram) (hT : (cellProfile D).2.xi 0 = ((N + 1 : ℕ) : ℤ))
      {a a' : ℕ} (h : a = a') (hb : a + (w + 1) ≤ N + 1) (hb' : a' + (w + 1) ≤ N + 1),
      (emptyRibbonPhysicalQ D hT).submatrix (strideWindow hb) (strideWindow hb) =
        (emptyRibbonPhysicalQ D hT).submatrix (strideWindow hb') (strideWindow hb') := by
    intro D hT a a' h hb hb'
    subst h
    rfl
  obtain ⟨hforward, hturned⟩ := tts_mate_single_live_words hχ hW hHH hI hH hEq hph hTT hshort hNF hNH hj₀
    hjM₀ hAs α hα hd₀ hd₁ hk hkM
  refine ⟨fun ⟨hlf, hlt⟩ => ?_, fun ⟨hlf, hlt⟩ => ?_⟩
  · obtain ⟨m, U, hU, hfl, hconn, hspanU, hschur, hwords⟩ := hforward ⟨hlf, hlt⟩
    have hf := hfl false
    have ht := hfl true
    simp only [Bool.false_eq_true, ite_false, ite_true] at hf ht
    have hUs : SkewCoframeRigidity.Coframe.span U = w :=
      (betaRealize_span U hU).symm.trans hspanU
    obtain ⟨L, hL, hid⟩ := pin_identity_core (D := H) (D' := rotate H) (p := p) (k := k) U hU hH
      (isConnectedSkew_rotate hH) hNH hw0 hk hpw hfit hd₀ hd₁ hl hr hWc α hα hschur hUs hf.1 hf.2
      ht.1 ht.2 hwords
    refine ⟨L, hL, ?_⟩
    have e : ∀ jj (hb : jj * p + (w + 1) ≤ N + 1),
        oneTailBand (oneTailOriginalRead H hH hNH false) p w jj =
          (emptyRibbonPhysicalQ H hTopH).submatrix (strideWindow hb) (strideWindow hb) :=
      fun jj hb => dite_eq_left hb
    have e0 : oneTailBand (oneTailOriginalRead H hH hNH false) p w 0 =
        (emptyRibbonPhysicalQ H hTopH).submatrix (strideWindow hw0b) (strideWindow hw0b) :=
      (e 0 (by simpa using hw0b)).trans (wc H hTopH (Nat.zero_mul p) _ _)
    rw [e k hfit, e0]
    exact hid hTopH
  · obtain ⟨m, U, hU, hfl, hconn, hspanU, hschur, hwords⟩ := hturned ⟨hlf, hlt⟩
    have hf := hfl false
    have ht := hfl true
    simp only [Bool.false_eq_true, ite_false, ite_true] at hf ht
    have hUs : SkewCoframeRigidity.Coframe.span U = w :=
      (betaRealize_span U hU).symm.trans hspanU
    obtain ⟨L, hL, hid⟩ := pin_identity_core (D := rotate H) (D' := H) (p := p) (k := k) U hU
      (isConnectedSkew_rotate hH) hH hspanr hw0 hk hpw hfit hd₁ hd₀ hlr hrr hWc α hα hschur hUs
      ht.1 ht.2 hf.1 hf.2 hwords
    refine ⟨L, hL, ?_⟩
    have e : ∀ jj (hb : jj * p + (w + 1) ≤ N + 1),
        oneTailBand (oneTailOriginalRead H hH hNH true) p w jj =
          (emptyRibbonPhysicalQ (rotate H) hTopR).submatrix (strideWindow hb) (strideWindow hb) :=
      fun jj hb => dite_eq_left hb
    have e0 : oneTailBand (oneTailOriginalRead H hH hNH true) p w 0 =
        (emptyRibbonPhysicalQ (rotate H) hTopR).submatrix (strideWindow hw0b)
          (strideWindow hw0b) :=
      (e 0 (by simpa using hw0b)).trans (wc (rotate H) hTopR (Nat.zero_mul p) _ _)
    rw [e k hfit, e0]
    exact hid hTopR

end SkewRestorationBash
