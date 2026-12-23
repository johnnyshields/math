/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpanningCorner
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpanningTurn
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSingleTensorZ
import SkewRestorationBash.Exit.RibbonOrdinaryAsymLiveCorner

/-!
# The single-live corner of the two source readings when the zero board spans

Sector: the native zero board \(Z\) of the mark is connected spanning.  At an asymmetric pin the
live reading has the pole of the mark and the other reading has the pole of \(Z\), a different
pole.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)
open SkewRibbonPeriod (betaX betaY)

-- TODO-COPIED: `one_tail_turned_monic` (private).
private theorem tt_turned_monic (ω : MarkedInner) (hω : ω.IsLegalNonempty) :
    noTailPanelMonic (cellProfile ω.rotate.W).2 = noTailPanelMonic (cellProfile ω.W).2 := by
  have hW := hω.nonemptyMark.2.1
  have hWr := hω.rotate.nonemptyMark.2.1
  have hspan : (cellProfile ω.rotate.W).2.xi 0 = (cellProfile ω.W).2.xi 0 := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hWr, ← SkewRibbonPeriod.span_eq_xi_zero hW]
    exact_mod_cast MarkedInner.width_rotate ω
  have hwhole : (cellProfile ω.rotate.W).2.schur = (cellProfile ω.W).2.schur := by
    rw [← cellSchur_of_isConnectedSkew hWr, ← cellSchur_of_isConnectedSkew hW]
    change cellSchur (SkewGluing.rotate (translate ω.v ω.W)) = cellSchur ω.W
    rw [cellSchur_rotate, cellSchur_translate]
  unfold noTailPanelMonic
  rw [SkewRibbonRecognition.Comparison.cornerIdx_eq hspan, hwhole]

/-- Spanning sector: exactly one reading carries the pole of the mark, the other carries the pole of
the zero board. -/
theorem two_tail_source_single_corner_spanning {ω : MarkedInner} {A : Diagram} {N j : ℕ}
    (hω : ω.IsLegalNonempty) (hHH : ω.case = .a) (hp : 2 ≤ ω.period)
    (hA : IsConnectedSkew A) (hI : SkewRibbonPeriod.interior A = ∅)
    {s t : ℤ} (hph : ω.IsPhases s t) (hs : s < ω.widthZ) (htpos : 0 < t)
    {Z : Diagram} (hZ : IsConnectedSkew Z) (hZs : span Z = span ω.W)
    (hZr : ordinaryFullRows Z = (ordinaryFullRows ω.W).erase s)
    (hZc : ordinaryFullCols Z = (ordinaryFullCols ω.W).erase t)
    (hj : 0 < j) (hjM : j < span A) (hAs : ordinarySourceLiveBit A j ≠
      ordinarySourceLiveBit (rotate A) j)
    (hN : N + 1 = span A * ω.period.toNat + ω.width)
    (hspan : span (ω.compose A) = N + 1)
    (cF : OrdinaryRibbonGridCuts (ω.compose A) (span A) ω.period.toNat ω.width)
    (cFr : OrdinaryRibbonGridCuts (rotate (ω.compose A)) (span A) ω.period.toNat ω.width) :
    let f := oneTailOriginalRead (ω.compose A) (hω.1.isConnectedSkew_compose hA) hspan
    let Q (τ : Bool) := oneTailBand (f τ) ω.period.toNat ω.width j
    ∃ (α : markedCapLowerField ω.width) (σ : Bool),
      noTailTopEval ω.width (X - C α) = noTailPanelMonic (cellProfile ω.W).2 ∧
      TTSingleCorner α (-(noTailPanelMonic (cellProfile Z).2)⁻¹) Q σ ∧
      ordinarySourceLiveBit (if σ then rotate A else A) j = true ∧
      -(noTailPanelMonic (cellProfile Z).2)⁻¹ ≠ -(noTailTopEval ω.width (X - C α))⁻¹ := by
  intro f Q
  have hW := hω.nonemptyMark.2.1
  have hw : 0 < ω.width := by
    have h : (1 : ℤ) ≤ (ω.width : ℤ) := hω.width_pos
    omega
  have ht : (cellProfile ω.W).2.xi 0 = (ω.width : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero hW).symm
  let P := (cellProfile ω.W).2
  let α := liveSchurRoot (livePhysicalLowerLetters ω.width)
    (noTailPanelRows P ht) (noTailPanelCols P ht) (noTailProperLower P ht)⁻¹
  have hα : noTailTopEval ω.width (X - C α) = noTailPanelMonic P :=
    (ordinary_no_tail_intrinsic_anchor P ht hw).2
  have hsW : s ∈ betaX ω.W := by
    have hc := (ordinary_source_hh_live_contacts hω hA hHH hp hph).1
    rw [SkewRibbonPeriod.mem_betaX_iff_Xw hW]
    exact ⟨hph.1, by change s ≤ (ω.width : ℤ); exact hph.2.1, hc⟩
  have hne : noTailPanelMonic (cellProfile Z).2 ≠ noTailPanelMonic (cellProfile ω.W).2 :=
    spanning_zero_monic_ne hW hZ hZr hsW
  have hmZ := noTailPanelMonic_ne_zero (cellProfile Z).2
  have hmW := noTailPanelMonic_ne_zero (cellProfile ω.W).2
  have hdiff : -(noTailPanelMonic (cellProfile Z).2)⁻¹ ≠ -(noTailPanelMonic P)⁻¹ := by
    intro h
    exact hne (inv_injective (neg_injective h))
  have h0 := two_tail_source_corner_spanning hω hHH hp hA hI hph hs htpos hZ hZs hZr hZc
    (f false) rfl hj hjM hN cF
  have hpa : ω.rotate.case = .a := by simp [MarkedInner.rotate_case, hHH, AttachCase.rotate]
  have hpr : 2 ≤ ω.rotate.period := by simpa only [MarkedInner.period_rotate] using hp
  have hMr : j < span (rotate A) := by simpa only [span_rotate] using hjM
  have hNr : N + 1 = span (rotate A) * ω.rotate.period.toNat + ω.rotate.width := by
    simpa only [span_rotate, MarkedInner.width_rotate, MarkedInner.period_rotate] using hN
  have hgr : OrdinaryRibbonGridCuts (f true).diagram
      (span (rotate A)) ω.rotate.period.toNat ω.rotate.width := by
    change OrdinaryRibbonGridCuts (rotate (ω.compose A))
      (span (rotate A)) ω.rotate.period.toNat ω.rotate.width
    simpa only [span_rotate, MarkedInner.width_rotate, MarkedInner.period_rotate] using cFr
  obtain ⟨hZ'c, hZ's, hZ'r, hZ'c', hmon⟩ := spanning_turned_board hω hZ hZs hZr hZc
  have hspanW : (span ω.W : ℤ) = ω.widthZ := rfl
  have h1 := two_tail_source_corner_spanning hω.rotate hpa hpr
    (isConnectedSkew_rotate hA) (SkewRibbonPeriod.interior_rotate_eq_empty hI)
    (hω.isPhases_rotate hph) (by rw [MarkedInner.widthZ_rotate]; omega) (by omega)
    hZ'c hZ's (by rw [hZ'r, hspanW]) (by rw [hZ'c', hspanW]) (f true)
    (MarkedInner.rotate_compose hA.2.1 ω).symm hj hMr hNr hgr
  have ht1 : Q true 0 (Fin.last ω.width) =
      if ordinarySourceLiveBit (rotate A) j then -(noTailPanelMonic (cellProfile ω.W).2)⁻¹
        else -(noTailPanelMonic (cellProfile Z).2)⁻¹ := by
    have he := congrArg (fun v : ℕ =>
      oneTailBand (f true) ω.rotate.period.toNat v j 0 (Fin.last v)) (MarkedInner.width_rotate ω)
    rw [hmon, tt_turned_monic ω hω] at h1
    exact he.symm.trans h1
  change Q false 0 (Fin.last ω.width) = _ at h0
  cases e0 : ordinarySourceLiveBit A j <;> cases e1 : ordinarySourceLiveBit (rotate A) j
  · exact (hAs (e0.trans e1.symm)).elim
  · refine ⟨α, true, hα, ⟨?_, ?_⟩, e1, by rw [hα]; exact hdiff⟩
    · simpa only [e1, ite_true, hα] using ht1
    · simpa only [Bool.not_true, e0, Bool.false_eq_true, ite_false] using h0
  · refine ⟨α, false, hα, ⟨?_, ?_⟩, e0, by rw [hα]; exact hdiff⟩
    · simpa only [e0, ite_true, hα] using h0
    · simpa only [Bool.not_false, e1, Bool.false_eq_true, ite_false] using ht1
  · exact (hAs (e0.trans e1.symm)).elim

end SkewRestorationBash
