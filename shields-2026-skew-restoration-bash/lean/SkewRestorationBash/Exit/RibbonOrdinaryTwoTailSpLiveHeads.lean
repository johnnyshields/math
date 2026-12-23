/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpMixedPins
import SkewRestorationBash.Exit.TwoTailSpMateSingleLiveWords
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymAllPinsExports
import SkewRestorationBash.Exit.RibbonOrdinaryAsymPinAssembly
import SkewRestorationBash.Exit.RibbonOrdinaryAsymLiveCorner
import SkewRestorationBash.Exit.RibbonOrdinaryAsymLiveWindow
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWindowRecog
import SkewRestorationBash.Exit.RibbonOrdinaryAsymLiveCalib
import SkewRestorationBash.Exit.MateOmitsRow
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpWindow
import SkewRestorationBash.Exit.RibbonOrdinaryAsymLiveCalib
import SkewRestorationBash.Exit.MateLivePin

/-!
# Every live head of the mate has the words of the calibrated overlap

At the single-live pins the live window has the words of the calibrated overlap \(U\) (forward) and
of its half-turn (turned).  At any other pin the occupied corner carries a window export with the
same cap gauge residue and series as the single-live pin, so the head is a translate of the same
diagram and has the same closed words.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (CohField rowSet colSet)

/-- **The words of every live head.** -/
theorem tts_live_words {χ : Chart} {s t : ℤ} {N : ℕ} {H : Diagram}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D))
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    {Us : Diagram} (hUsc : IsConnectedSkew Us) (hUsw : span Us = χ.ω.width)
    (A : OneTailActualCap H χ.ω.width) (B : OneTailActualCap (rotate H) χ.ω.width)
    (a b : Fin (χ.ω.width + 1))
    (hOmA : (OneTailClosedFlags.ofSpan Us hUsc hUsw).OmitsRow A.physicalBoard a)
    (hOmB : (OneTailClosedFlags.ofSpan (rotate Us) (isConnectedSkew_rotate hUsc)
      (span_rotate.trans hUsw)).OmitsRow B.physicalBoard b)
    (hsch : cellSchur χ.ω.W = cellSchur Us) :
    (∀ k, 0 < k → k < span χ.D →
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k 0
        (Fin.last χ.ω.width) = -(noTailTopEval χ.ω.width (X - C α))⁻¹ →
      ∀ c : ℕ, c ≤ χ.ω.width →
        Xw H ((k * χ.ω.period.toNat + c : ℕ) : ℤ) = Xw Us c ∧
        Yw H ((k * χ.ω.period.toNat + c : ℕ) : ℤ) = Yw Us c) ∧
    (∀ k, 0 < k → k < span χ.D →
      oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width k 0
        (Fin.last χ.ω.width) = -(noTailTopEval χ.ω.width (X - C α))⁻¹ →
      ∀ c : ℕ, c ≤ χ.ω.width →
        Xw (rotate H) ((k * χ.ω.period.toNat + c : ℕ) : ℤ) = Xw (rotate Us) c ∧
        Yw (rotate H) ((k * χ.ω.period.toNat + c : ℕ) : ℤ) = Yw (rotate Us) c) := by
  obtain ⟨kf, kt, ⟨hkf, hkfM, hf1, hf2⟩, ⟨hkt, hktM, ht1, ht2⟩⟩ :=
    tts_mixed_pins hχ hW hHH hI hH hEq hph hTT hF hNF hNH hj hjM hAs α hα
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hEq
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by rw [← hNF]; exact hSF
  have hcapH : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa using cH.2 0 (by omega)
  have hcapHr : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa using cHr.2 0 (by omega)
  have hSrc : ∀ (hF : IsConnectedSkew (χ.ω.compose χ.D)),
      TTSourceCornerBitsAreLive χ.ω.W (χ.ω.compose χ.D) χ.D hF hNF χ.ω.period.toNat
        χ.ω.width (span χ.D) := fun hF' =>
    tts_sourceCornerBitsAreLive_of_lower hχ hW hHH hI hph hTT hF' hNF hN cF cFr
  obtain ⟨S₀, hS₀, hex⟩ := tts_pin_exports_all_pins hχ hW hHH hI hH hEq hph hTT hNF hNH hSrc hj hjM
    hAs α hα hcapH hcapHr
  obtain ⟨hforwardf, -⟩ := tts_mate_single_live_words hχ hW hHH hI hH hEq hph hTT hTT.1 hNF
    hNH hj hjM hAs α hα hcapH hcapHr hkf hkfM
  obtain ⟨-, hturnedt⟩ := tts_mate_single_live_words hχ hW hHH hI hH hEq hph hTT hTT.1 hNF
    hNH hj hjM hAs α hα hcapH hcapHr hkt hktM
  have hlin : ∀ x : markedCapLowerField χ.ω.width,
      -(noTailTopEval χ.ω.width (X - C x))⁻¹ ≠ 0 := fun x => tts_live_corner_ne_zero hw0 x
  constructor
  · -- forward live heads
    obtain ⟨m, Uf, hUf, hfl, hconn, hspanU, hschur, hwordsf⟩ := hforwardf ⟨hf1, hf2⟩
    have hf := hfl false
    simp only [Bool.false_eq_true, ite_false] at hf
    have hUfs : SkewCoframeRigidity.Coframe.span Uf = χ.ω.width :=
      (betaRealize_span Uf hUf).symm.trans hspanU
    obtain ⟨sf, hsf, -, hrowsE⟩ := hf.2
    obtain ⟨-, hsfw⟩ := bounds_of_mem_insert_rowSet Uf (by rw [hUfs]; exact hsf)
    rw [hUfs] at hsfw
    have hWm := betaRealize_connected Uf hUf
    have hOmf := omitsRow_of_cap_flags Uf hUf hUfs (OneTailActualCap.ofCut H χ.ω.width hcapH)
      hrowsE hf.1 hsf hsfw hspanU
    obtain ⟨hbx, hby, -⟩ := beta_eq_of_omits hUsc hWm hUsw hspanU (hsch.symm.trans hschur.symm) A
      (OneTailActualCap.ofCut H χ.ω.width hcapH) a ⟨sf, by omega⟩ hOmA hOmf
    have hwUf := words_eq_of_beta_eq hUsc hWm hUsw hspanU hbx hby
    obtain ⟨mj, Uj, hjexp, hjwords⟩ := (hex kf hkf hkfM).1 hf1
    have hUjc := betaRealize_connected Uj hjexp.connected
    have key : ∀ c : ℕ, c ≤ χ.ω.width → Xw (betaRealize Uj hjexp.connected) c = Xw Us c ∧
        Yw (betaRealize Uj hjexp.connected) c = Yw Us c := by
      intro c hc
      have e1 := hjwords c hc
      have e2 := hwordsf c hc
      have e3 := hwUf c (by positivity) (by exact_mod_cast hc)
      exact ⟨e1.1.symm.trans (e2.1.trans e3.1.symm), e1.2.symm.trans (e2.2.trans e3.2.symm)⟩
    intro k hk hkM hlive c hc
    have hexk := (hex k hk hkM).1 hlive
    have hhd := ordinaryWindowHeadData_of_exports (oneTailOriginalRead H hH hNH false)
      χ.ω.period.toNat χ.ω.width k _ _ Uj hjexp (fun _ => hexk)
    have hlw := liveWindowHead_of_data (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat
      χ.ω.width k hUjc hhd
    have hpl := occupiedCornerIsPlain_of_windowHead (oneTailOriginalRead H hH hNH false)
      χ.ω.period.toNat χ.ω.width k hUjc (betaRealize_span_eq Uj hjexp.connected hjexp.span_eq) hlw
    obtain ⟨p1, p2⟩ := hpl (by rw [hlive]; exact hlin α) c hc
    exact ⟨p1.trans (key c hc).1, p2.trans (key c hc).2⟩
  · -- turned live heads
    obtain ⟨m, Ut, hUt, hfl, hconn, hspant, hschurt, hwordsT⟩ := hturnedt ⟨ht1, ht2⟩
    have hf := hfl true
    simp only [ite_true] at hf
    have hUts : SkewCoframeRigidity.Coframe.span Ut = χ.ω.width :=
      (betaRealize_span Ut hUt).symm.trans hspant
    obtain ⟨st, hst, -, hrowsT⟩ := hf.2
    obtain ⟨-, hstw⟩ := bounds_of_mem_insert_rowSet Ut (by rw [hUts]; exact hst)
    rw [hUts] at hstw
    have hWm := betaRealize_connected Ut hUt
    have hOmT := omitsRow_of_cap_flags Ut hUt hUts (OneTailActualCap.ofCut (rotate H) χ.ω.width hcapHr)
      hrowsT hf.1 hst hstw hspant
    obtain ⟨hbx, hby, -⟩ := beta_eq_of_omits (isConnectedSkew_rotate hUsc) hWm
      (span_rotate.trans hUsw) hspant
      ((cellSchur_rotate Us).trans (hsch.symm.trans hschurt.symm)) B
      (OneTailActualCap.ofCut (rotate H) χ.ω.width hcapHr) b ⟨st, by omega⟩ hOmB hOmT
    have hwUt := words_eq_of_beta_eq (isConnectedSkew_rotate hUsc) hWm (span_rotate.trans hUsw)
      hspant hbx hby
    obtain ⟨mj, Uj, hjexp, hjwords⟩ := (hex kt hkt hktM).2 ht2
    have hUjc := betaRealize_connected Uj hjexp.connected
    have key : ∀ c : ℕ, c ≤ χ.ω.width → Xw (betaRealize Uj hjexp.connected) c = Xw (rotate Us) c ∧
        Yw (betaRealize Uj hjexp.connected) c = Yw (rotate Us) c := by
      intro c hc
      have e1 := hjwords c hc
      have e2 := hwordsT c hc
      have e3 := hwUt c (by positivity) (by exact_mod_cast hc)
      exact ⟨e1.1.symm.trans (e2.1.trans e3.1.symm), e1.2.symm.trans (e2.2.trans e3.2.symm)⟩
    intro k hk hkM hlive c hc
    have hexk := (hex k hk hkM).2 hlive
    have hhd := ordinaryWindowHeadData_of_exports (oneTailOriginalRead H hH hNH true)
      χ.ω.period.toNat χ.ω.width k _ _ Uj hjexp (fun _ => hexk)
    have hlw := liveWindowHead_of_data (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat
      χ.ω.width k hUjc hhd
    have hpl := occupiedCornerIsPlain_of_windowHead (oneTailOriginalRead H hH hNH true)
      χ.ω.period.toNat χ.ω.width k hUjc (betaRealize_span_eq Uj hjexp.connected hjexp.span_eq) hlw
    obtain ⟨p1, p2⟩ := hpl (by rw [hlive]; exact hlin α) c hc
    exact ⟨p1.trans (key c hc).1, p2.trans (key c hc).2⟩

end SkewRestorationBash
