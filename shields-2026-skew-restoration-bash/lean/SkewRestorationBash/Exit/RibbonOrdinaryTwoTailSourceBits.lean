/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryOneTailOriginal
import SkewRestorationBash.NonspanningZero
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSingleCorner
import SkewRestorationBash.Exit.RibbonOrdinaryAsymCornerBits
import SkewRestorationBash.Exit.RibbonOrdinaryAsymChain

/-!
# The corner bits of the two source readings, two tails, nonspanning zero board

Sector: the native zero board \(Z=(X_W\setminus\{s\},Y_W\setminus\{t\})\) of the source mark does
not span \([0,w]\).  Then the zero-pin window of the source has an internal square cut, so its top
corner is vacant, exactly as at an end vacancy for one tail.  When \(Z\) spans there is no such
cut and the corner carries \(Z\)'s own pole; that sector is not covered here.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

-- TODO-COPIED: `ordinaryZeroSpans_translate`, `two_tail_turned_monic` are private in
-- `RibbonOrdinaryTwoTailSingleCorner`; restated here.
/-- The zero-spanning test is translation invariant. -/
private theorem ordinaryZeroSpans_translate {W : Diagram} (hW : IsConnectedSkew W) (v : ℤ × ℤ)
    {s t : ℤ} : OrdinaryZeroSpans (translate v W) s t ↔ OrdinaryZeroSpans W s t := by
  have hr : ordinaryFullRows (translate v W) = ordinaryFullRows W := by
    ext y
    simp only [ordinaryFullRows, Finset.mem_insert, SkewRibbonPeriod.Response.mem_flagI,
      span_translate]
    constructor
    · rintro (h | ⟨h1, h2, h3⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2, by rwa [wordB_translate hW v h1 h2] at h3⟩
    · rintro (h | ⟨h1, h2, h3⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2, by rwa [wordB_translate hW v h1 h2]⟩
  have hc : ordinaryFullCols (translate v W) = ordinaryFullCols W := by
    ext y
    simp only [ordinaryFullCols, Finset.mem_insert, SkewRibbonPeriod.Response.mem_flagC,
      span_translate]
    constructor
    · rintro (h | ⟨h1, h2, h3⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2, by rwa [wordA_translate hW v h1 h2] at h3⟩
    · rintro (h | ⟨h1, h2, h3⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2, by rwa [wordA_translate hW v h1 h2]⟩
  unfold OrdinaryZeroSpans
  rw [hr, hc, span_translate]

-- TODO-COPIED: `one_tail_turned_monic`.
private theorem two_tail_turned_monic (ω : MarkedInner) (hω : ω.IsLegalNonempty) :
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

/-- Both readings of the source: the band corner at an interior pin is the live pole or zero. -/
theorem two_tail_source_corner_values {ω : MarkedInner} {A : Diagram} {N j : ℕ}
    (hω : ω.IsLegalNonempty) (hHH : ω.case = .a) (hp : 2 ≤ ω.period)
    (hA : IsConnectedSkew A) (hI : SkewRibbonPeriod.interior A = ∅)
    {s t : ℤ} (hph : ω.IsPhases s t) (hs : s < ω.widthZ) (htpos : 0 < t)
    (hnon : ¬ OrdinaryZeroSpans ω.W s t)
    (hj : 0 < j) (hjM : j < span A)
    (hN : N + 1 = span A * ω.period.toNat + ω.width)
    (hspan : span (ω.compose A) = N + 1)
    (cF : OrdinaryRibbonGridCuts (ω.compose A) (span A) ω.period.toNat ω.width)
    (cFr : OrdinaryRibbonGridCuts (rotate (ω.compose A)) (span A) ω.period.toNat ω.width) :
    let f := oneTailOriginalRead (ω.compose A) (hω.1.isConnectedSkew_compose hA) hspan
    let Q (τ : Bool) := oneTailBand (f τ) ω.period.toNat ω.width j
    Q false 0 (Fin.last ω.width) =
      (if ordinarySourceLiveBit A j then -(noTailPanelMonic (cellProfile ω.W).2)⁻¹ else 0) ∧
    Q true 0 (Fin.last ω.width) =
      (if ordinarySourceLiveBit (rotate A) j then -(noTailPanelMonic (cellProfile ω.W).2)⁻¹
        else 0) := by
  intro f Q
  have hW := hω.nonemptyMark.2.1
  let P := (cellProfile ω.W).2
  have h0 := two_tail_source_marked_corner hω hHH hp hA hI hph hs htpos hnon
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
  have hnonR : ¬ OrdinaryZeroSpans ω.rotate.W (ω.widthZ - t) (ω.widthZ - s) := by
    intro h
    apply hnon
    have hWr := hω.rotate.nonemptyMark.2.1
    have h2 := ordinaryZeroSpans_rotate hWr h
    have e : (span ω.rotate.W : ℤ) = ω.widthZ := by
      change (ω.rotate.width : ℤ) = _
      rw [MarkedInner.width_rotate]; rfl
    rw [e] at h2
    have e1 : ω.widthZ - (ω.widthZ - s) = s := by ring
    have e2 : ω.widthZ - (ω.widthZ - t) = t := by ring
    rw [e1, e2] at h2
    have e3 : SkewGluing.rotate ω.rotate.W = translate ω.v ω.W := by
      change SkewGluing.rotate (SkewGluing.rotate ω.upper) = _
      rw [SkewGluing.rotate_rotate]; rfl
    rw [e3] at h2
    exact (ordinaryZeroSpans_translate hω.nonemptyMark.2.1 ω.v).mp h2
  have h1 := two_tail_source_marked_corner hω.rotate hpa hpr
    (isConnectedSkew_rotate hA) (SkewRibbonPeriod.interior_rotate_eq_empty hI)
    (hω.isPhases_rotate hph) (by rw [MarkedInner.widthZ_rotate]; omega)
    (by omega) hnonR
    (f true) (MarkedInner.rotate_compose hA.2.1 ω).symm hj hMr hNr hgr
  have ht1 : Q true 0 (Fin.last ω.width) =
      if ordinarySourceLiveBit (rotate A) j then -(noTailPanelMonic P)⁻¹ else 0 := by
    have he := congrArg (fun v : ℕ =>
      oneTailBand (f true) ω.rotate.period.toNat v j 0 (Fin.last v)) (MarkedInner.width_rotate ω)
    exact he.symm.trans (by simpa only [two_tail_turned_monic ω hω] using h1)
  exact ⟨h0, ht1⟩

theorem two_tail_sourceCornerBitsAreLive {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hs : s < χ.ω.widthZ) (htpos : 0 < t) (hnon : ¬ OrdinaryZeroSpans χ.ω.W s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width)
    (cF : OrdinaryRibbonGridCuts (χ.ω.compose χ.D) (span χ.D) χ.ω.period.toNat χ.ω.width)
    (cFr : OrdinaryRibbonGridCuts (rotate (χ.ω.compose χ.D)) (span χ.D) χ.ω.period.toNat
      χ.ω.width) :
    SourceCornerBitsAreLive (χ.ω.compose χ.D) χ.D hF hNF χ.ω.period.toNat χ.ω.width
      (span χ.D) := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hp : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hm := noTailPanelMonic_ne_zero (cellProfile χ.ω.W).2
  intro σ k hk hkM
  have h := two_tail_source_corner_values hω hHH hp hχ.1.1 hI hph hs htpos hnon hk hkM hN hNF cF cFr
  unfold readingCornerBits cornerBit sourceBits
  cases σ
  · have h0 := h.1
    dsimp only at h0 ⊢
    cases hb : ordinarySourceLiveBit χ.D k <;> simp [hb] at h0 ⊢ <;> simp [h0, hm]
  · have h1 := h.2
    dsimp only at h1 ⊢
    cases hb : ordinarySourceLiveBit (rotate χ.D) k <;> simp [hb] at h1 ⊢ <;> simp [h1, hm]

end SkewRestorationBash
