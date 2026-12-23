/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymAllPinsPlain
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSector
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSourceBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCalibration
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailReferenceProducts
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymAllPinsExports
import SkewRestorationBash.Exit.RibbonOrdinaryAsymPinAssembly
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWindowRecog
import SkewRestorationBash.Exit.RibbonOrdinaryAsymLiveWindow
import SkewRestorationBash.Exit.RibbonOrdinaryAsymCornerRefl

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/RibbonOrdinaryAsymAllPinsPlain.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSector`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# Every occupied corner of the mate is plain

In each reading, the occupied corners at all interior pins carry the words of one connected
diagram of the span of the mark.  The reference is an occupied pin among `j` and `span D - j`,
where the exports of both pins share the cap gauge residue and the source series.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction

open Classical in
/-- In each reading, one connected diagram of the span of the mark carries the words of every
occupied corner of the mate at every interior pin. -/
theorem tt_occupiedCornerIsPlain_all_pins {χ : Chart} {N : ℕ} {s t : ℤ} {H : Diagram}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t) (hTT : TwoTailSector χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hSrc : ∀ (hF : IsConnectedSkew (χ.ω.compose χ.D)),
      SourceCornerBitsAreLive (χ.ω.compose χ.D) χ.D hF hNF χ.ω.period.toNat χ.ω.width
        (span χ.D))
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2) :
    ∀ σ : Bool, ∃ U : Diagram, IsConnectedSkew U ∧ span U = χ.ω.width ∧
      ∀ k, 0 < k → k < span χ.D →
        OccupiedCornerIsPlain (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k U := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  have hgrid := ordinary_one_tail_original_grid hχ hW hI hH hEq
  dsimp only at hgrid
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ := hgrid
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by omega
  have hM0 : 0 < span χ.D := by omega
  have hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 hM0
  have hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 hM0
  obtain ⟨S₀, hS₀, hexp⟩ := tt_pin_exports_all_pins hχ hW hHH hI hH hEq hph hTT hNF hNH hSrc hj hjM hAs α
    hα hd₀ hd₁
  have hm := ordinary_cornerBits_match hF hH hEq hNF hNH hN hw0 hpw cF cFr cH cHr
  have hmj : 0 < span χ.D - j := by omega
  have hmjM : span χ.D - j < span χ.D := by omega
  have hAs' := asymmetric_mirror hD hI hj hjM hAs
  -- one occupied reading at `j`, and the reflection to the other at `span D - j`
  have hrefl := cornerBits_reflect_of_cornerReflection
    (ordinaryCornerReflection_of_grid hH hNH hN hw0 hpw cH cHr)
  have hcard := corner_card_eq (oneTailOriginalRead H hH hNH)
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF) χ.ω.period.toNat χ.ω.width (span χ.D) j hj
    hjM hm
  have hb0 := hSrc hF false j hj hjM
  have hb1 := hSrc hF true j hj hjM
  have hne : cornerBit (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
      χ.ω.width j ≠ cornerBit (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
        χ.ω.period.toNat χ.ω.width j := by
    have h0 : readingCornerBits (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF)
        χ.ω.period.toNat χ.ω.width false j = sourceBits χ.D false j := hb0
    have h1 : readingCornerBits (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF)
        χ.ω.period.toNat χ.ω.width true j = sourceBits χ.D true j := hb1
    intro h
    exact hAs (by simpa [sourceBits] using (h0.symm.trans (h.trans h1)))
  have hone : ∃ σ' : Bool, cornerBit (oneTailOriginalRead H hH hNH σ') χ.ω.period.toNat
      χ.ω.width j = true := by
    have hpos : 0 < (Finset.univ.filter fun σ : Bool =>
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width j 0
          (Fin.last χ.ω.width) ≠ 0).card := by
      rw [hcard]
      revert hne
      cases cornerBit (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
        χ.ω.width j <;>
      cases cornerBit (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
        χ.ω.width j <;> simp
    obtain ⟨σ', hσ'⟩ := Finset.card_pos.mp hpos
    refine ⟨σ', ?_⟩
    have := (Finset.mem_filter.mp hσ').2
    unfold cornerBit
    simp [this]
  have href : ∀ σ : Bool, ∃ r, (0 < r ∧ r < span χ.D) ∧
      cornerBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width r = true := by
    intro σ
    obtain ⟨σ', hσ'⟩ := hone
    by_cases hσ : σ = σ'
    · subst hσ; exact ⟨j, ⟨hj, hjM⟩, hσ'⟩
    · refine ⟨span χ.D - j, ⟨hmj, hmjM⟩, ?_⟩
      have hσσ : σ = !σ' := by cases σ <;> cases σ' <;> simp_all
      have hr := hrefl j hj hjM
      have hr' : span χ.D - (span χ.D - j) = j := by omega
      cases σ' <;> subst hσσ
      · -- `σ = true`: the turned bit at `span D - j` is the forward bit at `j`
        have h := hrefl (span χ.D - j) hmj hmjM
        rw [hr'] at h
        simpa [readingCornerBits] using h.trans hσ'
      · have h := hrefl j hj hjM
        simpa [readingCornerBits] using h.symm.trans hσ'
  intro σ
  obtain ⟨r, ⟨hr0, hrM⟩, hrb⟩ := href σ
  have hrne : oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width r 0
      (Fin.last χ.ω.width) ≠ 0 := by
    unfold cornerBit at hrb
    simpa using hrb
  cases σ
  · obtain ⟨m, Uj, hj', hjw⟩ := (hexp r hr0 hrM).1 hrne
    refine ⟨betaRealize Uj hj'.connected, betaRealize_connected Uj hj'.connected,
      betaRealize_span_eq Uj hj'.connected hj'.span_eq, fun k hk hkM => ?_⟩
    have hdata := ordinaryWindowHeadData_of_exports (oneTailOriginalRead H hH hNH false)
      χ.ω.period.toNat χ.ω.width k _ S₀ Uj hj' (fun hne => by
        obtain ⟨m', U', h', hw'⟩ := (hexp k hk hkM).1 hne
        exact ⟨m', U', h', hw'⟩)
    exact occupiedCornerIsPlain_of_windowHead _ _ _ _ (betaRealize_connected Uj hj'.connected)
      (betaRealize_span_eq Uj hj'.connected hj'.span_eq)
      (liveWindowHead_of_data _ _ _ _ (betaRealize_connected Uj hj'.connected) hdata)
  · obtain ⟨m, Uj, hj', hjw⟩ := (hexp r hr0 hrM).2 hrne
    refine ⟨betaRealize Uj hj'.connected, betaRealize_connected Uj hj'.connected,
      betaRealize_span_eq Uj hj'.connected hj'.span_eq, fun k hk hkM => ?_⟩
    have hdata := ordinaryWindowHeadData_of_exports (oneTailOriginalRead H hH hNH true)
      χ.ω.period.toNat χ.ω.width k _ S₀ Uj hj' (fun hne => by
        obtain ⟨m', U', h', hw'⟩ := (hexp k hk hkM).2 hne
        exact ⟨m', U', h', hw'⟩)
    exact occupiedCornerIsPlain_of_windowHead _ _ _ _ (betaRealize_connected Uj hj'.connected)
      (betaRealize_span_eq Uj hj'.connected hj'.span_eq)
      (liveWindowHead_of_data _ _ _ _ (betaRealize_connected Uj hj'.connected) hdata)

end SkewRestorationBash
