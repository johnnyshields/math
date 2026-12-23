/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpWindow
import SkewRestorationBash.Exit.RibbonOrdinaryAsymAllPinsExports
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSectorSp
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailLiveCornerBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpanningCalibration
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymCornerBits
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymCornerCount
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymSourcePinData
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymAllPins
import SkewRestorationBash.Exit.RibbonOrdinaryAsymPinC2

/-!
# Window exports with the source series identified

The statement of `tts_pin_exports_all_pins` with the common source series `S₀` carrying its image: its
coefficients through the width are those of the product of the coframes of the mark's end window and
its rotation.
-/

/-!
# The window exports of the occupied heads at every interior pin

Every occupied head of either reading of the mate, at every interior pin, is the realized head of a
window export with the common cap gauge residue of its reading and the common source series.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction

open Classical in
/-- At every interior pin, an occupied head of either reading carries a window export with the
cap gauge residue of its reading and a series `S₀` common to all pins and readings. -/
theorem tts_pin_exports_all_pins_S0 {χ : Chart} {N : ℕ} {s t : ℤ} {H : Diagram}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t) (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hSrc : ∀ (hF : IsConnectedSkew (χ.ω.compose χ.D)),
      TTSourceCornerBitsAreLive χ.ω.W (χ.ω.compose χ.D) χ.D hF hNF χ.ω.period.toNat χ.ω.width
        (span χ.D))
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1)) :
    ∃ S₀ : PowerSeries (markedCapLowerField χ.ω.width), PowerSeries.constantCoeff S₀ = 1 ∧
      (∀ i ≤ χ.ω.width, algebraMap (markedCapLowerField χ.ω.width) PhysicalCoframeField
          (PowerSeries.coeff i S₀) =
        (cellPhysicalCoframe χ.ω.W * cellPhysicalCoframe (rotate χ.ω.W)).coeff i) ∧
      ∀ k, 0 < k → k < span χ.D →
        (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k 0
            (Fin.last χ.ω.width) =
      -(noTailTopEval χ.ω.width (X - C α))⁻¹ →
          ∃ (m : ℕ) (U : SkewCofactorIndependence.BetaDiagram (m + 1))
            (h : WindowExportData χ.ω.width
              (liveCapGaugeResidue α (OneTailActualCap.ofCut H χ.ω.width hd₀).lowerInverse
                (OneTailActualCap.ofCut H χ.ω.width hd₀).no_zero :
                  PowerSeries (markedCapLowerField χ.ω.width)) S₀ m U),
            ∀ c : ℕ, c ≤ χ.ω.width →
              Xw H ((k * χ.ω.period.toNat + c : ℕ) : ℤ) = Xw (betaRealize U h.connected) c ∧
              Yw H ((k * χ.ω.period.toNat + c : ℕ) : ℤ) = Yw (betaRealize U h.connected) c) ∧
        (oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width k 0
            (Fin.last χ.ω.width) =
      -(noTailTopEval χ.ω.width (X - C α))⁻¹ →
          ∃ (m : ℕ) (U : SkewCofactorIndependence.BetaDiagram (m + 1))
            (h : WindowExportData χ.ω.width
              (liveCapGaugeResidue α (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).lowerInverse
                (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).no_zero :
                  PowerSeries (markedCapLowerField χ.ω.width)) S₀ m U),
            ∀ c : ℕ, c ≤ χ.ω.width →
              Xw (rotate H) ((k * χ.ω.period.toNat + c : ℕ) : ℤ) =
                Xw (betaRealize U h.connected) c ∧
              Yw (rotate H) ((k * χ.ω.period.toNat + c : ℕ) : ℤ) =
                Yw (betaRealize U h.connected) c) := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hp : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  have hWc := hω.nonemptyMark.2.1
  have hgrid := ordinary_one_tail_original_grid hχ hW hI hH hEq
  dsimp only at hgrid
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ := hgrid
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by omega
  obtain ⟨S₀, hS₀, hS0img, pl, pz, L, Z, hpl, hpz, hbl, hbz, hL, hZ, hLc, hZc, hPI⟩ :=
    tts_source_pin_data hχ hW hHH hI hH hEq hph hTT hNF hSrc hj hjM hAs α hα
  have hm := tts_ordinary_cornerBits_match χ.ω.W hF hH hEq hNF hNH hN hw0 hpw cF cFr cH cHr
  have hinj : Function.Injective (markedCapRawEval χ.ω.width) := marked_cap_raw_eval_injective hw0
  refine ⟨S₀, hS₀, hS0img, fun k hk hkM => ?_⟩
  have hJ : k * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    have hMul := Nat.mul_le_mul_right χ.ω.period.toNat (show k + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at hMul
    omega
  obtain ⟨Qf, hQf, obsf, -⟩ := ordinary_second_pole_actual_window_with_incidence
    (oneTailOriginalRead H hH hNH false) hN hw0 hpw (by simpa [oneTailOriginalRead] using cH)
    hk hkM (OneTailActualCap.ofCut _ χ.ω.width (by simpa [oneTailOriginalRead] using hd₀)) α hJ
  obtain ⟨Qt, hQt, obst, -⟩ := ordinary_second_pole_actual_window_with_incidence
    (oneTailOriginalRead H hH hNH true) hN hw0 hpw (by simpa [oneTailOriginalRead] using cHr)
    hk hkM (OneTailActualCap.ofCut _ χ.ω.width (by simpa [oneTailOriginalRead] using hd₁)) α hJ
  obtain ⟨Vf, hclf, hformf⟩ := bandResidueDichotomyOneTail hω hp hD hI hH hEq hNH hN α hk hkM hd₀
    Qf hQf
  obtain ⟨Vt, hclt, hformt⟩ := bandResidueDichotomyOneTailTurned hω hp hD hI hH hEq hNH hN α hk hkM
    hd₁ Qt hQt
  have hpairBand := ordinary_one_tail_original_band_pair hF hH hEq hNF hNH hN hpw hkM
  have hlne : -(noTailTopEval χ.ω.width (X - C α))⁻¹ ≠ 0 := by
    have he : Function.Injective (noTailTopEval χ.ω.width) :=
      positiveRawEmbedding.injective.comp hinj
    exact neg_ne_zero.mpr (inv_ne_zero ((map_ne_zero_iff _ he).mpr (Polynomial.X_sub_C_ne_zero α)))
  have hcf' : Vf ≠ 0 → oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat
      χ.ω.width k 0 (Fin.last χ.ω.width) = -(noTailTopEval χ.ω.width (X - C α))⁻¹ :=
    fun hV => tts_corner_of_residue_ne_zero obsf hw0 hclf hV
  have hct' : Vt ≠ 0 → oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat
      χ.ω.width k 0 (Fin.last χ.ω.width) = -(noTailTopEval χ.ω.width (X - C α))⁻¹ :=
    fun hV => tts_corner_of_residue_ne_zero obst hw0 hclt hV
  have hcf : Vf ≠ 0 → oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat
      χ.ω.width k 0 (Fin.last χ.ω.width) ≠ 0 := fun hV => by rw [hcf' hV]; exact hlne
  have hct : Vt ≠ 0 → oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat
      χ.ω.width k 0 (Fin.last χ.ω.width) ≠ 0 := fun hV => by rw [hct' hV]; exact hlne
  have hα' : α = ttAlpha χ.ω.W χ.ω.width :=
    root_unique hw0 hα (ttAlpha_spec hWc hw0 rfl)
  have hF0 := band_phys_at_pin (M := span χ.D)
    (fun k => oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
      χ.ω.period.toNat χ.ω.width k)
    (fun k => ttCornerBit χ.ω.W (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
      χ.ω.period.toNat χ.ω.width k) (hPI false)
    (hpl false).1 (hpl false).2 (hpz false).1 (hpz false).2 (hbl false) (hbz false) (L false)
    (Z false) (hL false) (hZ false) (k := k) hk hkM
  have hF1 := band_phys_at_pin (M := span χ.D)
    (fun k => oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
      χ.ω.period.toNat χ.ω.width k)
    (fun k => ttCornerBit χ.ω.W (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
      χ.ω.period.toNat χ.ω.width k) (hPI true)
    (hpl true).1 (hpl true).2 (hpz true).1 (hpz true).2 (hbl true) (hbz true) (L true)
    (Z true) (hL true) (hZ true) (k := k) hk hkM
  have hpair := hpair_of_bands (M := span χ.D)
    (fun σ => oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k)
    (fun σ => oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ) χ.ω.period.toNat
      χ.ω.width k) Qf Qt (L false) (L true) (Z false) (Z true)
    (ttCornerBit χ.ω.W (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat χ.ω.width k)
    (ttCornerBit χ.ω.W (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat χ.ω.width k)
    hQf hQt hpairBand hF0 hF1
  have hcount := head_count_at_pin (markedCapRawEval χ.ω.width) hinj α S₀ hS₀ (L false) (L true)
    (Z false) (Z true) Qf Qt (hLc false) (hLc true) (hZc false) (hZc true)
    (ttCornerBit χ.ω.W (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat χ.ω.width k)
    (ttCornerBit χ.ω.W (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat χ.ω.width k)
    hpair Vf Vt hclf hclt hformf hformt
  have hsum := hsum_of_bands (markedCapRawEval χ.ω.width) hinj α S₀ (L false) (L true) (Z false)
    (Z true) Qf Qt (hLc false) (hLc true) (hZc false) (hZc true)
    (ttCornerBit χ.ω.W (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat χ.ω.width k)
    (ttCornerBit χ.ω.W (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat χ.ω.width k)
    hpair Vf Vt hclf hclt
  have hcard := tts_corner_card_eq χ.ω.W (oneTailOriginalRead H hH hNH)
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF) χ.ω.period.toNat χ.ω.width (span χ.D) k hk hkM
    hm
  have hsub : ∀ σ : Bool, (if σ then Vt else Vf) ≠ 0 →
      ttCornerBit χ.ω.W (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k = true := by
    intro σ hV
    unfold ttCornerBit
    rw [← hα']
    apply decide_eq_true
    cases σ
    · exact hcf' hV
    · exact hct' hV
  have hres := bool_pred_eq_of_count (fun σ : Bool => (if σ then Vt else Vf) ≠ 0)
    (fun σ : Bool => ttCornerBit χ.ω.W (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat
      χ.ω.width k = true) hsub
    (by convert (hcard.trans hcount.symm).le using 2 <;> (ext σ; simp))
  have hex := pin_head_exports (Wd := χ.ω.W) hω hp hD hI hH hEq hNH hN α hk hkM hd₀ hd₁ Qf Qt hQf hQt
    Vf Vt hclf hclt hformf hformt hcf hct hWc (show span χ.ω.W = χ.ω.width from rfl) hα S₀ hS₀ hS0img
    ((if ttCornerBit χ.ω.W (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
        χ.ω.width k then 1 else 0) +
      (if ttCornerBit χ.ω.W (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
        χ.ω.width k then 1 else 0)) hsum (by convert hcount using 3)
  have hbit : ∀ σ : Bool, oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k 0
      (Fin.last χ.ω.width) = -(noTailTopEval χ.ω.width (X - C α))⁻¹ →
      (if σ then Vt else Vf) ≠ 0 := by
    intro σ hl
    apply hres σ
    unfold ttCornerBit
    rw [← hα']
    exact decide_eq_true hl
  refine ⟨fun hl => ?_, fun hl => ?_⟩
  · exact hex.1 (by simpa using hbit false hl)
  · exact hex.2 (by simpa using hbit true hl)

end SkewRestorationBash
