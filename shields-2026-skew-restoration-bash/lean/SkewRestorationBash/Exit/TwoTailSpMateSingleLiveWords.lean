/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpWindow
import SkewRestorationBash.Exit.MateSingleLiveWords
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSectorSp
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailLiveCornerBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpanningCalibration
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymCornerBits
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymCornerCount
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymSourceBits
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymSourcePinData
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymAllPinsExports
import SkewRestorationBash.Exit.TwoTailSpLiveCapCompose
import SkewRestorationBash.Exit.TwoTailSpLiveCapComposeTurned
import SkewRestorationBash.Exit.TwoTailSpMateLivePin
import SkewRestorationBash.Exit.TwoTailSpLiveCapComposeTurnedWords

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/MateSingleLiveWords.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSectorSp`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# The words of a singly live pin of the mate

TODO-COPIED from `live_cap_of_chart_all` (`Exit/LiveCapOfChartAll.lean`), restricted to the singly live
cases and with the `_words` flag theorems in place of the flag theorems.

One asymmetric pin supplies the source data: the common series `S₀` and the live and zero source
pins of each reading.  At an interior pin where exactly one reading of the mate is live, the cap
flags of the two readings are those of one board and its half-turn, and the live window has the
words of that board.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (rowSet colSet)

open Classical in
theorem tts_mate_single_live_words {χ : Chart} {N : ℕ} {s t : ℤ} {H : Diagram}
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
    ((oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k 0
          (Fin.last χ.ω.width) =
      -(noTailTopEval χ.ω.width (X - C α))⁻¹ ∧
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width k 0
          (Fin.last χ.ω.width) = -(noTailPanelMonic (cellProfile (spZ χ.ω s t hTT.2.2)).2)⁻¹) →
        ∃ (m : ℕ) (U : BetaDiagram (m + 1)) (hU : U.Connected),
          (∀ σ : Bool, ((OneTailActualCap.ofCut (if σ then rotate H else H) χ.ω.width
              (by cases σ; exact hd₀; exact hd₁)).cols.map Fin.valEmbedding =
              colSet (if σ then U.rotation else U)) ∧
            ∃ s ∈ insert χ.ω.width (rowSet (if σ then U.rotation else U)),
              s ∉ (OneTailActualCap.ofCut (if σ then rotate H else H) χ.ω.width
                (by cases σ; exact hd₀; exact hd₁)).rows.map Fin.valEmbedding ∧
              (OneTailActualCap.ofCut (if σ then rotate H else H) χ.ω.width
                (by cases σ; exact hd₀; exact hd₁)).rows.map Fin.valEmbedding =
                (insert χ.ω.width (rowSet (if σ then U.rotation else U))).erase s) ∧
          IsConnectedSkew (betaRealize U hU) ∧ span (betaRealize U hU) = χ.ω.width ∧
          cellSchur (betaRealize U hU) = cellSchur χ.ω.W ∧
          (∀ c : ℕ, c ≤ χ.ω.width →
            Xw H ((k * χ.ω.period.toNat + c : ℕ) : ℤ) = Xw (betaRealize U hU) (c : ℤ) ∧
            Yw H ((k * χ.ω.period.toNat + c : ℕ) : ℤ) = Yw (betaRealize U hU) (c : ℤ))) ∧
      ((oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k 0
          (Fin.last χ.ω.width) = -(noTailPanelMonic (cellProfile (spZ χ.ω s t hTT.2.2)).2)⁻¹ ∧
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width k 0
          (Fin.last χ.ω.width) =
      -(noTailTopEval χ.ω.width (X - C α))⁻¹) →
        ∃ (m : ℕ) (U : BetaDiagram (m + 1)) (hU : U.Connected),
          (∀ σ : Bool, ((OneTailActualCap.ofCut (if σ then rotate H else H) χ.ω.width
              (by cases σ; exact hd₀; exact hd₁)).cols.map Fin.valEmbedding =
              colSet (if σ then U else U.rotation)) ∧
            ∃ s ∈ insert χ.ω.width (rowSet (if σ then U else U.rotation)),
              s ∉ (OneTailActualCap.ofCut (if σ then rotate H else H) χ.ω.width
                (by cases σ; exact hd₀; exact hd₁)).rows.map Fin.valEmbedding ∧
              (OneTailActualCap.ofCut (if σ then rotate H else H) χ.ω.width
                (by cases σ; exact hd₀; exact hd₁)).rows.map Fin.valEmbedding =
                (insert χ.ω.width (rowSet (if σ then U else U.rotation))).erase s) ∧
          IsConnectedSkew (betaRealize U hU) ∧ span (betaRealize U hU) = χ.ω.width ∧
          cellSchur (betaRealize U hU) = cellSchur χ.ω.W ∧
          (∀ c : ℕ, c ≤ χ.ω.width →
            Xw (rotate H) ((k * χ.ω.period.toNat + c : ℕ) : ℤ) = Xw (betaRealize U hU) (c : ℤ) ∧
            Yw (rotate H) ((k * χ.ω.period.toNat + c : ℕ) : ℤ) = Yw (betaRealize U hU) (c : ℤ))) := by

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
  have hSrc : ∀ (hF : IsConnectedSkew (χ.ω.compose χ.D)),
      TTSourceCornerBitsAreLive χ.ω.W (χ.ω.compose χ.D) χ.D hF hNF χ.ω.period.toNat χ.ω.width
        (span χ.D) := fun hF' =>
    tts_sourceCornerBitsAreLive_of_lower hχ hW hHH hI hph hTT hF' hNF hN cF cFr
  obtain ⟨S₀, hS₀, hS0img, pl, pz, L, Z, hpl, hpz, hbl, hbz, hL, hZ, hLc, hZc, hPI⟩ :=
    tts_source_pin_data hχ hW hHH hI hH hEq hph hTT hNF hSrc hj₀ hjM₀ hAs α hα
  have hinj : Function.Injective (markedCapRawEval χ.ω.width) := marked_cap_raw_eval_injective hw0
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
  have hm := tts_ordinary_cornerBits_match χ.ω.W hF hH hEq hNF hNH hN hw0 hpw cF cFr cH cHr
  have hpairBand := ordinary_one_tail_original_band_pair hF hH hEq hNF hNH hN hpw hkM
  have hcf' : Vf ≠ 0 → oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat
      χ.ω.width k 0 (Fin.last χ.ω.width) = -(noTailTopEval χ.ω.width (X - C α))⁻¹ :=
    fun hV => tts_corner_of_residue_ne_zero obsf hw0 hclf hV
  have hct' : Vt ≠ 0 → oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat
      χ.ω.width k 0 (Fin.last χ.ω.width) = -(noTailTopEval χ.ω.width (X - C α))⁻¹ :=
    fun hV => tts_corner_of_residue_ne_zero obst hw0 hclt hV
  have hα'' : α = ttAlpha χ.ω.W χ.ω.width :=
    root_unique hw0 hα (ttAlpha_spec hWc hw0 rfl)
  have hlne : -(noTailTopEval χ.ω.width (X - C α))⁻¹ ≠ 0 := by
    have he : Function.Injective (noTailTopEval χ.ω.width) :=
      positiveRawEmbedding.injective.comp hinj
    exact neg_ne_zero.mpr (inv_ne_zero ((map_ne_zero_iff _ he).mpr (Polynomial.X_sub_C_ne_zero α)))
  have hdiff := tts_zero_corner_ne_live hω hD hHH hp hph hTT α hα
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
    rw [← hα'']
    apply decide_eq_true
    cases σ
    · exact hcf' hV
    · exact hct' hV
  have hres := bool_pred_eq_of_count (fun σ : Bool => (if σ then Vt else Vf) ≠ 0)
    (fun σ : Bool => ttCornerBit χ.ω.W (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat
      χ.ω.width k = true) hsub
    (by convert (hcard.trans hcount.symm).le using 2 <;> (ext σ; simp))
  have hbit : ∀ σ : Bool, oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k 0
      (Fin.last χ.ω.width) = -(noTailTopEval χ.ω.width (X - C α))⁻¹ →
      (if σ then Vt else Vf) ≠ 0 := by
    intro σ hl
    apply hres σ
    unfold ttCornerBit
    rw [← hα'']
    exact decide_eq_true hl
  have hα' : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile (rotate χ.ω.W)).2 :=
    hα.trans (ordinary_one_tail_monic_of_whole hWc (isConnectedSkew_rotate hWc)
      (cellSchur_rotate χ.ω.W).symm)
  have hMpos : 0 < span χ.D := by omega
  have hc0 : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
    simpa using cF.2 0 hMpos
  have hc1 : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1) := by
    simpa using cFr.2 0 hMpos
  let A := OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hc0
  let B := OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hc1
  have hadd := cleared_live_matrix_add (markedCapRawEval χ.ω.width) α hclf hclt
  rw [hsum, ← hcount] at hadd
  have hcornerF : Vf ≠ 0 ↔ oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat
      χ.ω.width k 0 (Fin.last χ.ω.width) = -(noTailTopEval χ.ω.width (X - C α))⁻¹ :=
    ⟨hcf', fun h => by simpa using hbit false h⟩
  have hcornerT : Vt ≠ 0 ↔ oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat
      χ.ω.width k 0 (Fin.last χ.ω.width) = -(noTailTopEval χ.ω.width (X - C α))⁻¹ :=
    ⟨hct', fun h => by simpa using hbit true h⟩
  have hadd := cleared_live_matrix_add (markedCapRawEval χ.ω.width) α hclf hclt
  rw [hsum, ← hcount] at hadd
  refine ⟨fun ⟨hlf, hlt⟩ => ?_, fun ⟨hlf, hlt⟩ => ?_⟩
  · have hVf := hcornerF.mpr hlf
    have hVt0 : Vt = 0 := by
      by_contra hne; exact hdiff (hlt.symm.trans (hct' hne))
    have hc1' : (Finset.univ.filter fun σ : Bool => (if σ then Vt else Vf) ≠ 0).card = 1 := by
      have : (Finset.univ.filter fun σ : Bool => (if σ then Vt else Vf) ≠ 0) = {false} := by
        ext σ; cases σ <;> simp [hVf, hVt0]
      rw [this]; rfl
    have hadd2 : HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α (Qf + Qt)
        ((-((1 : ℕ) : markedCapLowerField χ.ω.width)) • coframeTensor χ.ω.width 1 S₀) := by
      convert hadd using 4
      convert hc1'.symm
    have h1 : (-((1 : ℕ) : markedCapLowerField χ.ω.width)) • coframeTensor χ.ω.width 1 S₀ =
        -coframeTensor χ.ω.width 1 S₀ := by
      rw [neg_smul, Nat.cast_one, one_smul]
    rw [h1] at hadd2
    subst hVt0
    exact tts_live_cap_flags_of_one_pin_compose_words hχ hW hHH hI hH hEq hp hph hTT hshort hNH hN α hk hkM
      (fun σ => by cases σ; exact hd₀; exact hd₁) A B hα' (by rw [hlf]; exact hlne) Qf Qt hQf Vf hVf hclf hclt hα S₀
      hS₀ hS0img hadd2
  · have hVt := hcornerT.mpr hlt
    have hVf0 : Vf = 0 := by
      by_contra hne; exact hdiff (hlf.symm.trans (hcf' hne))
    have hc1' : (Finset.univ.filter fun σ : Bool => (if σ then Vt else Vf) ≠ 0).card = 1 := by
      have : (Finset.univ.filter fun σ : Bool => (if σ then Vt else Vf) ≠ 0) = {true} := by
        ext σ; cases σ <;> simp [hVt, hVf0]
      rw [this]; rfl
    have hadd2 : HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α (Qf + Qt)
        ((-((1 : ℕ) : markedCapLowerField χ.ω.width)) • coframeTensor χ.ω.width 1 S₀) := by
      convert hadd using 4
      convert hc1'.symm
    have h1 : (-((1 : ℕ) : markedCapLowerField χ.ω.width)) • coframeTensor χ.ω.width 1 S₀ =
        -coframeTensor χ.ω.width 1 S₀ := by
      rw [neg_smul, Nat.cast_one, one_smul]
    rw [h1] at hadd2
    subst hVf0
    exact tts_live_cap_flags_of_one_pin_compose_turned_words hχ hW hHH hI hH hEq hp hph hTT hshort hNH hN α hk hkM
      (fun σ => by cases σ; exact hd₀; exact hd₁) A B hα' (by rw [hlt]; exact hlne) Qf Qt hQt Vt hVt hclt hclf hα S₀
      hS₀ hS0img hadd2

end SkewRestorationBash
