/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymAllPinsExports
import SkewRestorationBash.Exit.LiveCapCompose
import SkewRestorationBash.Exit.LiveCapComposeTurned

/-!
# `lem:ordinary-live-cap` at an asymmetric interior pin of a chart

At an interior pin where exactly one source reading is live, exactly one head of the mate is live,
and the source data of the chart supply its residue, the common series and the sum of the heads.
The live head is the forward one or the turned one, and the cap flags follow in either case.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (rowSet colSet)

open Classical in
theorem live_cap_of_chart {χ : Chart} {N : ℕ} {s : ℤ} {H : Diagram}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s 0)
    (hshort : s < χ.ω.widthZ)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1)) :
    ∃ S₀ : PowerSeries (markedCapLowerField χ.ω.width), PowerSeries.constantCoeff S₀ = 1 ∧
      ((oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j 0
          (Fin.last χ.ω.width) ≠ 0 ∧
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width j 0
          (Fin.last χ.ω.width) = 0 ∧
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
          cellSchur (betaRealize U hU) = cellSchur χ.ω.W) ∨
       (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j 0
          (Fin.last χ.ω.width) = 0 ∧
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width j 0
          (Fin.last χ.ω.width) ≠ 0 ∧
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
          cellSchur (betaRealize U hU) = cellSchur χ.ω.W)) := by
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
      SourceCornerBitsAreLive (χ.ω.compose χ.D) χ.D hF hNF χ.ω.period.toNat χ.ω.width
        (span χ.D) := fun hF' =>
    sourceCornerBitsAreLive_of_lower hχ hW hHH hI hph hF' hNF hN cF cFr
  obtain ⟨S₀, hS₀, hS0img, pl, pz, L, Z, hpl, hpz, hbl, hbz, hL, hZ, hLc, hZc, hPI⟩ :=
    source_pin_data hχ hW hHH hI hH hEq hph hNF hSrc hj hjM hAs α hα
  have hinj : Function.Injective (markedCapRawEval χ.ω.width) := marked_cap_raw_eval_injective hw0
  refine ⟨S₀, hS₀, ?_⟩
  have hk := hj
  have hkM := hjM
  have hJ : j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    have hMul := Nat.mul_le_mul_right χ.ω.period.toNat (show j + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at hMul
    omega
  obtain ⟨Qf, hQf, -⟩ := ordinary_second_pole_actual_window_with_incidence
    (oneTailOriginalRead H hH hNH false) hN hw0 hpw (by simpa [oneTailOriginalRead] using cH)
    hk hkM (OneTailActualCap.ofCut _ χ.ω.width (by simpa [oneTailOriginalRead] using hd₀)) α hJ
  obtain ⟨Qt, hQt, -⟩ := ordinary_second_pole_actual_window_with_incidence
    (oneTailOriginalRead H hH hNH true) hN hw0 hpw (by simpa [oneTailOriginalRead] using cHr)
    hk hkM (OneTailActualCap.ofCut _ χ.ω.width (by simpa [oneTailOriginalRead] using hd₁)) α hJ
  obtain ⟨Vf, hclf, hformf⟩ := bandResidueDichotomyOneTail hω hp hD hI hH hEq hNH hN α hk hkM hd₀
    Qf hQf
  obtain ⟨Vt, hclt, hformt⟩ := bandResidueDichotomyOneTailTurned hω hp hD hI hH hEq hNH hN α hk hkM
    hd₁ Qt hQt
  have hm := ordinary_cornerBits_match hF hH hEq hNF hNH hN hw0 hpw cF cFr cH cHr
  have hpairBand := ordinary_one_tail_original_band_pair hF hH hEq hNF hNH hN hpw hkM
  have hcf : Vf ≠ 0 → oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat
      χ.ω.width j 0 (Fin.last χ.ω.width) ≠ 0 := by
    intro hV hz
    have h0 := liveWindowZeroCornerResidue hω hp hD hI hH hEq hNH hN α hk hkM hd₀ Qf hQf hz
    exact hV (cleared_live_matrix_unique (markedCapRawEval χ.ω.width) hinj α hclf h0)
  have hct : Vt ≠ 0 → oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat
      χ.ω.width j 0 (Fin.last χ.ω.width) ≠ 0 := by
    intro hV hz
    have h0 := liveWindowZeroCornerResidueTurned hω hp hD hI hH hEq hNH hN α hk hkM hd₁ Qt hQt hz
    exact hV (cleared_live_matrix_unique (markedCapRawEval χ.ω.width) hinj α hclt h0)
  have hF0 := band_phys_at_pin (M := span χ.D)
    (fun k => oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
      χ.ω.period.toNat χ.ω.width k)
    (fun k => cornerBit (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
      χ.ω.period.toNat χ.ω.width k) (hPI false)
    (hpl false).1 (hpl false).2 (hpz false).1 (hpz false).2 (hbl false) (hbz false) (L false)
    (Z false) (hL false) (hZ false) (k := j) hk hkM
  have hF1 := band_phys_at_pin (M := span χ.D)
    (fun k => oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
      χ.ω.period.toNat χ.ω.width k)
    (fun k => cornerBit (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
      χ.ω.period.toNat χ.ω.width k) (hPI true)
    (hpl true).1 (hpl true).2 (hpz true).1 (hpz true).2 (hbl true) (hbz true) (L true)
    (Z true) (hL true) (hZ true) (k := j) hk hkM
  have hpair := hpair_of_bands (M := span χ.D)
    (fun σ => oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width j)
    (fun σ => oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ) χ.ω.period.toNat
      χ.ω.width j) Qf Qt (L false) (L true) (Z false) (Z true)
    (cornerBit (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat χ.ω.width j)
    (cornerBit (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat χ.ω.width j)
    hQf hQt hpairBand hF0 hF1
  have hcount := head_count_at_pin (markedCapRawEval χ.ω.width) hinj α S₀ hS₀ (L false) (L true)
    (Z false) (Z true) Qf Qt (hLc false) (hLc true) (hZc false) (hZc true)
    (cornerBit (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat χ.ω.width j)
    (cornerBit (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat χ.ω.width j)
    hpair Vf Vt hclf hclt hformf hformt
  have hsum := hsum_of_bands (markedCapRawEval χ.ω.width) hinj α S₀ (L false) (L true) (Z false)
    (Z true) Qf Qt (hLc false) (hLc true) (hZc false) (hZc true)
    (cornerBit (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat χ.ω.width j)
    (cornerBit (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat χ.ω.width j)
    hpair Vf Vt hclf hclt
  have hcard := corner_card_eq (oneTailOriginalRead H hH hNH)
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF) χ.ω.period.toNat χ.ω.width (span χ.D) j hk hkM
    hm
  have hsub : ∀ σ : Bool, (if σ then Vt else Vf) ≠ 0 →
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width j 0
        (Fin.last χ.ω.width) ≠ 0 := by
    intro σ
    cases σ
    · exact hcf
    · exact hct
  have hres := corner_ne_zero_iff_residue_ne_zero (fun σ : Bool =>
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width j 0
        (Fin.last χ.ω.width)) (fun σ : Bool => if σ then Vt else Vf) hsub
    (by convert (hcard.trans hcount.symm).le using 2 <;> (ext σ; simp))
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
  have hbF : cornerBit (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
      χ.ω.width j = ordinarySourceLiveBit χ.D j := hSrc hF false j hj hjM
  have hbT : cornerBit (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
      χ.ω.width j = ordinarySourceLiveBit (rotate χ.D) j := hSrc hF true j hj hjM
  have hone : (Finset.univ.filter fun σ : Bool => (if σ then Vt else Vf) ≠ 0).card = 1 := by
    have h := hcount
    rw [hbF, hbT] at h
    have hs1 : ((if ordinarySourceLiveBit χ.D j = true then 1 else 0) +
        (if ordinarySourceLiveBit (rotate χ.D) j = true then 1 else 0) : ℕ) = 1 := by
      revert hAs
      cases ordinarySourceLiveBit χ.D j <;> cases ordinarySourceLiveBit (rotate χ.D) j <;> simp
    convert h.trans hs1
  have h1 : (-((1 : ℕ) : markedCapLowerField χ.ω.width)) • coframeTensor χ.ω.width 1 S₀ =
      -coframeTensor χ.ω.width 1 S₀ := by
    rw [neg_smul, Nat.cast_one, one_smul]
  have hadd2 : HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α (Qf + Qt)
      (-coframeTensor χ.ω.width 1 S₀) := by
    rw [← h1]
    convert hadd using 4
    convert hone.symm
  have hcornerF : Vf ≠ 0 ↔ oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat
      χ.ω.width j 0 (Fin.last χ.ω.width) ≠ 0 :=
    ⟨hcf, fun h => by simpa using hres false h⟩
  have hcornerT : Vt ≠ 0 ↔ oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat
      χ.ω.width j 0 (Fin.last χ.ω.width) ≠ 0 :=
    ⟨hct, fun h => by simpa using hres true h⟩
  have hexact : (Vf ≠ 0 ∧ Vt = 0) ∨ (Vf = 0 ∧ Vt ≠ 0) := by
    by_cases hf : Vf = 0 <;> by_cases ht : Vt = 0
    · exfalso
      have : (Finset.univ.filter fun σ : Bool => (if σ then Vt else Vf) ≠ 0) = ∅ := by
        ext σ; cases σ <;> simp [hf, ht]
      rw [this] at hone; simp at hone
    · exact Or.inr ⟨hf, ht⟩
    · exact Or.inl ⟨hf, ht⟩
    · exfalso
      have : (Finset.univ.filter fun σ : Bool => (if σ then Vt else Vf) ≠ 0) = Finset.univ := by
        ext σ; cases σ <;> simp [hf, ht]
      rw [this] at hone; simp at hone
  rcases hexact with ⟨hVf, hVt0⟩ | ⟨hVf0, hVt⟩
  · have hz : oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width j 0
        (Fin.last χ.ω.width) = 0 := by
      by_contra h; exact (hcornerT.mpr h) hVt0
    refine Or.inl ⟨hcornerF.mp hVf, hz, ?_⟩
    subst hVt0
    exact live_cap_flags_of_one_pin_compose hχ hW hHH hI hH hEq hp hph hshort hNH hN α hj hjM
      (fun σ => by cases σ; exact hd₀; exact hd₁) A B hα' (hcornerF.mp hVf) Qf Qt hQf Vf hVf hclf
      hclt hα S₀ hS₀ hS0img hadd2
  · have hz : oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j 0
        (Fin.last χ.ω.width) = 0 := by
      by_contra h; exact (hcornerF.mpr h) hVf0
    refine Or.inr ⟨hz, hcornerT.mp hVt, ?_⟩
    subst hVf0
    exact live_cap_flags_of_one_pin_compose_turned hχ hW hHH hI hH hEq hp hph hshort hNH hN α hj hjM
      (fun σ => by cases σ; exact hd₀; exact hd₁) A B hα' (hcornerT.mp hVt) Qf Qt hQt Vt hVt hclt
      hclf hα S₀ hS₀ hS0img hadd2

end SkewRestorationBash
