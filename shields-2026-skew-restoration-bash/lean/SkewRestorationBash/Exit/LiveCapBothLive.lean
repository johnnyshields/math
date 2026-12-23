/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LiveCapOfChartAll
import SkewRestorationBash.Exit.SourceLiveReading

/-!
# `lem:ordinary-live-cap` at a pin where both source readings are live

No asymmetric pair is assumed.  Each live source reading has its own residue
(`source_live_reading_forward`, `source_live_reading_turned`), the two share the series `S₀`, the
heads of the mate then both carry a residue (`head_count_at_pin` with count two), and the two-head
theorem `live_cap_flags_of_pin_compose` applies.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (rowSet colSet)

open Classical in
theorem live_cap_of_chart_both_live {χ : Chart} {N : ℕ} {s : ℤ} {H : Diagram}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s 0)
    (hshort : s < χ.ω.widthZ)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    {k : ℕ} (hk : 0 < k) (hkM : k < span χ.D)
    (hlf : ordinarySourceLiveBit χ.D k = true)
    (hlt : ordinarySourceLiveBit (rotate χ.D) k = true)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1)) :
    ∃ (m₀ m₁ : ℕ) (U₀ : BetaDiagram (m₀ + 1)) (U₁ : BetaDiagram (m₁ + 1)),
      m₁ = m₀ ∧
      (((OneTailActualCap.ofCut H χ.ω.width hd₀).cols.map Fin.valEmbedding = colSet U₀ ∧
        ∃ s ∈ insert χ.ω.width (rowSet U₀),
          s ∉ (OneTailActualCap.ofCut H χ.ω.width hd₀).rows.map Fin.valEmbedding ∧
          (OneTailActualCap.ofCut H χ.ω.width hd₀).rows.map Fin.valEmbedding =
            (insert χ.ω.width (rowSet U₀)).erase s) ∧
      ((OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).cols.map Fin.valEmbedding =
          colSet U₁ ∧
        ∃ s ∈ insert χ.ω.width (rowSet U₁),
          s ∉ (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).rows.map Fin.valEmbedding ∧
          (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).rows.map Fin.valEmbedding =
            (insert χ.ω.width (rowSet U₁)).erase s)) ∧
      (∃ (hU₀ : U₀.Connected) (hU₁ : U₁.Connected),
        IsConnectedSkew (betaRealize U₀ hU₀) ∧ IsConnectedSkew (betaRealize U₁ hU₁) ∧
        span (betaRealize U₀ hU₀) = χ.ω.width ∧ span (betaRealize U₁ hU₁) = χ.ω.width ∧
        cellSchur (betaRealize U₀ hU₀) = cellSchur χ.ω.W ∧
        cellSchur (betaRealize U₁ hU₁) = cellSchur χ.ω.W) ∧
      ∃ (hU₀ : U₀.Connected) (hU₁ : U₁.Connected),
        cellProfile (betaRealize U₁ hU₁) =
          cellProfile (betaRealize U₀.rotation hU₀.rotation) := by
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
  have hinj : Function.Injective (markedCapRawEval χ.ω.width) := marked_cap_raw_eval_injective hw0
  have hinjA : Function.Injective (algebraMap (markedCapLowerField χ.ω.width)
      PhysicalCoframeField) := RingHom.injective _
  obtain ⟨S₀, hS₀, hS0img, Lf, hLf, hLfc⟩ :=
    source_live_reading_forward hχ hW hHH hI hph hNF hk hkM α hα hlf
  obtain ⟨St, hSt, hSti, Lt, hLt, hLtc⟩ :=
    source_live_reading_turned hχ hW hHH hI hph hNF hk hkM α hα hlt
  have hten : coframeTensor χ.ω.width 1 St = coframeTensor χ.ω.width 1 S₀ :=
    coframeTensor_one_eq_of_image_eq hinjA _ hSti hS0img
  rw [hten] at hLtc
  have hZ0 : HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α
      (0 : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) PhysicalCoframeField) 0 :=
    ⟨0, 1, by simp, by simp, by simp⟩
  have hJ : k * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    have hMul := Nat.mul_le_mul_right χ.ω.period.toNat (show k + 1 ≤ span χ.D by omega)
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
  have hpairBand := ordinary_one_tail_original_band_pair hF hH hEq hNF hNH hN hpw hkM
  have hcf : Vf ≠ 0 → oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat
      χ.ω.width k 0 (Fin.last χ.ω.width) ≠ 0 := by
    intro hV hz
    have h0 := liveWindowZeroCornerResidue hω hp hD hI hH hEq hNH hN α hk hkM hd₀ Qf hQf hz
    exact hV (cleared_live_matrix_unique (markedCapRawEval χ.ω.width) hinj α hclf h0)
  have hct : Vt ≠ 0 → oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat
      χ.ω.width k 0 (Fin.last χ.ω.width) ≠ 0 := by
    intro hV hz
    have h0 := liveWindowZeroCornerResidueTurned hω hp hD hI hH hEq hNH hN α hk hkM hd₁ Qt hQt hz
    exact hV (cleared_live_matrix_unique (markedCapRawEval χ.ω.width) hinj α hclt h0)
  have hpair := hpair_of_bands (M := span χ.D)
    (fun σ => oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k)
    (fun σ => oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ) χ.ω.period.toNat
      χ.ω.width k) Qf Qt Lf Lt 0 0 true true hQf hQt hpairBand
    (by rw [if_pos rfl]; exact hLf.symm) (by rw [if_pos rfl]; exact hLt.symm)
  have hcount := head_count_at_pin (markedCapRawEval χ.ω.width) hinj α S₀ hS₀ Lf Lt 0 0 Qf Qt
    hLfc hLtc hZ0 hZ0 true true hpair Vf Vt hclf hclt hformf hformt
  have hsum := hsum_of_bands (markedCapRawEval χ.ω.width) hinj α S₀ Lf Lt 0 0 Qf Qt
    hLfc hLtc hZ0 hZ0 true true hpair Vf Vt hclf hclt
  have hc2 : (Finset.univ.filter fun σ : Bool => (if σ then Vt else Vf) ≠ 0).card = 2 := by
    simpa using hcount
  have hVf : Vf ≠ 0 := by
    intro h0
    have hsub : (Finset.univ.filter fun σ : Bool => (if σ then Vt else Vf) ≠ 0) ⊆ {true} := by
      intro σ hσ
      cases σ
      · simp [h0] at hσ
      · simp
    have := Finset.card_le_card hsub
    rw [hc2] at this
    simp at this
  have hVt : Vt ≠ 0 := by
    intro h0
    have hsub : (Finset.univ.filter fun σ : Bool => (if σ then Vt else Vf) ≠ 0) ⊆ {false} := by
      intro σ hσ
      cases σ
      · simp
      · simp [h0] at hσ
    have := Finset.card_le_card hsub
    rw [hc2] at this
    simp at this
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
  have hadd2 : HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α (Qf + Qt)
      ((-((2 : ℕ) : markedCapLowerField χ.ω.width)) • coframeTensor χ.ω.width 1 S₀) := by
    convert hadd using 4
    convert hc2.symm
  have h2 : (-((2 : ℕ) : markedCapLowerField χ.ω.width)) • coframeTensor χ.ω.width 1 S₀ =
      -(coframeTensor χ.ω.width 1 S₀ + coframeTensor χ.ω.width 1 S₀) := by
    rw [neg_smul, Nat.cast_ofNat, two_smul]
  rw [h2] at hadd2
  exact live_cap_flags_of_pin_compose hχ hW hHH hI hH hEq hp hph hshort hNH hN α hk hkM hd₀ hd₁
    A B hα' (hcf hVf) (hct hVt) Qf Qt hQf hQt Vf Vt hVf hVt hclf hclt hα S₀ hS₀ hS0img hadd2

end SkewRestorationBash
