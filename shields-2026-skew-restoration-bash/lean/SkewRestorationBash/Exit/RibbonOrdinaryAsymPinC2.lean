/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymHeadC2Prod
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWindowC2Export
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWindowC2ExportTurned

/-!
# The exports of the two heads at a pin

At a pin, with the residues of the two readings each zero or of matching form, summing to `-c`
times the source tensor, with `c` of them nonzero, every nonzero head has the source tensor as its
residue and bundles as `WindowExportData`.
-/

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction

/-- The negative tensor of two normalized series is nonzero. -/
theorem neg_coframeTensor_ne_zero {L : Type*} [Field L] {w : ℕ} {u v : PowerSeries L}
    (hu : PowerSeries.constantCoeff u = 1) (hv : PowerSeries.constantCoeff v = 1) :
    -coframeTensor w u v ≠ 0 := by
  intro h0
  have := congrFun (congrFun h0 0) (Fin.last w)
  simp [coframeTensor, Matrix.vecMulVec_apply, coframeColumn, coframeRow, Fin.rev_last, hu, hv] at this

open Classical in
/-- The exports of the nonzero heads at a pin, forward and turned. -/
theorem pin_head_exports {ω : MarkedInner} {D H Wd : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNH : span H = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (α : markedCapLowerField ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    (hcapF : HasPhysicalSquareCutBefore H (ω.width + 1))
    (hcapT : HasPhysicalSquareCutBefore (rotate H) (ω.width + 1))
    (Qf Qt : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
    (hQf : Qf.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j)
    (hQt : Qt.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j)
    (Vf Vt : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) (markedCapLowerField ω.width))
    (hclf : HasClearedLiveMatrix (markedCapRawEval ω.width) α Qf Vf)
    (hclt : HasClearedLiveMatrix (markedCapRawEval ω.width) α Qt Vt)
    (hformf : Vf = 0 ∨ ∃ u v : PowerSeries (markedCapLowerField ω.width),
      PowerSeries.constantCoeff u = 1 ∧ PowerSeries.constantCoeff v = 1 ∧
        Vf = -coframeTensor ω.width u v)
    (hformt : Vt = 0 ∨ ∃ u v : PowerSeries (markedCapLowerField ω.width),
      PowerSeries.constantCoeff u = 1 ∧ PowerSeries.constantCoeff v = 1 ∧
        Vt = -coframeTensor ω.width u v)
    (hcf : Vf ≠ 0 → oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0)
    (hct : Vt ≠ 0 → oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0)
    (hWc : IsConnectedSkew Wd) (hWw : span Wd = ω.width)
    (hα : noTailTopEval ω.width (X - C α) = noTailPanelMonic (cellProfile Wd).2)
    (S₀ : PowerSeries (markedCapLowerField ω.width))
    (hS : PowerSeries.constantCoeff S₀ = 1)
    (hS0 : ∀ i ≤ ω.width, algebraMap (markedCapLowerField ω.width) PhysicalCoframeField
      (PowerSeries.coeff i S₀) = (cellPhysicalCoframe Wd * cellPhysicalCoframe (rotate Wd)).coeff i)
    (c : ℕ)
    (hsum : Vf + Vt = (-(c : markedCapLowerField ω.width)) • coframeTensor ω.width 1 S₀)
    (hcount : (Finset.univ.filter fun σ : Bool => (if σ then Vt else Vf) ≠ 0).card = c) :
    (Vf ≠ 0 → ∃ (m : ℕ) (U : SkewCofactorIndependence.BetaDiagram (m + 1))
      (h : WindowExportData ω.width
        (liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcapF).lowerInverse
          (OneTailActualCap.ofCut H ω.width hcapF).no_zero :
            PowerSeries (markedCapLowerField ω.width)) S₀ m U),
      ∀ k : ℕ, k ≤ ω.width →
        Xw H ((j * ω.period.toNat + k : ℕ) : ℤ) = Xw (betaRealize U h.connected) k ∧
        Yw H ((j * ω.period.toNat + k : ℕ) : ℤ) = Yw (betaRealize U h.connected) k) ∧
    (Vt ≠ 0 → ∃ (m : ℕ) (U : SkewCofactorIndependence.BetaDiagram (m + 1))
      (h : WindowExportData ω.width
        (liveCapGaugeResidue α (OneTailActualCap.ofCut (rotate H) ω.width hcapT).lowerInverse
          (OneTailActualCap.ofCut (rotate H) ω.width hcapT).no_zero :
            PowerSeries (markedCapLowerField ω.width)) S₀ m U),
      ∀ k : ℕ, k ≤ ω.width →
        Xw (rotate H) ((j * ω.period.toNat + k : ℕ) : ℤ) = Xw (betaRealize U h.connected) k ∧
        Yw (rotate H) ((j * ω.period.toNat + k : ℕ) : ℤ) = Yw (betaRealize U h.connected) k) := by
  classical
  have hform' : ∀ σ : Bool, (if σ then Vt else Vf) = 0 ∨ ∃ u v : PowerSeries (markedCapLowerField ω.width),
      PowerSeries.constantCoeff u = 1 ∧ PowerSeries.constantCoeff v = 1 ∧
        (if σ then Vt else Vf) = -coframeTensor ω.width u v := by
    intro σ
    cases σ
    · exact hformf
    · exact hformt
  have hsum' : (if false then Vt else Vf) + (if true then Vt else Vf) =
      (-(c : markedCapLowerField ω.width)) • coframeTensor ω.width 1 S₀ := hsum
  have hnorm := head_residues_normalized (fun σ => if σ then Vt else Vf) S₀ hS c hform' hsum'
    (by convert hcount using 3)
    (by
      intro σ u v hu hv hV
      have hne : (if σ then Vt else Vf) ≠ 0 := by
        rw [hV]; exact neg_coframeTensor_ne_zero hu hv
      cases σ
      · simp only [Bool.false_eq_true, ite_false] at hne hV
        exact head_c2_hprod hω hp hD hI hH hWhole hNH hN α hj hjM hcapF (hcf hne) Qf hQf Vf hne
          hclf hWc hWw hα S₀ hS0 u v hu hv hV
      · simp only [ite_true] at hne hV
        exact head_c2_hprod_turned hω hp hD hI hH hWhole hNH hN α hj hjM hcapT (hct hne) Qt hQt
          Vt hne hclt hWc hWw hα S₀ hS0 u v hu hv hV)
  refine ⟨fun hf => ?_, fun ht => ?_⟩
  · have := hnorm false (by simpa using hf)
    simp only [Bool.false_eq_true, ite_false] at this
    obtain ⟨m, U, h, hw⟩ := window_export_c2 hω hp hD hI hH hWhole hNH hN α hj hjM hcapF (hcf hf)
      Qf hQf Vf hf hclf hWc hWw hα S₀ hS0 hS this
    exact ⟨m, U, h, hw⟩
  · have := hnorm true (by simpa using ht)
    simp only [ite_true] at this
    obtain ⟨m, U, h, hw⟩ := window_export_c2_turned hω hp hD hI hH hWhole hNH hN α hj hjM hcapT
      (hct ht) Qt hQt Vt ht hclt hWc hWw hα S₀ hS0 hS this
    exact ⟨m, U, h, hw⟩

end SkewRestorationBash
