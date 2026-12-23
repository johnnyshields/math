/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWindowC2Turned
import SkewRestorationBash.Exit.RibbonOrdinaryAsymPinAssembly
import SkewRestorationBash.Exit.RibbonOrdinaryAsymHeadGlue

/-!
# The export of a live head at a pin with two live heads

When the head's residue is the source tensor `-coframeTensor w 1 S₀`, the export's own factors
agree with it through degree `w` (uniqueness of the cleared residue), which gives the cap multiplier
equal to the anchor output, and the head's export data bundles as `WindowExportData`.
-/

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction

/-- The bundled export of a live head whose residue is the source tensor. -/
theorem window_export_c2_turned {ω : MarkedInner} {D H Wd : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNH : span H = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (α : markedCapLowerField ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    (hcap : HasPhysicalSquareCutBefore (rotate H) (ω.width + 1))
    (hlive : oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0)
    (Q : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
    (hQ : Q.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j)
    (R : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) (markedCapLowerField ω.width))
    (hR : R ≠ 0)
    (hcl : HasClearedLiveMatrix (markedCapRawEval ω.width) α Q R)
    (hWc : IsConnectedSkew Wd) (hWw : span Wd = ω.width)
    (hα : noTailTopEval ω.width (X - C α) = noTailPanelMonic (cellProfile Wd).2)
    (S₀ : PowerSeries (markedCapLowerField ω.width))
    (hS0 : ∀ i ≤ ω.width, algebraMap (markedCapLowerField ω.width) PhysicalCoframeField
      (PowerSeries.coeff i S₀) = (cellPhysicalCoframe Wd * cellPhysicalCoframe (rotate Wd)).coeff i) 
    (hS : PowerSeries.constantCoeff S₀ = 1)
    (hRS : R = -coframeTensor ω.width 1 S₀) :
    ∃ (m : ℕ) (U : SkewCofactorIndependence.BetaDiagram (m + 1))
      (h : WindowExportData ω.width
        (liveCapGaugeResidue α (OneTailActualCap.ofCut (rotate H) ω.width hcap).lowerInverse
          (OneTailActualCap.ofCut (rotate H) ω.width hcap).no_zero : PowerSeries (markedCapLowerField ω.width))
        S₀ m U),
      ∀ k : ℕ, k ≤ ω.width →
        Xw (rotate H) ((j * ω.period.toNat + k : ℕ) : ℤ) = Xw (betaRealize U h.connected) k ∧
        Yw (rotate H) ((j * ω.period.toNat + k : ℕ) : ℤ) = Yw (betaRealize U h.connected) k := by
  obtain ⟨m, U, Rs, q, hUc, hspanU, hq0, hprod, hclx, hRs', hLr', hwords⟩ :=
    window_head_c2_turned hω hp hD hI hH hWhole hNH hN α hj hjM hcap hlive Q hQ R hR hcl hWc hWw hα S₀ hS0
  have hw : 0 < ω.width := by
    have := hω.width_pos
    have h : (0 : ℤ) < (ω.width : ℤ) := by change 0 < ω.widthZ; omega
    exact_mod_cast h
  subst hRS
  set A := OneTailActualCap.ofCut (rotate H) ω.width hcap with hA
  set g := liveCapGaugeResidue α A.lowerInverse A.no_zero with hgdef
  have hRcc : PowerSeries.constantCoeff Rs = 1 := by
    apply (algebraMap (markedCapLowerField ω.width) PhysicalCoframeField).injective
    have := hRs' 0 (Nat.zero_le _)
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply, physicalCoframe_coeff_zero,
      map_one] using this
  have hgcc : PowerSeries.constantCoeff (g : PowerSeries (markedCapLowerField ω.width)) = 1 :=
    liveCapGaugeResidue_const A α
  have hRg : PowerSeries.constantCoeff ((↑g⁻¹ : PowerSeries (markedCapLowerField ω.width)) * Rs)
      = 1 := constantCoeff_inv_mul hgcc hRcc
  have hu := cleared_live_matrix_unique (markedCapRawEval ω.width)
    (marked_cap_raw_eval_injective hw) α hcl hclx
  have h1' : PowerSeries.constantCoeff (1 : PowerSeries (markedCapLowerField ω.width)) = 1 := by
    simp
  obtain ⟨hT1, -⟩ := trunc_factors_of_normalized_coframe_tensor_eq ω.width h1' hS hRg hq0
    (neg_injective hu)
  have hgR : PowerSeries.trunc (ω.width + 1) (g : PowerSeries (markedCapLowerField ω.width)) =
      PowerSeries.trunc (ω.width + 1) Rs := by
    have e : (g : PowerSeries (markedCapLowerField ω.width)) *
        ((↑g⁻¹ : PowerSeries (markedCapLowerField ω.width)) * Rs) = Rs := by
      rw [← mul_assoc, Units.mul_inv, one_mul]
    have e1 := PowerSeries.trunc_trunc_mul_trunc (n := ω.width + 1)
      (g : PowerSeries (markedCapLowerField ω.width))
      ((↑g⁻¹ : PowerSeries (markedCapLowerField ω.width)) * Rs)
    have e2 := PowerSeries.trunc_trunc_mul_trunc (n := ω.width + 1)
      (g : PowerSeries (markedCapLowerField ω.width)) (1 : PowerSeries (markedCapLowerField ω.width))
    rw [← hT1] at e1
    rw [e] at e1
    rw [e2, mul_one] at e1
    exact e1
  exact ⟨m, U, ⟨hspanU, hUc, Rs, q * (↑g⁻¹ : PowerSeries (markedCapLowerField ω.width)),
    hRs', hLr', hgR, hprod⟩, hwords⟩

end SkewRestorationBash
