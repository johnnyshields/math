/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWindowC2
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWindowC2Turned
import SkewRestorationBash.Exit.RibbonOrdinaryAsymPinAssembly
import SkewRestorationBash.Exit.RibbonOrdinaryAsymHeadGlue

/-!
# The head product at a pin with two live heads

When the head's residue is the source tensor `-coframeTensor w 1 S₀`, the export's own factors
agree with it through degree `w` (uniqueness of the cleared residue), which gives the cap multiplier
equal to the anchor output, and the head's export data bundles as `WindowExportData`.
-/

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction

/-- The dichotomy's factors multiply to the source series (forward head). -/
theorem head_c2_hprod {ω : MarkedInner} {D H Wd : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNH : span H = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (α : markedCapLowerField ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    (hcap : HasPhysicalSquareCutBefore H (ω.width + 1))
    (hlive : oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0)
    (Q : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
    (hQ : Q.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j)
    (R : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) (markedCapLowerField ω.width))
    (hR : R ≠ 0)
    (hcl : HasClearedLiveMatrix (markedCapRawEval ω.width) α Q R)
    (hWc : IsConnectedSkew Wd) (hWw : span Wd = ω.width)
    (hα : noTailTopEval ω.width (X - C α) = noTailPanelMonic (cellProfile Wd).2)
    (S₀ : PowerSeries (markedCapLowerField ω.width))
    (hS0 : ∀ i ≤ ω.width, algebraMap (markedCapLowerField ω.width) PhysicalCoframeField
      (PowerSeries.coeff i S₀) = (cellPhysicalCoframe Wd * cellPhysicalCoframe (rotate Wd)).coeff i) 
    (u v : PowerSeries (markedCapLowerField ω.width))
    (hu : PowerSeries.constantCoeff u = 1) (hv : PowerSeries.constantCoeff v = 1)
    (hRuv : R = -coframeTensor ω.width u v) :
    PowerSeries.trunc (ω.width + 1) (u * v) = PowerSeries.trunc (ω.width + 1) S₀ := by
  obtain ⟨m, U, Rs, q, hUc, hspanU, hq0, hprod, hclx, hRs', hLr', hwords⟩ :=
    window_head_c2 hω hp hD hI hH hWhole hNH hN α hj hjM hcap hlive Q hQ R hR hcl hWc hWw hα S₀ hS0
  have hRcc : PowerSeries.constantCoeff Rs = 1 := by
    apply (algebraMap (markedCapLowerField ω.width) PhysicalCoframeField).injective
    have := hRs' 0 (Nat.zero_le _)
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply, physicalCoframe_coeff_zero,
      map_one] using this
  have hgcc := liveCapGaugeResidue_const (OneTailActualCap.ofCut H ω.width hcap) α
  have hRg := constantCoeff_inv_mul hgcc hRcc
  subst hRuv
  exact hprod_of_cleared (markedCapRawEval ω.width) (marked_cap_raw_eval_injective
    (by
      have := hω.width_pos
      have h : (0 : ℤ) < (ω.width : ℤ) := by change 0 < ω.widthZ; omega
      exact_mod_cast h)) α Q _ Rs q u v S₀ hu hv hRg hq0 hcl hclx hprod

/-- The dichotomy's factors multiply to the source series (turned head). -/
theorem head_c2_hprod_turned {ω : MarkedInner} {D H Wd : Diagram} {N : ℕ}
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
    (u v : PowerSeries (markedCapLowerField ω.width))
    (hu : PowerSeries.constantCoeff u = 1) (hv : PowerSeries.constantCoeff v = 1)
    (hRuv : R = -coframeTensor ω.width u v) :
    PowerSeries.trunc (ω.width + 1) (u * v) = PowerSeries.trunc (ω.width + 1) S₀ := by
  obtain ⟨m, U, Rs, q, hUc, hspanU, hq0, hprod, hclx, hRs', hLr', hwords⟩ :=
    window_head_c2_turned hω hp hD hI hH hWhole hNH hN α hj hjM hcap hlive Q hQ R hR hcl hWc hWw hα S₀ hS0
  have hRcc : PowerSeries.constantCoeff Rs = 1 := by
    apply (algebraMap (markedCapLowerField ω.width) PhysicalCoframeField).injective
    have := hRs' 0 (Nat.zero_le _)
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply, physicalCoframe_coeff_zero,
      map_one] using this
  have hgcc := liveCapGaugeResidue_const (OneTailActualCap.ofCut (rotate H) ω.width hcap) α
  have hRg := constantCoeff_inv_mul hgcc hRcc
  subst hRuv
  exact hprod_of_cleared (markedCapRawEval ω.width) (marked_cap_raw_eval_injective
    (by
      have := hω.width_pos
      have h : (0 : ℤ) < (ω.width : ℤ) := by change 0 < ω.widthZ; omega
      exact_mod_cast h)) α Q _ Rs q u v S₀ hu hv hRg hq0 hcl hclx hprod

end SkewRestorationBash
