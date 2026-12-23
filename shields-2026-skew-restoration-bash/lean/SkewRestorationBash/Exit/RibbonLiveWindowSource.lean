/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonLiveWindowCleared

/-!
# The source tensor residue of a live window

At a live window of the mate, the marked energy decomposition of the window reads as a regular
part plus a simple pole at the selected root whose coefficient is the source tensor.  Hence the
cleared live residue of the window is \(-\) the coframe tensor of the product of the two source
series, and that product has constant coefficient one.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction MarkedInner

local notation "Kphys" => PhysicalCoframeField

/-- The cleared live residue of a live window is the source tensor. -/
theorem liveWindowSourceCleared {ω : MarkedInner} {D H : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases ω.widthZ 0) (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅)
    (hD₂ : 2 ≤ D.card)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNF : span (ω.compose D) = N + 1) (hNH : span H = N + 1)
    (hN : N + 1 = span D * ω.period.toNat + ω.width)
    {α : markedCapLowerField ω.width} {g : (PowerSeries (markedCapLowerField ω.width))ˣ}
    {A : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) Kphys}
    (P : ConnectedMarkedPole (profileBetaDiagram (cellProfile ω.W).2) g α A)
    (hα : noTailTopEval ω.width (X - C α) = noTailPanelMonic (cellProfile ω.W).2)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    (hlive : oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0)
    (Q : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
    (hQ : Q.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j) :
    PowerSeries.constantCoeff (P.right * P.left) = 1 ∧
    HasClearedLiveMatrix (markedCapRawEval ω.width) α Q
      (-coframeTensor ω.width 1 (P.right * P.left)) := by
  have hw0 : 0 < ω.width := by
    have := hω.width_pos
    have h : (0 : ℤ) < (ω.width : ℤ) := by change 0 < ω.widthZ; omega
    exact_mod_cast h
  obtain ⟨B, hQe, hr0, hlc, hup⟩ := ordinary_no_tail_original_marked_energy hω ha hp hph hD hI hD₂
    hH hWhole hNF hNH hN P hα
  have hne : ¬ (j = 0 ∨ oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) = 0) := not_or.mpr ⟨by omega, hlive⟩
  have hEj := hQe false ⟨j, hjM⟩
  dsimp only at hEj
  rw [if_neg hne] at hEj
  have het : (noTailTopEval ω.width).comp (Polynomial.C :
      markedCapLowerField ω.width →+* (markedCapLowerField ω.width)[X]) =
      noTailLowerEmbedding ω.width := by
    ext x
    change positiveRawEmbedding (markedCapRawEval ω.width (Polynomial.C x)) =
      positiveRawEmbedding ((algebraMap (markedCapLowerField ω.width) PhysicalCoframeField) x)
    exact congrArg positiveRawEmbedding (Polynomial.aeval_C (physicalCoframeLetters ω.width) x)
  have hinj : Function.Injective (noTailTopEval ω.width) :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw0)
  have hχ : noTailTopEval ω.width (X - C α) ≠ 0 := by
    intro h0
    exact Polynomial.X_sub_C_ne_zero α (hinj (by rw [h0, map_zero]))
  have hR : PowerSeries.constantCoeff P.right = 1 := by
    apply (algebraMap (markedCapLowerField ω.width) Kphys).injective
    simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      physicalCoframe_coeff_zero, map_one] using P.right_coeff 0
  have hL : PowerSeries.constantCoeff P.left = 1 := by
    apply (algebraMap (markedCapLowerField ω.width) Kphys).injective
    simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      physicalCoframe_coeff_zero, map_one] using P.left_coeff 0
  refine ⟨by rw [map_mul, hR, hL, one_mul], ?_⟩
  have hcl := hasClearedLiveMatrix_of_pole_split (noTailTopEval ω.width) α hχ
    (B false ⟨j, hjM⟩) (coframeTensor ω.width 1 (P.right * P.left)) (-1)
    (oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j) (by
      rw [hEj, het]
      simp only [map_neg, map_one, mul_neg, mul_one, neg_smul, sub_eq_add_neg])
  rw [neg_one_smul] at hcl
  refine hasClearedLiveMatrix_of_positive α Q _ ?_
  rw [hQ]
  exact hcl

end SkewRestorationBash
