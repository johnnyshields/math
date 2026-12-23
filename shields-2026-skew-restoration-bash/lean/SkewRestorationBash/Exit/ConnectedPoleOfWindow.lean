/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonLiveWindowMatchingCleared
import SkewRestorationBash.OrdinaryConnectedHeadResidues

/-!
# A connected marked pole from a live window (`lem:ordinary-live-cap`)

The window theorem returns a connected beta diagram `U`, a right series `Rs` with the coefficients
of `physicalCoframe U`, an input series `q`, the reflected-coframe clause for `q · g⁻¹`, and the
cleared residue `−coframeTensor w (g⁻¹ Rs) q`.  These are the fields of `ConnectedMarkedPole`
with `left := q · g⁻¹`.
-/

open scoped Matrix

namespace SkewRestorationBash

open Polynomial SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)

/-- **The pole from window data.** -/
noncomputable def connectedMarkedPoleOfWindowData {w m : ℕ} (U : BetaDiagram (m + 1))
    (hUc : U.Connected) (hnorm : U.col (Fin.last m) = 0)
    (hspan : SkewCoframeRigidity.Coframe.span U = w)
    (g : (PowerSeries (markedCapLowerField w))ˣ) (α : markedCapLowerField w)
    (A : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
    (Rs q : PowerSeries (markedCapLowerField w))
    (hR : ∀ i : Fin (w + 1), algebraMap (markedCapLowerField w) PhysicalCoframeField
      (PowerSeries.coeff i.val Rs) = (physicalCoframe U).coeff i.val)
    (hL : ∀ k : Fin (w + 1), algebraMap (markedCapLowerField w) PhysicalCoframeField
      (PowerSeries.coeff k.val (q * (↑g⁻¹ : PowerSeries (markedCapLowerField w)))) =
        (physicalCoframe U.rotation).coeff k.val)
    (hres : HasClearedLiveMatrix (markedCapRawEval w) α A
      (-coframeTensor w ((↑g⁻¹ : PowerSeries (markedCapLowerField w)) * Rs) q)) :
    ConnectedMarkedPole U g α A where
  connected := hUc
  normalized := hnorm
  width := hspan
  right := Rs
  left := q * (↑g⁻¹ : PowerSeries (markedCapLowerField w))
  right_coeff := hR
  left_coeff := hL
  residue := by
    have : q * (↑g⁻¹ : PowerSeries (markedCapLowerField w)) * (g : PowerSeries _) = q := by
      rw [mul_assoc, Units.inv_mul, mul_one]
    rw [this]
    exact hres

open SkewGluing in
/-- **The connected marked pole of a live window, forward reading.**  The window head `Q` is the
residue of a connected marked pole on the beta diagram `U` of its window flags, with the cap
gauge of the mate's actual cap. -/
theorem connectedMarkedPole_of_window {ω : MarkedInner} {D H : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNH : span H = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (α : markedCapLowerField ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    (hcap : HasPhysicalSquareCutBefore H (ω.width + 1))
    (hlive : oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0)
    (Q Z F : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
    (hQ : Q.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j)
    (hpair : F = Q + Z) (hZ : HasClearedLiveMatrix (markedCapRawEval ω.width) α Z 0)
    (S : PowerSeries (markedCapLowerField ω.width)) (hS : PowerSeries.constantCoeff S = 1)
    (hF' : HasClearedLiveMatrix (markedCapRawEval ω.width) α F (-coframeTensor ω.width 1 S)) :
    ∃ (m : ℕ) (U : BetaDiagram (m + 1)),
      Nonempty (ConnectedMarkedPole (w := ω.width) U
        (liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
          (OneTailActualCap.ofCut H ω.width hcap).no_zero) α Q) := by
  obtain ⟨m, U, Rs, q, hR, hq, -, -, hL, hres, hUc, s, r, c, V, top, bot, σ, -, -, -, hcb, hrt, -,
    hσt, hσb, hUr, hUc', -, -⟩ :=
    matching_occurrence_coframes_of_window_cleared hω hp hD hI hH hWhole hNH hN α hj hjM hcap hlive
      Q Z F hQ hpair hZ S hS hF'
  have hnorm : U.col (Fin.last m) = 0 := by
    rw [hUc' (Fin.last m), Fin.rev_last, hσb, hcb]; rfl
  have hrow : U.row 0 = (ω.width : ℤ) := by
    rw [hUr 0, Fin.rev_zero, hσt, hrt]; rfl
  have hspan : SkewCoframeRigidity.Coframe.span U = ω.width := by
    unfold SkewCoframeRigidity.Coframe.span SkewCofactorIndependence.BetaDiagram.largestLabel
    rw [hrow, hnorm]; simp
  exact ⟨m, U, ⟨connectedMarkedPoleOfWindowData U hUc hnorm hspan _ α Q Rs q hR hL hres⟩⟩

open SkewGluing in
/-- **The connected marked pole of a live window, turned reading.**  The window head `Q` is the
residue of a connected marked pole on the beta diagram `U` of its window flags, with the cap
gauge of the mate's actual cap. -/
theorem connectedMarkedPole_of_window_turned {ω : MarkedInner} {D H : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNH : span H = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (α : markedCapLowerField ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    (hcap : HasPhysicalSquareCutBefore (rotate H) (ω.width + 1))
    (hlive : oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0)
    (Q Z F : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
    (hQ : Q.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j)
    (hpair : F = Q + Z) (hZ : HasClearedLiveMatrix (markedCapRawEval ω.width) α Z 0)
    (S : PowerSeries (markedCapLowerField ω.width)) (hS : PowerSeries.constantCoeff S = 1)
    (hF' : HasClearedLiveMatrix (markedCapRawEval ω.width) α F (-coframeTensor ω.width 1 S)) :
    ∃ (m : ℕ) (U : BetaDiagram (m + 1)),
      Nonempty (ConnectedMarkedPole (w := ω.width) U
        (liveCapGaugeResidue α (OneTailActualCap.ofCut (rotate H) ω.width hcap).lowerInverse
          (OneTailActualCap.ofCut (rotate H) ω.width hcap).no_zero) α Q) := by
  obtain ⟨m, U, Rs, q, hR, hq, -, -, hL, hres, hUc, s, r, c, V, top, bot, σ, -, -, -, hcb, hrt, -,
    hσt, hσb, hUr, hUc', -, -⟩ :=
    matching_occurrence_coframes_of_window_cleared_turned hω hp hD hI hH hWhole hNH hN α hj hjM hcap hlive
      Q Z F hQ hpair hZ S hS hF'
  have hnorm : U.col (Fin.last m) = 0 := by
    rw [hUc' (Fin.last m), Fin.rev_last, hσb, hcb]; rfl
  have hrow : U.row 0 = (ω.width : ℤ) := by
    rw [hUr 0, Fin.rev_zero, hσt, hrt]; rfl
  have hspan : SkewCoframeRigidity.Coframe.span U = ω.width := by
    unfold SkewCoframeRigidity.Coframe.span SkewCofactorIndependence.BetaDiagram.largestLabel
    rw [hrow, hnorm]; simp
  exact ⟨m, U, ⟨connectedMarkedPoleOfWindowData U hUc hnorm hspan _ α Q Rs q hR hL hres⟩⟩


/-- **The paired product of a window diagram.**  If the right series and the reflected series of a
window head have the coefficients of the two coframes of `U` and their product is `S` through
degree `w`, then the paired cap product of `U` is `S` through degree `w`, in the physical field. -/
theorem window_paired_product {w m : ℕ} (U : BetaDiagram (m + 1))
    (Rs L S : PowerSeries (markedCapLowerField w))
    (hR : ∀ i : Fin (w + 1), algebraMap (markedCapLowerField w) PhysicalCoframeField
      (PowerSeries.coeff i.val Rs) = (physicalCoframe U).coeff i.val)
    (hL : ∀ i : Fin (w + 1), algebraMap (markedCapLowerField w) PhysicalCoframeField
      (PowerSeries.coeff i.val L) = (physicalCoframe U.rotation).coeff i.val)
    (hprod : PowerSeries.trunc (w + 1) (Rs * L) = PowerSeries.trunc (w + 1) S) (k : ℕ)
    (hk : k ≤ w) :
    algebraMap (markedCapLowerField w) PhysicalCoframeField (PowerSeries.coeff k S) =
      (physicalCoframe U * physicalCoframe U.rotation).coeff k := by
  have h1 : PowerSeries.coeff k S = PowerSeries.coeff k (Rs * L) := by
    have := congrArg (fun p : Polynomial (markedCapLowerField w) => p.coeff k) hprod
    simpa [PowerSeries.coeff_trunc, show k < w + 1 by omega] using this.symm
  rw [h1, PowerSeries.coeff_mul, Polynomial.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [map_mul, hR ⟨ij.1, by omega⟩, hL ⟨ij.2, by omega⟩]

end SkewRestorationBash
