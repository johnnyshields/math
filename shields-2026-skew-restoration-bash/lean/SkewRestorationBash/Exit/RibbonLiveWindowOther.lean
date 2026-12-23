/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonLiveWindowSource

/-!
# The zero residue of a window without a live corner

In either reading, a window of the mate whose extreme entry vanishes (or the window at \(j=0\))
has no pole in the marked energy decomposition, so its cleared live residue is zero.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction MarkedInner

local notation "Kphys" => PhysicalCoframeField

/-- A window of the mate in either reading without a live corner has zero cleared residue. -/
theorem liveWindowOtherZero {ω : MarkedInner} {D H : Diagram} {N : ℕ}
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
    {j : ℕ} (hjM : j < span D)
    (σ : Bool)
    (hzero : oneTailBand (oneTailOriginalRead H hH hNH σ) ω.period.toNat ω.width j 0
      (Fin.last ω.width) = 0)
    (Q : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
    (hQ : Q.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH σ) ω.period.toNat ω.width j) :
    HasClearedLiveMatrix (markedCapRawEval ω.width) α Q 0 := by
  have hw0 : 0 < ω.width := by
    have := hω.width_pos
    have h : (0 : ℤ) < (ω.width : ℤ) := by change 0 < ω.widthZ; omega
    exact_mod_cast h
  obtain ⟨B, hQe, hr0, hlc, hup⟩ := ordinary_no_tail_original_marked_energy hω ha hp hph hD hI hD₂
    hH hWhole hNF hNH hN P hα
  have hEj := hQe σ ⟨j, hjM⟩
  dsimp only at hEj
  rw [if_pos (Or.inr hzero)] at hEj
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
  have hcl := hasClearedLiveMatrix_of_pole_split (noTailTopEval ω.width) α hχ
    (B σ ⟨j, hjM⟩) 0 0
    (oneTailBand (oneTailOriginalRead H hH hNH σ) ω.period.toNat ω.width j) (by
      rw [hEj, het]
      simp)
  rw [smul_zero] at hcl
  refine hasClearedLiveMatrix_of_positive α Q _ ?_
  rw [hQ]
  exact hcl

end SkewRestorationBash
