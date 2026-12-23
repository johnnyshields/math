/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonLiveWindowDichotomy

/-!
# A zero corner gives a zero cleared residue

The cleared residue of a window of the mate at any pin is zero or minus a coframe tensor with unit
constants.  A tensor of that shape has corner entry `-1`, while a zero corner of the window forces
the corner entry of the residue to vanish, so the residue is zero.
-/

open scoped Matrix
open Polynomial

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner

/-- A cleared residue of a window with zero corner has zero corner entry. -/
theorem cleared_corner_zero {w : ℕ} (hw : 0 < w) {α : markedCapLowerField w}
    {Q : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    {V : Matrix (Fin (w + 1)) (Fin (w + 1)) (markedCapLowerField w)}
    (hcl : HasClearedLiveMatrix (markedCapRawEval w) α Q V)
    (hc : (Q.map positiveRawEmbedding) 0 (Fin.last w) = 0) : V 0 (Fin.last w) = 0 := by
  have hinj : Function.Injective (noTailTopEval w) :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw)
  obtain ⟨N, d, hd, hN, hρ⟩ := ordinary_no_tail_cleared_residue_at_original_raw hcl
  have h1 := congrFun (congrFun hN 0) (Fin.last w)
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h1
  have hc' : positiveRawEmbedding (Q 0 (Fin.last w)) = 0 := hc
  rw [hc', mul_zero, mul_zero] at h1
  have h3 : N 0 (Fin.last w) = 0 := hinj (by rw [h1, map_zero])
  have h4 := congrFun (congrFun hρ 0) (Fin.last w)
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, coe_evalRingHom] at h4
  rw [h3, eval_zero] at h4
  rcases mul_eq_zero.mp h4.symm with h | h
  · exact absurd h hd
  · exact h

/-- A residue of the dichotomy with a zero corner entry is zero. -/
theorem residue_zero_of_corner {w : ℕ}
    {V : Matrix (Fin (w + 1)) (Fin (w + 1)) (markedCapLowerField w)}
    (hV : V = 0 ∨ ∃ u v : PowerSeries (markedCapLowerField w),
      PowerSeries.constantCoeff u = 1 ∧ PowerSeries.constantCoeff v = 1 ∧
        V = -coframeTensor w u v)
    (h0 : V 0 (Fin.last w) = 0) : V = 0 := by
  rcases hV with h | ⟨u, v, hu, hv, rfl⟩
  · exact h
  · exfalso
    simp [coframeTensor, Matrix.vecMulVec_apply, coframeColumn, coframeRow, Fin.rev_last, hu,
      hv] at h0

/-- A window of the mate with zero corner has zero cleared residue, forward reading. -/
theorem liveWindowZeroCornerResidue {ω : MarkedInner} {D H : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNH : span H = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (α : markedCapLowerField ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    (hcap : HasPhysicalSquareCutBefore H (ω.width + 1))
    (Q : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
    (hQ : Q.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j)
    (hz : oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) = 0) :
    HasClearedLiveMatrix (markedCapRawEval ω.width) α Q 0 := by
  have hw : 0 < ω.width := by
    have := hω.width_pos
    have h : (0 : ℤ) < (ω.width : ℤ) := by change 0 < ω.widthZ; omega
    exact_mod_cast h
  obtain ⟨V, hcl, hV⟩ := bandResidueDichotomyOneTail hω hp hD hI hH hWhole hNH hN α hj hjM hcap Q hQ
  have h0 := cleared_corner_zero hw hcl (by rw [hQ]; exact hz)
  rw [residue_zero_of_corner hV h0] at hcl
  exact hcl

/-- A window of the mate with zero corner has zero cleared residue, turned reading. -/
theorem liveWindowZeroCornerResidueTurned {ω : MarkedInner} {D H : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNH : span H = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (α : markedCapLowerField ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    (hcap : HasPhysicalSquareCutBefore (rotate H) (ω.width + 1))
    (Q : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
    (hQ : Q.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j)
    (hz : oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j 0
      (Fin.last ω.width) = 0) :
    HasClearedLiveMatrix (markedCapRawEval ω.width) α Q 0 := by
  have hw : 0 < ω.width := by
    have := hω.width_pos
    have h : (0 : ℤ) < (ω.width : ℤ) := by change 0 < ω.widthZ; omega
    exact_mod_cast h
  obtain ⟨V, hcl, hV⟩ := bandResidueDichotomyOneTailTurned hω hp hD hI hH hWhole hNH hN α hj hjM hcap Q hQ
  have h0 := cleared_corner_zero hw hcl (by rw [hQ]; exact hz)
  rw [residue_zero_of_corner hV h0] at hcl
  exact hcl

end SkewRestorationBash
