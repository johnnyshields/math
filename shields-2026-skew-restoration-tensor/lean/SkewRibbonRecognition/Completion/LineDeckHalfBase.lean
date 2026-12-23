-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineDeckHalfBase.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineDeckHalfBase.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineDeckHalfBase.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineDeckSelf

/-!
# The baseline identity of a half-turn pair on the same finer chart

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, `ph:ordinary-baseline`:
"Since `V' = V*`, [...] subtract the second coarse contribution and reindex it by
`(j,k) ↦ (M-k, M-j)`, keeping the same finer chart, returned coefficients, and moving row
record `T`."  When the second coarse factor is a translate of the half-turn of the first, the
adjugate array of the half-turn of the pair is minus that of the pair, so the second orientation
follows from the first, with no rotated finer and no `RotSameData`.

* `absAdj_rotate_V'`, `absAdj_rotate_V`: the half-turn profiles of the two factors swap.
* `landing_baseline_J_of_halfTurn`: `ph:ordinary-baseline` for a half-turn pair.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints

variable {L : LandingData}

theorem absAdj_rotate_V' (h : HalfTurnPair L) (j k : ℤ) :
    absAdj (cellProfile L.V').2.rotate j k = absAdj (cellProfile L.V).2 j k := by
  obtain ⟨t, ht⟩ := h
  rw [← absAdj_cellProfile_rotate L.connV', ht, rotate_translate_eq, SkewGluing.rotate_rotate,
    cellProfile_translate L.connV]

theorem absAdj_rotate_V (h : HalfTurnPair L) (j k : ℤ) :
    absAdj (cellProfile L.V).2.rotate j k = absAdj (cellProfile L.V').2 j k := by
  obtain ⟨t, ht⟩ := h
  rw [← absAdj_cellProfile_rotate L.connV, ht,
    cellProfile_translate (isConnectedSkew_rotate L.connV)]

/-- **`ph:ordinary-baseline` for a half-turn pair**, on the same finer chart. -/
theorem landing_baseline_J_of_halfTurn {s t r v : ℕ} {k' : ℕ} {B₀ C₀ : Fin k' → ℕ}
    {Q β τ : ℕ} (H : BaselineHyp L s t r v B₀ C₀ Q β τ) (h : HalfTurnPair L) (hτ : τ ≤ 1) :
    BaselineJ (landingArray L s) (landingR L) (landingRecord L s t r B₀ C₀ β) L.M τ := by
  have E1 := fullBaseline_orientation L (landing_full_baseline_range L H)
  have hs : (cellProfile L.V).2.schur = (cellProfile L.V').2.schur := by
    have := L.schur_eq
    rwa [cellSchur_of_isConnectedSkew L.connV, cellSchur_of_isConnectedSkew L.connV'] at this
  have E1r : orientationSum
      (fun j k : ℕ => evalOne (landingEv L s) (absAdj (cellProfile L.V).2.rotate (j : ℤ) k -
        absAdj (cellProfile L.V').2.rotate (j : ℤ) k))
      (landingR L) (landingRecord L s t r B₀ C₀ β) L.M τ false = 0 := by
    have : (fun j k : ℕ => evalOne (landingEv L s) (absAdj (cellProfile L.V).2.rotate (j : ℤ) k -
        absAdj (cellProfile L.V').2.rotate (j : ℤ) k)) = fun j k => -landingArray L s j k := by
      funext j k
      rw [absAdj_rotate_V h, absAdj_rotate_V' h]
      unfold landingArray
      rw [← map_neg, neg_sub]
    rw [this]
    have h0 : orientationSum (fun j k => -landingArray L s j k) (landingR L)
        (landingRecord L s t r B₀ C₀ β) L.M τ false =
        -orientationSum (landingArray L s) (landingR L) (landingRecord L s t r B₀ C₀ β) L.M τ
          false := by
      unfold orientationSum
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [neg_mul]
    rw [h0, E1, neg_zero]
  exact baselineJ_of_rotation (cellProfile L.V).2 (cellProfile L.V').2 hs L.M τ hτ
    (span_profile_xi L) (span_profile_xi' L) (evalOne (landingEv L s)) (landingR L)
    (landingRecord L s t r B₀ C₀ β) (fun ℓ hℓ => evalOne_coherentLetter_landing L s ℓ hℓ) E1 E1r

end SkewRibbonRecognition.Comparison
