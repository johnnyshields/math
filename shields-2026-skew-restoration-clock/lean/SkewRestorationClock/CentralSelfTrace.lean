/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.ActualWeakBoard
import SkewRestorationClock.CentralLaurentLift
import SkewRestorationClock.OrdinaryBalancedEnergy

/-!
# Same-index self trace of the actual central boards

The local matrix is the complete weak board selected by the actual cuts.
Its finite-set presentation keeps every common flag, including zero if the
physical window contains that flag. The existing fixed-unit trace argument
then includes offset zero without differentiating `h₀`.
-/

open scoped Matrix

namespace SkewRestorationClock

open SkewCoframeRigidity.Coframe (CohField)

noncomputable section

/-- Reindex the complete retained central board. Both negative inverse laws
are transferred on the actual raw square, not on a padded ambient matrix. -/
def centralGapBoardOfFlags {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {w : ℕ}
    (rows : I ↪ Fin (w + 1)) (cols : J ↪ Fin (w + 1)) (B : Matrix J I CohField)
    (hAB : (physicalRawMatrix (w + 1)).submatrix rows cols * B = 1)
    (hBA : B * (physicalRawMatrix (w + 1)).submatrix rows cols = 1) :
    OrdinaryGapBoard (physicalRawMatrix (w + 1)) :=
  gapBoardOfFlags (physicalRawMatrix (w + 1)) rows cols B hAB hBA

/-- The finite-set presentation preserves the actual padded inverse, not
only its determinant, rank, or strict upper entries. -/
theorem central_gap_board_of_flags_inverse {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {w : ℕ}
    (rows : I ↪ Fin (w + 1)) (cols : J ↪ Fin (w + 1)) (B : Matrix J I CohField)
    (hAB : (physicalRawMatrix (w + 1)).submatrix rows cols * B = 1)
    (hBA : B * (physicalRawMatrix (w + 1)).submatrix rows cols = 1) :
    (centralGapBoardOfFlags rows cols B hAB hBA).physicalInverse =
      embeddedNegativeInverse rows cols B :=
  gap_board_of_flags_inverse (physicalRawMatrix (w + 1)) rows cols B hAB hBA

/-- The central Laurent identity for a paired sum of actual central
weak boards in their own gauges. It uses the existing physical self-trace
lemma, including its fixed-unit proof at offset zero. -/
theorem central_actual_self_trace {w : ℕ}
    (B₁ B₂ F₁ F₂ : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (g₁ g₂ l₁ l₂ : (PowerSeries CohField)ˣ) (q : Fin (w + 1)) :
    let A₁ := normalizedInverse (capSeriesGauge w g₁) B₁.physicalInverse
    let A₂ := normalizedInverse (capSeriesGauge w g₂) B₂.physicalInverse
    let L₁ := normalizedInverse (capSeriesGauge w l₁) F₁.physicalInverse
    let L₂ := normalizedInverse (capSeriesGauge w l₂) F₂.physicalInverse
    let T := ordinaryStrideShift CohField (w + 1) q.val
    A₁ + A₂ = L₁ + L₂ →
      tracePair T T A₁ A₁ + tracePair T T A₂ A₂ =
        tracePair T T L₁ L₁ + tracePair T T L₂ L₂ := by
  intro A₁ A₂ L₁ L₂ T hPair
  have h := balanced_local_reference_self_trace B₁ B₂ F₁ F₂ g₁ g₂ l₁ l₂ q.val
    (Nat.le_of_lt_succ q.isLt) (0 : CohField) hPair
  let T₀ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
    T - (0 : CohField) • ordinaryStrideShift CohField (w + 1) w
  have hT : T₀ = T := by
    dsimp only [T₀]
    rw [zero_smul, sub_zero]
  change tracePair T₀ T₀ A₁ A₁ + tracePair T₀ T₀ A₂ A₂ =
    tracePair T₀ T₀ L₁ L₁ + tracePair T₀ T₀ L₂ L₂ at h
  rw [hT] at h
  exact h

end

end SkewRestorationClock
