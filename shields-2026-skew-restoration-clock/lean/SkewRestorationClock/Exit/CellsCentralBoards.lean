/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.CentralUpperReturn
import SkewRestorationClock.CentralActualR4

/-!
# Constancy of the central boards from square energies

The consecutive central windows of one reading share the series gauge of the whole cap, so the
square-energy criterion applies to the windows themselves.
-/

namespace SkewRestorationClock

open SkewCoframeRigidity.Coframe (CohField)

noncomputable section

/-- If the windows of the normalized whole inverse at consecutive stride positions have zero
total square energy, the complete central boards at those positions are literally equal. -/
theorem central_boards_constant_of_window_energy {d L : ℕ}
    (Bd : ℕ → OrdinaryGapBoard (physicalRawMatrix (d + 1))) (g : (PowerSeries CohField)ˣ)
    (Wn : ℕ → Matrix (Fin (d + 1)) (Fin (d + 1)) CohField)
    (hdiag : ∀ k ≤ L, Wn k = normalizedInverse (capSeriesGauge d g) (Bd k).physicalInverse)
    (hE : ∀ q < d + 1,
      let T := ordinaryStrideShift CohField (d + 1) q
      (∑ k ∈ Finset.range L, tracePair T T (Wn (k + 1) - Wn k) (Wn (k + 1) - Wn k)) = 0) :
    ∀ k ≤ L, (Bd k).rows = (Bd 0).rows ∧ (Bd k).cols = (Bd 0).cols ∧
      (Bd k).physicalInverse = (Bd 0).physicalInverse := by
  apply central_literal_return_of_square_energies Bd g
  intro q hq
  have h := hE q hq
  dsimp only at h ⊢
  rw [← h]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  rw [hdiag k hk'.le, hdiag (k + 1) hk']

end

end SkewRestorationClock
