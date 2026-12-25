/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.PhaseCoords.SortTransport
import SkewExistenceAyb.Grids.StripIdentification

/-!
# The hypotheses of the same-horizon sort are satisfiable

The smallest instance: a row of span three, `p = 3`, the slots `1` and `2`, which are already
sorted.
-/

namespace SkewExistenceAyb.PhaseCoords

open PowerSeries SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Grids

theorem sort_coequal_witness : ∃ R : Diagram, ∃ hR : IsConnectedSkew R, span R = 3 ∧
    cellSchur R = cellSchur R ∧ ∀ j ≤ 3, ¬3 ∣ j → coeff j (ratio hR hR) = 0 := by
  obtain ⟨R, hR, sR, bits⟩ := exists_row (n := 3) (by omega)
  have z : ∀ k, k = 1 ∨ k = 2 → bit R .Y k = 0 := by
    intro k hk
    have := (bits k (by omega)).2
    rw [ite_eq_right (show k ≠ 0 by omega)] at this
    simpa [bit, SkewRestorationClock.Words.support] using this
  have one : ratio hR hR = 1 := by
    rw [ratio, PowerSeries.mul_inv_cancel _ (by
      rw [constantCoeff_mk, uA_zero]
      exact one_ne_zero)]
  have sorted : ∀ k ≤ 3, bit R .Y k =
      if k < 3 ∧ k % 3 = 1 then min (bit R .Y k) (bit R .Y (k / 3 * 3 + 2))
      else if k < 3 ∧ k % 3 = 2 then max (bit R .Y (k / 3 * 3 + 1)) (bit R .Y k)
      else bit R .Y k := by
    intro k hk
    split_ifs with h1 h2
    · have e : k = 1 := by omega
      subst e
      rw [z 1 (.inl rfl), show 1 / 3 * 3 + 2 = 2 from rfl, z 2 (.inr rfl), min_self]
    · have e : k = 2 := by omega
      subst e
      rw [z 2 (.inr rfl), show 2 / 3 * 3 + 1 = 1 from rfl, z 1 (.inl rfl), max_self]
    · rfl
  have h := sort_coequal hR hR hR hR rfl (N := 3) (p := 3) (r₁ := 1) (r₂ := 2) sR sR sR
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun t => by omega)
    (fun j _ hj => by
      rw [one, coeff_one, ite_eq_right fun c => hj (by rw [c]; exact dvd_zero 3)])
    (fun _ _ => rfl) (fun _ _ => rfl) sorted sorted
  exact ⟨R, hR, sR, h⟩

end SkewExistenceAyb.PhaseCoords
