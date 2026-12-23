/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailTerminalFirstRow


/-!
# The first-row corner of a frame turn

If the last column of \(W\) vanishes above row \(c\), the frame turn of \(W\) has, at row \(0\)
and column \(w-c\), the entry \(W_{c,w}\): the Toeplitz conjugates have constant coefficient one,
so only the corner term survives.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

variable {w : ℕ}

/-- **The first-row corner of the frame turn.** -/
theorem frame_turn_first_row_corner (g h : (PowerSeries CohField)ˣ)
    (hg0 : PowerSeries.coeff 0 (g : PowerSeries CohField) = 1)
    (hh0 : PowerSeries.coeff 0 (h : PowerSeries CohField) = 1)
    (W : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (c : ℕ)
    (hc : ∀ a : Fin (w + 1), a.val < c → W a (Fin.last w) = 0)
    (j a : Fin (w + 1)) (hj : j.val = w - c) (ha : a.val = c) :
    ordinaryCapFrameTurn g h W 0 j = W a (Fin.last w) := by
  have hsu : (↑((h * g)⁻¹) : PowerSeries CohField) * ↑(h * g) = 1 := Units.inv_mul (h * g)
  have hu0 : PowerSeries.coeff 0 (↑(h * g) : PowerSeries CohField) = 1 := by
    have : (↑(h * g) : PowerSeries CohField) = ↑h * ↑g := by simp
    rw [this, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hg0, hh0]
    simp
  have hs0 : PowerSeries.coeff 0 (↑((h * g)⁻¹) : PowerSeries CohField) = 1 := by
    have := congrArg (PowerSeries.coeff 0) hsu
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      hu0] at this
    simpa using this
  unfold ordinaryCapFrameTurn
  have hinner : ∀ m : Fin (w + 1),
      (powerSeriesToeplitz w (↑((h * g)⁻¹) : PowerSeries CohField) * ordinaryCapTurn W) 0 m =
        W m.rev (Fin.last w) := by
    intro m
    simp only [Matrix.mul_apply]
    rw [Finset.sum_eq_single 0]
    · rw [power_series_toeplitz_apply, if_pos le_rfl]
      have e : ordinaryCapTurn W 0 m = W m.rev (Fin.last w) := by
        simp [ordinaryCapTurn, Fin.rev_zero]
      rw [e]
      have : (0 : Fin (w + 1)).val - (0 : Fin (w + 1)).val = 0 := rfl
      simp only [this, hs0, one_mul]
    · intro k _ hk
      rw [power_series_toeplitz_apply, ite_eq_right_iff.mpr, zero_mul]
      intro hk0
      exfalso
      have h00 : (0 : Fin (w + 1)).val = 0 := rfl
      rw [h00] at hk0
      exact hk (Fin.ext (by omega))
    · simp
  simp only [Matrix.mul_apply]
  rw [Finset.sum_eq_single j]
  · have := hinner j
    simp only [Matrix.mul_apply] at this
    rw [this, power_series_toeplitz_apply, if_pos le_rfl, Nat.sub_self, hu0, mul_one]
    congr 1
    apply Fin.ext
    simp [Fin.val_rev, hj, ha]
    omega
  · intro m _ hm
    by_cases hjm : j.val ≤ m.val
    · have hlt : j.val < m.val := lt_of_le_of_ne hjm (fun h => hm (Fin.ext h.symm))
      have h1 : W m.rev (Fin.last w) = 0 := by
        apply hc
        simp only [Fin.val_rev]
        omega
      have := hinner m
      simp only [Matrix.mul_apply] at this
      rw [this, h1, zero_mul]
    · rw [power_series_toeplitz_apply, ite_eq_right_iff.mpr (fun h => absurd h hjm), mul_zero]
  · simp

end SkewRestorationBash
