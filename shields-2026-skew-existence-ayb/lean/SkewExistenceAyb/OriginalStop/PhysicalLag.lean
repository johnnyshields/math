/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OriginalStop.Dates
import SkewExistenceAyb.OriginalStop.Marker
import SkewExistenceAyb.Boundary.Active
import SkewExistenceAyb.Induction.AbsoluteAssembly

/-!
# The actual lag of the turned heading

The lag inputs of `lem:original-stop`, read on the pivot row of `eq:pivot` for the turned heading
of a coequal pair: the changed table has the same first nonzero entry on that row, the grid
through the span puts it on the divisor `K`, and its size keeps `lag + d` below `n`.
-/

namespace SkewExistenceAyb.OriginalStop

open Finset SkewGluing SkewExistenceAyb PowerSeries

/-- **The pivot of the turned heading.** `lag` is the least nonzero row of `Y'`, unchanged by the
variable, and `(lag, n + e - (lag + J₀))` is the first nonzero entry of that row. -/
theorem physical_lag {F G : Diagram} {n e H Q B K d ℓ N : ℕ} [NeZero ℓ] [NeZero N] [NeZero d]
    (pair : IsNonrotationPair F G) (co : Coequal F G (n + e))
    {φ : PowerSeries HField} (φ0 : constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (rawY : ∀ i j, i + j < n → ent co.turn.xM i j = 0)
    (H_le : H ≤ n) (p_Q : d * (ℓ * N) ∣ Q) (Q_pos : 0 < Q)
    (m_big : 2 * Q + d * (ℓ * N) ≤ n - H) (e_lt_L : e < d * ℓ)
    (leadGrid : ∀ u v, substXY φ (ent co.turn.xM) u v ≠ 0 → u + v = n → B ∣ u ∧ B ∣ v)
    (visible : ∀ u v, substXY φ (ent co.turn.xM) u v ≠ 0 → u + v ≤ n + e → d ∣ u ∧ d ∣ v)
    (counted : countedDivisor (substXY φ (ent co.turn.xM)) n e B (e + 1) = K) :
    ∃ lag J₀ : ℕ, K ∣ lag ∧ d ∣ lag ∧ 0 < lag ∧ lag + d ≤ n ∧ J₀ ≤ e ∧
      (∀ u < lag, ∀ v, ent co.turn.xM u v = 0) ∧
      substXY φ (ent co.turn.xM) lag (n + e - (lag + J₀)) ≠ 0 ∧
      ∀ z < n + e - (lag + J₀), substXY φ (ent co.turn.xM) lag z = 0 := by
  obtain ⟨D, D0, -, -, -, rows, j, jN, nz⟩ :=
    co.turn.exists_pivot_row cutWindow (Induction.isNonrotationPair_rotate_right pair).not_same
  have below : ∀ u < D, ∀ v, ent co.turn.xM u v = 0 := by
    intro u hu v
    by_cases hv : v ≤ n + e
    · exact rows u hu v hv
    unfold ent
    split_ifs
    · omega
    · rfl
  -- the first nonzero entry of the pivot row, before and after the change of variable
  have ex : ∃ z, ent co.turn.xM D z ≠ 0 := ⟨j, nz⟩
  classical
  set z := Nat.find ex with hz
  have zne : ent co.turn.xM D z ≠ 0 := Nat.find_spec ex
  have zj : z ≤ j := Nat.find_min' ex nz
  have zlt : ∀ q < z, ent co.turn.xM D q = 0 := fun q hq => not_not.1 (Nat.find_min ex hq)
  have row : ∀ v ≤ z, substXY φ (ent co.turn.xM) D v = ent co.turn.xM D v := by
    intro v hv
    rw [raw_row_of_subst φ0 φ1 below, sum_eq_single v]
    · rw [powC_diag φ0 φ1, one_mul]
    · intro b hb bv
      have := mem_range.1 hb
      rw [zlt b (by omega), mul_zero]
    · exact fun c => absurd (mem_range.2 (by omega)) c
  have input : substXY φ (ent co.turn.xM) D z ≠ 0 := by rwa [row z le_rfl]
  have total : n ≤ D + z := le_of_not_gt fun c => zne (rawY D z c)
  -- the second index lies beyond the lag
  have Dz : D < z := by
    refine lt_of_le_of_ne (le_of_not_gt fun c => zne ?_) fun c => zne ?_
    · rw [co.turn.ent_skew, below z c D, neg_zero]
    · have h := co.turn.ent_skew D D
      have two : (2 : HField) * ent co.turn.xM D D = 0 := by linear_combination h
      rw [← c]
      exact (mul_eq_zero.1 two).resolve_left two_ne_zero
  have dD := (visible D z input (by omega)).1
  have KB : K ∣ B := counted ▸ stopDivisor_dvd ..
  have KD : K ∣ D := by
    rcases total.eq_or_lt with c | c
    · exact KB.trans (leadGrid D z input c.symm).1
    have rev : substXY φ (ent co.turn.xM) z D ≠ 0 := by
      rw [substXY_skew φ co.turn.ent_skew]
      exact neg_ne_zero.2 input
    rw [← counted]
    exact stopDivisor_dvd_exponent (by omega : 0 < D + z - n) (by omega : D + z - n < e + 1)
      (mem_costExponents.2 ⟨z, by omega, by omega, by omega, rev⟩)
  have room : D + d ≤ n := by
    have d0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    have dL : d ≤ d * ℓ := Nat.le_mul_of_pos_right d (NeZero.pos ℓ)
    have Lp : d * ℓ ≤ d * (ℓ * N) :=
      Nat.mul_le_mul_left d (Nat.le_mul_of_pos_right ℓ (NeZero.pos N))
    have pQ : d * (ℓ * N) ≤ Q := Nat.le_of_dvd Q_pos p_Q
    omega
  have last : n + e - (D + (n + e - (D + z))) = z := by omega
  refine ⟨D, n + e - (D + z), KD, dD, D0, room, by omega, below, by rwa [last], fun v hv => ?_⟩
  rw [last] at hv
  rw [row v hv.le]
  exact zlt v hv

end SkewExistenceAyb.OriginalStop
