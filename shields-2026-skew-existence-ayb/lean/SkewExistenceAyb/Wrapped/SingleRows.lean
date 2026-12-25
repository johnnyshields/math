/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Wrapped.SingleStop

/-!
# The physical rows `p + i` from the two stopped powers

"A single visible layer" in `app:cutoffs` at `D = s = p`.  The stopped powers of
`lem:stopped-power` make the ratio of the two inputs vanish in the degrees `p + i`, `0 < i < κ`.
With the lag at `p` the ratio is then a series in `z ^ p` below `p + κ`, and the physical rows
`p + i` vanish by the log identity.  The vanishing of the ratio is the hypothesis `StoppedRatio`.
-/

namespace SkewExistenceAyb.Wrapped

open PowerSeries
open SkewGluing hiding score
open SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.History
  SkewExistenceAyb.Boxes SkewExistenceAyb.Induction

variable {F B : Diagram} {N : ℕ}

/-- **The output of the two stopped powers** at the first weight `p`: the ratio of the inputs has
no term of degree `p + i`, `0 < i < κ`. -/
def StoppedRatio (h : Coequal F B N) (p κ : ℕ) : Prop :=
  ∀ i, 0 < i → i < κ → coeff (p + i) (uS h.right * (uS h.left)⁻¹) = 0

/-- **The physical rows `p + i`, `0 < i < κ`, vanish.** -/
theorem physical_rows_of_stopped (h : Coequal F B N) {p κ : ℕ} (p0 : 0 < p) (κp : κ ≤ p)
    (pN : 2 * p ≤ N) (lag : ∀ i < p, uA h.left i = uA h.right i)
    (stopped : StoppedRatio h p κ) :
    ∀ i, 0 < i → i < κ → ∀ a ≤ N, ent h.xM (p + i) a = 0 := by
  intro i i0 iκ
  set L := uS h.left with hL
  set R := uS h.right with hR
  have L0 : constantCoeff L ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hL, uS, coeff_mk, uA_zero]
    exact one_ne_zero
  have agree : X ^ p ∣ R - L := X_pow_dvd_iff.2 fun j jp => by
    rw [map_sub, hL, hR, uS, uS, coeff_mk, coeff_mk, lag j jp, sub_self]
  -- the ratio below `p`
  have low : ∀ k < p, coeff k (R * L⁻¹) = coeff k 1 := by
    intro k kp
    have d : X ^ p ∣ R * L⁻¹ - 1 := by
      have e : R * L⁻¹ - 1 = (R - L) * L⁻¹ := by
        rw [sub_mul, PowerSeries.mul_inv_cancel L L0]
      rw [e]
      exact agree.mul_right _
    have := X_pow_dvd_iff.1 d k kp
    rwa [map_sub, sub_eq_zero] at this
  set S : PowerSeries HField := 1 + C (coeff p (R * L⁻¹)) * X with hS
  have ratio : ∀ k < p + κ, coeff k (R * L⁻¹) = coeff k (expand p p0.ne' S) := by
    intro k kb
    have e : expand p p0.ne' S = 1 + C (coeff p (R * L⁻¹)) * X ^ p := by
      rw [hS, map_add, map_one, map_mul, expand_C, expand_X]
    rw [e, map_add, coeff_C_mul, coeff_X_pow]
    rcases lt_trichotomy k p with c | rfl | c
    · rw [low k c, ite_eq_right c.ne, mul_zero, add_zero]
    · rw [ite_eq_left rfl, mul_one, coeff_one, ite_eq_right p0.ne', zero_add]
    · obtain ⟨j, rfl⟩ : ∃ j, k = p + j := ⟨k - p, by omega⟩
      rw [stopped j (by omega) (by omega), coeff_one, ite_eq_right (by omega),
        ite_eq_right (by omega), mul_zero, add_zero]
  refine (h.row_eq_zero_iff (by omega) (by omega)).2 ?_
  refine zlog_coeff_of_ratio h.left h.right p0.ne' S ratio (by omega) fun d => ?_
  exact Nat.not_dvd_of_pos_of_lt i0 (by omega) ((Nat.dvd_add_right dvd_rfl).1 d)

end SkewExistenceAyb.Wrapped
