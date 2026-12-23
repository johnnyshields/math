/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PrivateGauge.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.PrivateStep
import SkewRestorationClock.Domino.OrderedBridge1
import SkewRestorationClock.Domino.OrderedRead2

/-!
# The period test is the same in the compensated and one-sided gauges

Formalizes `shields-2026-skew-restoration-clock.tex`, proof of `lem:smaller` ("Right multiplication
by `Σ_{l ≥ 0} b_l z^l` sends `A^{[T]}` to `Σ_{l ≥ 0} b_l A^{[T+l]}`.  The sum is finite by the upper
reach bound.  Thus the period test is the same in the compensated and one-sided gauges") and the
proof of `prop:domino-minimum` ("Right multiplication by `W` or its inverse preserves this test").

In signed levels: `sLevel (M M_s) v c = Σ_{m ≥ 0} s_m sLevel M (v - m) (c + m)`.  The output
`c + v` of every term is the output of the left side, and the levels `v - m ≤ v` are lower, so
joint periods of the lists off the `g`-grid, at the levels `≤ n`, pass to the right product by any
series.

* `sLevel_mul_phaseMat`: the formula.
* `privJoint_gauge`, `offGrid_gauge`: both tests are preserved by `· M_s`.
* `privCrit_gauge`: `PrivCrit` of `P` gives `PrivCrit` of `P M_{1/W}`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

/-- **The right gauge in signed levels.** -/
theorem sLevel_mul_phaseMat (hp : 0 < p) (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧)
    (s : LambdaField⟦X⟧) (v : ℤ) (c K : ℕ) (hK : v + 2 * p ≤ K) :
    sLevel (M * phaseMat p s) v c =
      ∑ m ∈ Finset.range K, coeff m s * sLevel M (v - m) (c + m) := by
  have hcp : c % p < p := Nat.mod_lt _ hp
  have hcong : ((c % p : ℕ) : ℤ) ≡ (c : ℤ) [ZMOD p] := by
    rw [Int.natCast_mod]; exact Int.mod_modEq _ _
  by_cases h0 : 0 ≤ ((c % p : ℕ) : ℤ) + v
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = ((c % p : ℕ) : ℤ) + v := ⟨_, Int.toNat_of_nonneg h0⟩
    have hL : sLevel (M * phaseMat p s) v c =
        ∑ m ∈ Finset.range (n + p), coeff m s * sLevel M (v - m) (c + m) := by
      unfold sLevel
      rw [if_pos h0, cycApply_mulMat, cycApply_phaseMat hp, mul_comm,
        show (((c % p : ℕ) : ℤ) + v).toNat = n by omega, coeff_cycApply_series hp M (c % p) n s]
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      have e1 : ((n : ℤ) - ((c % p + m : ℕ) : ℤ)) = v - m := by push_cast; omega
      rw [e1]
      apply sLevel_congr
      push_cast
      exact hcong.add_right _
    rw [hL]
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) ?_
    intro m hm hnm
    rw [Finset.mem_range] at hm hnm
    rw [sLevel_zero_of_le hp M (by omega), mul_zero]
  · rw [show sLevel (M * phaseMat p s) v c = 0 by unfold sLevel; rw [if_neg h0]]
    symm
    refine Finset.sum_eq_zero fun m _ => ?_
    have h1 : (c + m) % p ≤ c % p + m := by
      rw [← Nat.mod_add_mod]; exact Nat.mod_le _ _
    have h1' : (((c + m) % p : ℕ) : ℤ) ≤ ((c % p : ℕ) : ℤ) + m := by exact_mod_cast h1
    rw [show sLevel M (v - m) (c + m) = 0 by
      unfold sLevel; rw [if_neg]; omega, mul_zero]

/-- The joint period test off the `g`-grid passes to `M M_s`, for every series `s`. -/
theorem privJoint_gauge (hp : 0 < p) {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    (s : LambdaField⟦X⟧) {g c : ℕ} {n : ℤ} (hJ : PrivJoint g c M n) :
    PrivJoint g c (M * phaseMat p s) n := by
  intro v i hv hpriv
  have hK : v + 2 * p ≤ ((v + 2 * p).toNat : ℕ) := by omega
  rw [sLevel_mul_phaseMat hp M s v (i + c) _ hK, sLevel_mul_phaseMat hp M s v i _ hK]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  have := hJ (v - m) (i + m) (by omega) (by
    rwa [show ((i + m : ℕ) : ℤ) + (v - m) = i + v by push_cast; ring])
  rw [show i + c + m = i + m + c by ring]
  exact this

/-- Period `d` on the rows off the `d`-grid passes to `M M_s`. -/
theorem offGrid_gauge (hp : 0 < p) {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    (s : LambdaField⟦X⟧) {d : ℕ} {N : ℤ} (hJ : OffGridPeriodic N d M) :
    OffGridPeriodic N d (M * phaseMat p s) := by
  intro v i hv hpriv
  have hK : v + 2 * p ≤ ((v + 2 * p).toNat : ℕ) := by omega
  rw [sLevel_mul_phaseMat hp M s v (i + d) _ hK, sLevel_mul_phaseMat hp M s v i _ hK]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  have := hJ (v - m) (i + m) (by omega) (by
    rwa [show ((i + m : ℕ) : ℤ) + (v - m) = i + v by push_cast; ring])
  rw [show i + d + m = i + m + d by ring]
  exact this

/-- **`PrivCrit` of `P` gives `PrivCrit` of `P M_{1/W}`.** -/
theorem privCrit_gauge (hp : 0 < p) {P : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {N : ℤ}
    {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0) (hP : PrivCrit N p P) :
    PrivCrit N p (P * phaseMat p W⁻¹) := by
  have hback : P * phaseMat p W⁻¹ * phaseMat p W = P := by
    rw [Matrix.mul_assoc, phaseMat_inv_mul hW, Matrix.mul_one]
  intro g D hg hgD hDp hJ'
  have hJ : PrivJoint g D P ((D : ℤ) - 2) := by
    have := privJoint_gauge hp W hJ'
    rwa [hback] at this
  obtain ⟨d, hgd, hdD, hof, hmin⟩ := hP g D hg hgD hDp hJ
  refine ⟨d, hgd, hdD, offGrid_gauge hp _ hof, fun c hc hgc hJc => hmin c hc hgc ?_⟩
  have := privJoint_gauge hp W hJc
  rwa [hback] at this

end SkewRestorationClock.Domino
