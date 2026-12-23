/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/LevelsZero.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.OrderedBridge1
import SkewRestorationClock.Domino.OrderedRead4
import SkewRestorationClock.Domino.OrderedMotion

/-!
# Errors vanishing at the low signed levels

Formalizes the bookkeeping of «Signed levels on the two actual copies» (`lem:lift-horizon`): an
identity that holds only through a physical degree is read at signed levels.  An error matrix whose
signed levels `v ≤ N` vanish at every input is the error of the identity read at those levels, and
a left multiplication by any cyclic matrix (signed levels `≥ -(p - 1)`) lowers `N` by at most
`p - 1`.

* `LevelsZero N M`: `sLevel M v c = 0` for all `v ≤ N` and all inputs `c`.
* `LevelsZero.add`, `.sub`, `.of_dvdJ`, `.phaseMat`, `.mul_left`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

/-- The signed levels `v ≤ N` of `M` vanish. -/
def LevelsZero (N : ℤ) (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) : Prop :=
  ∀ (v : ℤ) (c : ℕ), v ≤ N → sLevel M v c = 0

theorem LevelsZero.add {N : ℤ} {A B : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} (hA : LevelsZero N A)
    (hB : LevelsZero N B) : LevelsZero N (A + B) := fun v c hv => by
  rw [sLevel_add, hA v c hv, hB v c hv, add_zero]

theorem LevelsZero.sub {N : ℤ} {A B : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} (hA : LevelsZero N A)
    (hB : LevelsZero N B) : LevelsZero N (A - B) := fun v c hv => by
  rw [sLevel_sub, hA v c hv, hB v c hv, sub_zero]

theorem LevelsZero.mono {N N' : ℤ} {A : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} (hA : LevelsZero N A)
    (h : N' ≤ N) : LevelsZero N' A := fun v c hv => hA v c (le_trans hv h)

/-- An error divisible by `t^J` (physical degree `J p`) vanishes at the signed levels `v ≤ (J - 1) p`. -/
theorem LevelsZero.of_dvdJ (hp : 0 < p) {J : ℕ} {E : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    (hE : DvdJ J E) : LevelsZero (((J : ℤ) - 1) * p) E := by
  intro v c hv
  unfold sLevel
  have hc : c % p < p := Nat.mod_lt _ hp
  split_ifs with h0
  · have := coeff_cycApply_dvdJ hp hE hc (m := (((c % p : ℕ) : ℤ) + v).toNat) (by
      have : (((c % p : ℕ) : ℤ) + v) ≤ ((J : ℤ) - 1) * p + (p - 1) := by omega
      have h2 : ((((c % p : ℕ) : ℤ) + v).toNat : ℤ) = ((c % p : ℕ) : ℤ) + v := Int.toNat_of_nonneg h0
      have h3 : ((((c % p : ℕ) : ℤ) + v).toNat : ℤ) < (J : ℤ) * p := by nlinarith
      exact_mod_cast h3)
    exact this
  · rfl

/-- The multiplication matrix of a series divisible by `X^N` vanishes at the levels `v < N`. -/
theorem LevelsZero.phaseMat (hp : 0 < p) {s : LambdaField⟦X⟧} {N : ℕ}
    (hs : ∀ n, n < N → coeff n s = 0) : LevelsZero ((N : ℤ) - 1) (phaseMat p s) := by
  intro v c hv
  unfold sLevel
  split_ifs with h0
  · rw [cycApply_phaseMat hp, mul_comm, coeff_X_pow_mul']
    split_ifs with h1
    · apply hs
      omega
    · rfl
  · rfl

/-- **A left multiplication lowers the vanishing level by at most `p - 1`.** -/
theorem LevelsZero.mul_left (hp : 0 < p) {N : ℤ} {E : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    (hE : LevelsZero N E) (P : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) :
    LevelsZero (N - (p - 1)) (P * E) := by
  intro v c hv
  unfold sLevel
  split_ifs with h0
  · rw [cycApply_mulMat, show cycApply E (X ^ (c % p)) = X ^ 0 * cycApply E (X ^ (c % p)) by simp,
      coeff_cycApply_series hp]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [Finset.mem_range] at hm
    rw [coeff_cycApply_monomial hp, hE _ _ (by omega), zero_mul]
  · rfl

end SkewRestorationClock.Domino
