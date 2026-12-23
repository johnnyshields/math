/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/GoodMatrix.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.PaddedTwist
import SkewRestorationClock.Domino.TildeGeneric

/-!
# Twisted evaluable matrices

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): the entries of the projections are homogeneous of the weight of
their position and evaluate at `exp z`.

A matrix over `LambdaField` is evaluable (`IsEvaluable`) when every entry evaluates at `exp z`, and
good (`Good`) when it is also twisted.  Both properties pass to products.  The Toeplitz matrix of
a series is good when its coefficients are homogeneous of their degree under the sign automorphism
and evaluable; the heat is such a series (`goodSeries_jt`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators PowerSeries Finset

variable {n p : ℕ}

/-- Every entry evaluates at `exp z`. -/
def IsEvaluable (X : Matrix (Fin n) (Fin n) LambdaField) : Prop :=
  ∀ i j, ∃ r, Evaluates (X i j) r

theorem IsEvaluable.mul {X Y : Matrix (Fin n) (Fin n) LambdaField} (hX : IsEvaluable X)
    (hY : IsEvaluable Y) : IsEvaluable (X * Y) := by
  intro i j
  choose r hr using hX
  choose s hs using hY
  exact ⟨_, by rw [Matrix.mul_apply]; exact Evaluates.sum _ fun k _ => (hr i k).mul (hs k j)⟩

/-- Twisted and evaluable. -/
def Good (X : Matrix (Fin n) (Fin n) LambdaField) : Prop := IsTwisted X ∧ IsEvaluable X

theorem Good.mul {X Y : Matrix (Fin n) (Fin n) LambdaField} (hX : Good X) (hY : Good Y) :
    Good (X * Y) := ⟨hX.1.mul hY.1, hX.2.mul hY.2⟩

/-- A series whose coefficients are homogeneous of their degree under the sign automorphism and
evaluable. -/
def GoodSeries (g : PowerSeries LambdaField) : Prop :=
  ∀ k, signHeatField (coeff k g) = (-1) ^ k * coeff k g ∧ ∃ r, Evaluates (coeff k g) r

theorem good_of_toeplitz {X : Matrix (Fin n) (Fin n) LambdaField} {g : PowerSeries LambdaField}
    (hg : GoodSeries g)
    (hX : ∀ i j : Fin n, X i j = if (j : ℕ) ≤ (i : ℕ) then coeff ((i : ℕ) - j) g else 0) :
    Good X := by
  constructor
  · intro i j
    rw [hX]
    by_cases h : (j : ℕ) ≤ (i : ℕ)
    · rw [if_pos h, (hg _).1]
      congr 1
      rw [show (i : ℕ) + j = ((i : ℕ) - j) + 2 * j by omega, pow_add, pow_mul]
      simp
    · rw [if_neg h]; simp
  · intro i j
    rw [hX]
    by_cases h : (j : ℕ) ≤ (i : ℕ)
    · rw [if_pos h]; exact (hg _).2
    · rw [if_neg h]; exact ⟨0, Evaluates.zero⟩

theorem toep_good {g : PowerSeries LambdaField} (hg : GoodSeries g) : Good (toep p g) :=
  good_of_toeplitz hg fun j i => by rw [toep, constM_phaseMat]

theorem goodSeries_jt : GoodSeries (jtSeries : PowerSeries LambdaField) := by
  intro k
  refine ⟨?_, _, evaluates_jtSeries_coeff k⟩
  have : coeff k jtSeries = algebraMap Lambda LambdaField (hPos k) := by
    simp [jtSeries, hh]
  rw [this, signHeatField_algebraMap]
  by_cases hk : 0 < k
  · have : signHeat (hPos k) = ((-1 : ℚ) ^ k) • (hPos k) := by
      rw [hPos, dif_pos hk]; exact signHeat_X _
    rw [this, Algebra.smul_def]
    simp [map_mul, map_pow, map_neg]
  · have : k = 0 := by omega
    subst this
    simp [hPos]

end SkewRestorationClock.Domino
