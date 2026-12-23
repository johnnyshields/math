/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/ExpAlgebra.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.ExpEval
import SkewRestorationClock.Domino.StripSquare
import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Data.Matrix.Basis

/-!
# Algebra of evaluation at `exp z`, and the Toeplitz matrix of `exp`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): "At `𝓗 = exp z` inversion substitutes `-z`".

* `Evaluates.add`, `.mul`, `.neg`, `.sub`, `.inv`, `.sum`: the relation `Evaluates` is compatible
  with the ring operations (it is the image of the localization, a ring), and with inverses of
  nonzero values.
* `expToeplitz n`: the lower triangular Toeplitz matrix of `exp` over `ℚ`, `E_{ji} = 1/(j - i)!`;
  `signConj_expToeplitz`: `S E S` is its inverse, `S = diag ((-1)^i)` (`exp z · exp (-z) = 1`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators Matrix

theorem Evaluates.add {x y : LambdaField} {r s : ℚ} (hx : Evaluates x r) (hy : Evaluates y s) :
    Evaluates (x + y) (r + s) := by
  obtain ⟨a, rfl, rfl⟩ := hx
  obtain ⟨b, rfl, rfl⟩ := hy
  exact ⟨a + b, by simp, by simp⟩

theorem Evaluates.mul {x y : LambdaField} {r s : ℚ} (hx : Evaluates x r) (hy : Evaluates y s) :
    Evaluates (x * y) (r * s) := by
  obtain ⟨a, rfl, rfl⟩ := hx
  obtain ⟨b, rfl, rfl⟩ := hy
  exact ⟨a * b, by simp, by simp⟩

theorem Evaluates.neg {x : LambdaField} {r : ℚ} (hx : Evaluates x r) : Evaluates (-x) (-r) := by
  obtain ⟨a, rfl, rfl⟩ := hx
  exact ⟨-a, by simp, by simp⟩

theorem Evaluates.sub {x y : LambdaField} {r s : ℚ} (hx : Evaluates x r) (hy : Evaluates y s) :
    Evaluates (x - y) (r - s) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact hx.add hy.neg

theorem Evaluates.zero : Evaluates 0 0 := ⟨0, by simp, by simp⟩

theorem Evaluates.one : Evaluates 1 1 := ⟨1, by simp, by simp⟩

theorem Evaluates.natCast (n : ℕ) : Evaluates (n : LambdaField) (n : ℚ) :=
  ⟨(n : ExpLoc), by simp, by simp⟩

theorem Evaluates.sum {ι : Type*} (s : Finset ι) {f : ι → LambdaField} {g : ι → ℚ}
    (h : ∀ i ∈ s, Evaluates (f i) (g i)) : Evaluates (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Evaluates.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Evaluates.inv {x : LambdaField} {r : ℚ} (hx : Evaluates x r) (hr : r ≠ 0) :
    Evaluates x⁻¹ r⁻¹ := by
  obtain ⟨a, rfl, rfl⟩ := hx
  have hu : IsUnit a := by
    obtain ⟨⟨x, t⟩, rfl⟩ := IsLocalization.mk'_surjective expPrime.primeCompl a
    rw [IsLocalization.AtPrime.isUnit_mk'_iff (S := ExpLoc) expPrime x t]
    intro hx
    have hx0 : evalExp x = 0 := by simpa [expPrime, RingHom.mem_ker] using hx
    have h1 := IsLocalization.mk'_spec ExpLoc x t
    have h2 := congrArg evalExpLoc h1
    have hlift : ∀ y : Lambda, evalExpLoc (algebraMap Lambda ExpLoc y) = evalExp y := fun y => by
      simp [evalExpLoc]
    rw [map_mul, hlift, hlift, hx0] at h2
    have ht : evalExp t ≠ 0 := fun h => t.2 (by simpa [expPrime, RingHom.mem_ker] using h)
    have := mul_eq_zero.mp h2
    rcases this with h | h
    · exact hr h
    · exact ht h
  obtain ⟨u, rfl⟩ := hu
  exact ⟨↑u⁻¹, by simp, by simp⟩

/-- The lower triangular Toeplitz matrix of `exp`. -/
noncomputable def expToeplitz (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun j i => if (i : ℕ) ≤ j then ((Nat.factorial ((j : ℕ) - i) : ℚ))⁻¹ else 0

/-- The sign matrix `diag ((-1)^i)` over `ℚ`. -/
def signQ (n : ℕ) : Matrix (Fin n) (Fin n) ℚ := Matrix.diagonal fun i : Fin n => (-1 : ℚ) ^ (i : ℕ)

/-- `expToeplitz` is the `t = 0` matrix of the phase matrix of `exp`. -/
theorem expToeplitz_eq_constM (n : ℕ) :
    expToeplitz n = constM (phaseMat n (PowerSeries.exp ℚ)) := by
  ext j i
  rw [constM_phaseMat, expToeplitz]
  simp only [Matrix.of_apply, PowerSeries.coeff_exp]
  split_ifs <;> simp

theorem coeff_evalNegHom' (n : ℕ) (f : PowerSeries ℚ) :
    PowerSeries.coeff n (PowerSeries.evalNegHom f) = (-1) ^ n * PowerSeries.coeff n f := by
  simp [PowerSeries.evalNegHom, PowerSeries.coeff_rescale]

theorem signConj_expToeplitz (n : ℕ) :
    (signQ n * expToeplitz n * signQ n) * expToeplitz n = 1 := by
  have h1 : signQ n * expToeplitz n * signQ n =
      constM (phaseMat n (PowerSeries.evalNegHom (PowerSeries.exp ℚ))) := by
    ext j i
    rw [constM_phaseMat]
    simp only [signQ, Matrix.mul_diagonal, Matrix.diagonal_mul, expToeplitz, Matrix.of_apply,
      coeff_evalNegHom', PowerSeries.coeff_exp]
    by_cases h : (i : ℕ) ≤ (j : ℕ)
    · rw [if_pos h, if_pos h]
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h
      rw [he, Nat.add_sub_cancel_left]
      have key : ∀ (i e : ℕ), ((-1 : ℚ) ^ (i + e)) * ((Nat.factorial e : ℚ))⁻¹ * (-1) ^ i =
          (-1) ^ e * ((Nat.factorial e : ℚ))⁻¹ := fun i e => by
        have : ((-1 : ℚ) ^ i) * (-1) ^ i = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
        calc _ = ((-1 : ℚ) ^ i) * (-1) ^ i * ((-1) ^ e * ((Nat.factorial e : ℚ))⁻¹) := by
              rw [pow_add]; ring
          _ = _ := by rw [this, one_mul]
      simp only [map_div₀, map_one, map_natCast, one_div]
      simpa using key (i : ℕ) e
    · rw [if_neg h, if_neg h]; simp
  rw [h1, expToeplitz_eq_constM, ← constM_mul, ← phaseMat_mul, mul_comm,
    PowerSeries.exp_mul_exp_neg_eq_one, phaseMat_one]
  ext j i
  simp [constM, Matrix.one_apply, Matrix.map_apply]

end SkewRestorationClock.Domino
