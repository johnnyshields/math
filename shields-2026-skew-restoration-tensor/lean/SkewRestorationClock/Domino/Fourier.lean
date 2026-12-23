/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/Fourier.lean (neutral strip)
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Ring

/-!
# The transformed matrix of an operator on the pitch ring

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, «The upper diagonals», the change of basis and `eq:transform`).

An operator on `𝒜 = K[[t]][z]/(z^p - t)` is given by its phase matrix `D_{ab}(t) ∈ K[[t]]`,
`0 ≤ a, b < p`: `D z^b = Σ_a D_{ab}(t) z^a`.  With `t = s^p` and `ζ` a primitive `p`-th root of
unity, the change of basis to the values at `s ζ^i` has entries `s^r ζ^{ir}` and inverse entries
`s^{-r} ζ^{-ri} / p`, so the transformed matrix is

`d_{ij} = (1/p) Σ_{a,b} s^{a - b} ζ^{ia - jb} D_{ab}(s^p)`.

We record `d_{ij}` by its coefficient `tCoeff D i j e` of `s^e` (a Laurent series with finite
principal part), and prove `eq:transform`: at degree `-a`, `0 ≤ a < p`, no positive power of `t`
contributes, and

`tCoeff D i j (-a) = (1/p) Σ_{r=0}^{p-1-a} ζ^{ir} ζ^{-j(r+a)} D_{r, r+a}(0)`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open PowerSeries Finset

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (p : ℕ) (ζ : L)

/-- The coefficient of `s^e` in the transformed entry `d_{ij}` of the operator with phase matrix
`D` (`t = s^p`). -/
noncomputable def tCoeff (D : Fin p → Fin p → K⟦X⟧) (i j : ℕ) (e : ℤ) : L :=
  (p : L)⁻¹ * ∑ a : Fin p, ∑ b : Fin p, ∑ k ∈ Finset.range (e.toNat + 2),
    if (a : ℤ) - b + p * k = e then
      ζ ^ (i * a) * (ζ ^ (j * b))⁻¹ * algebraMap K L (coeff k (D a b)) else 0

variable {p}

/-- **`eq:transform`.**  At degree `-a`, `0 ≤ a < p`, only the constant term of the phase matrix
contributes, and only the entries `D_{r, r+a}` with `r + a < p`. -/
theorem tCoeff_neg (D : Fin p → Fin p → K⟦X⟧) (i j : ℕ) (a : ℕ) :
    tCoeff p ζ D i j (-(a : ℤ)) =
      (p : L)⁻¹ * ∑ r : Fin p, if h : (r : ℕ) + a < p then
        ζ ^ (i * (r : ℕ)) * (ζ ^ (j * ((r : ℕ) + a)))⁻¹ *
          algebraMap K L (constantCoeff (D r ⟨(r : ℕ) + a, h⟩)) else 0 := by
  unfold tCoeff
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  have key : ∀ b : Fin p, (∑ k ∈ Finset.range ((-(a : ℤ)).toNat + 2),
      if (r : ℤ) - b + p * k = -(a : ℤ) then
        ζ ^ (i * (r : ℕ)) * (ζ ^ (j * (b : ℕ)))⁻¹ * algebraMap K L (coeff k (D r b)) else 0) =
      if (b : ℕ) = r + a then
        ζ ^ (i * (r : ℕ)) * (ζ ^ (j * (b : ℕ)))⁻¹ * algebraMap K L (constantCoeff (D r b))
      else 0 := by
    intro b
    have hb := b.2
    have : (-(a : ℤ)).toNat = 0 := by omega
    rw [this, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    have h1 : ¬ ((r : ℤ) - b + p * ((1 : ℕ) : ℤ) = -(a : ℤ)) := by
      push_cast; omega
    simp only [h1, ite_false, add_zero, zero_add, Nat.cast_zero, mul_zero,
      coeff_zero_eq_constantCoeff_apply]
    split_ifs <;> first | rfl | (exfalso; omega)
  simp only [key]
  by_cases h : (r : ℕ) + a < p
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨(r : ℕ) + a, h⟩]
    · simp
    · intro b _ hb
      have : (b : ℕ) ≠ r + a := fun e => hb (Fin.ext e)
      simp [this]
    · simp
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun b _ => ?_
    have : (b : ℕ) ≠ r + a := by have := b.2; omega
    simp [this]

end SkewRestorationClock.Domino
