/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.MLZeroInput
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The cited input of `thm:ML-spectrum` is satisfiable: the witness at `m = 2`

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, `thm:ML-spectrum` at `m = 2`.

`MLZeroData` is the hypothesis bundle the whole `thm:ML-spectrum` chain runs on, and a bundle
nothing inhabits proves nothing: every theorem taking one would be vacuously true.  This file
builds one, at the single `m` where the zeros are known in closed form.

`Φ_2(λ) = \sin\sqrt λ/\sqrt λ`, so its zeros are `π²(j+1)²` and every field is elementary:

* `pos`, `mono` — arithmetic on `π²(j+1)²`.
* `zero` — `MLSpectrum.Phi_two_mul` at `u = π(j+1)`, where `\sin u = 0` and `u ≠ 0`.
* `exhaust` — the same identity backwards: a zero of `Φ_2` is `u²` for a zero `u` of `\sin`, and
  `u = 0` is excluded because `Φ_2(0) = 1`.
* `simple` — differentiating `Φ_2(u²)u = \sin u`: at a zero the first term drops and
  `Φ_2'(u²)·2u·u = \cos u`, which is nonzero because `\sin² + \cos² = 1`.
* `align` — **exactly zero error.**  `w_j^{1/2} = π(j+1)` and `mlZero 2 (j+1) = π(j+1)`, so any
  admissible radius serves.

The last item is the one worth stating.  `Φ_2`'s zeros are not merely close to the two-term zeros
`eq:ML-two-term-zeros` — they *are* the two-term zeros, since at `m = 2` the exponential sum of
`eq:root-unity-ML` has no subdominant terms at all.  That makes `m = 2` the sharpest possible test
of the field's **indexing**, and building this witness is what showed the offset has to be `j+1`:
against `mlZero 2 j` the error is a constant `π`, which `radius_lt` forbids outright, so the
bundles were empty and every theorem over them vacuous.  The paper is unambiguous and was right —
`eq:Phi-product` is a product over `j ≥ 1` and it states `w_{2,j} = π²j²` outright, both of which
`zeroTwo j = π²(j+1)²` matches once the enumeration is rebased to `0`.
`scripts/check_ml_index_alignment.py` runs the comparison for `m = 2, …, 6`.

Sorry-free.
-/

open Complex Filter Topology

namespace NewtonBoundary

/-! ### The zeros of `Φ_2` -/

/-- The `j`-th zero of `Φ_2`, `π²(j+1)²`.  Zero-based, as a Lean enumeration is; the paper's
`w_{2,j}` is one-based and equals `zeroTwo (j-1)`. -/
noncomputable def zeroTwo (j : ℕ) : ℝ := Real.pi ^ 2 * ((j : ℝ) + 1) ^ 2

/-- The square root of the `j`-th zero, `π(j+1)`. -/
noncomputable def rootTwo (j : ℕ) : ℝ := Real.pi * ((j : ℝ) + 1)

theorem rootTwo_pos (j : ℕ) : 0 < rootTwo j := by
  have := Real.pi_pos
  have : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  unfold rootTwo
  positivity

theorem zeroTwo_eq_sq (j : ℕ) : zeroTwo j = rootTwo j ^ 2 := by
  unfold zeroTwo rootTwo; ring

theorem zeroTwo_pos (j : ℕ) : 0 < zeroTwo j := by
  rw [zeroTwo_eq_sq]; exact pow_pos (rootTwo_pos j) 2

theorem strictMono_zeroTwo : StrictMono zeroTwo := by
  intro i j hij
  have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hlt : ((i : ℝ) + 1) < ((j : ℝ) + 1) := by
    have : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    linarith
  have hpi : (0 : ℝ) < Real.pi ^ 2 := by positivity
  have hsq : ((i : ℝ) + 1) ^ 2 < ((j : ℝ) + 1) ^ 2 := by nlinarith
  unfold zeroTwo
  exact mul_lt_mul_of_pos_left hsq hpi

/-- The cast of `rootTwo j` is an integer multiple of `π`, which is what `Complex.sin_eq_zero_iff`
consumes. -/
theorem ofReal_rootTwo (j : ℕ) :
    ((rootTwo j : ℝ) : ℂ) = ((j : ℤ) + 1 : ℤ) * (Real.pi : ℂ) := by
  unfold rootTwo
  push_cast
  ring

theorem sin_ofReal_rootTwo (j : ℕ) : Complex.sin ((rootTwo j : ℝ) : ℂ) = 0 := by
  rw [Complex.sin_eq_zero_iff]
  exact ⟨(j : ℤ) + 1, ofReal_rootTwo j⟩

theorem ofReal_zeroTwo_eq (j : ℕ) :
    ((zeroTwo j : ℝ) : ℂ) = ((rootTwo j : ℝ) : ℂ) ^ 2 := by
  rw [zeroTwo_eq_sq]
  push_cast
  ring

/-- **Each `π²(j+1)²` is a zero of `Φ_2`.** -/
theorem Phi_two_zeroTwo (j : ℕ) : Phi 2 ((zeroTwo j : ℝ) : ℂ) = 0 := by
  have hu : ((rootTwo j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (rootTwo_pos j).ne'
  have h := Phi_two_mul ((rootTwo j : ℝ) : ℂ)
  rw [sin_ofReal_rootTwo j] at h
  rw [ofReal_zeroTwo_eq j]
  exact (mul_eq_zero.mp h).resolve_right hu

/-- **The list exhausts the zero set.**  A zero of `Φ_2` is `u²` for a zero `u` of `\sin`, and
`u = 0` is excluded by `Φ_2(0) = 1`. -/
theorem Phi_two_exhaust {z : ℂ} (hz : Phi 2 z = 0) : ∃ j : ℕ, ((zeroTwo j : ℝ) : ℂ) = z := by
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u ^ 2 = z := IsAlgClosed.exists_pow_nat_eq z (by norm_num)
  have hsin : Complex.sin u = 0 := by
    have h := Phi_two_mul u
    rw [hu, hz, zero_mul] at h
    exact h.symm
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hsin
  have hk0 : k ≠ 0 := by
    intro h0
    have huz : u = 0 := by rw [hk, h0]; push_cast; ring
    have hz0 : z = 0 := by rw [← hu, huz]; ring
    have hne := Phi_ne_zero_of_ofReal_nonpos (m := 2) (by norm_num) (le_refl (0 : ℝ))
    rw [Complex.ofReal_zero] at hne
    exact hne (hz0 ▸ hz)
  have h1 : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk0
  have hnat : ((k.natAbs - 1 : ℕ) : ℝ) + 1 = (k.natAbs : ℝ) := by
    rw [Nat.cast_sub h1]; norm_num
  have habs : ((k.natAbs : ℝ)) ^ 2 = (k : ℝ) ^ 2 := by
    have h : ((k.natAbs : ℕ) : ℝ) = |((k : ℤ) : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [h, sq_abs]
  have hreal : zeroTwo (k.natAbs - 1) = ((k : ℝ) * Real.pi) ^ 2 := by
    unfold zeroTwo
    rw [hnat, mul_pow, ← habs]
    ring
  refine ⟨k.natAbs - 1, ?_⟩
  have hgoal : ((zeroTwo (k.natAbs - 1) : ℝ) : ℂ) = ((k : ℂ) * (Real.pi : ℂ)) ^ 2 := by
    rw [hreal]
    push_cast
    ring
  rw [hgoal, ← hk, hu]

/-- **Every zero is simple.**  Differentiating `Φ_2(u²)u = \sin u` at `u = π(j+1)`: the value term
drops because `Φ_2` vanishes there, leaving `Φ_2'(u²)·2u·u = \cos u`, and `\cos u ≠ 0` because
`\sin u = 0` and `\sin² + \cos² = 1`. -/
theorem Phi_two_simple (j : ℕ) : deriv (Phi 2) ((zeroTwo j : ℝ) : ℂ) ≠ 0 := by
  set u : ℂ := ((rootTwo j : ℝ) : ℂ) with hudef
  have husq : u ^ 2 = ((zeroTwo j : ℝ) : ℂ) := (ofReal_zeroTwo_eq j).symm
  have hune : u ≠ 0 := Complex.ofReal_ne_zero.mpr (rootTwo_pos j).ne'
  have hdiff : Differentiable ℂ (Phi 2) := differentiable_Phi (by norm_num)
  have hsq : HasDerivAt (fun x : ℂ => x ^ 2) (2 * u ^ 1) u := by
    simpa using hasDerivAt_pow 2 u
  have h1 : HasDerivAt (fun x : ℂ => Phi 2 (x ^ 2))
      (deriv (Phi 2) (u ^ 2) * (2 * u ^ 1)) u := by
    simpa [Function.comp_def] using ((hdiff (u ^ 2)).hasDerivAt).comp u hsq
  have hprod : HasDerivAt (fun x : ℂ => Phi 2 (x ^ 2) * x)
      (deriv (Phi 2) (u ^ 2) * (2 * u ^ 1) * u + Phi 2 (u ^ 2) * 1) u :=
    h1.mul (hasDerivAt_id u)
  have hsin : HasDerivAt (fun x : ℂ => Phi 2 (x ^ 2) * x) (Complex.cos u) u :=
    (Complex.hasDerivAt_sin u).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => Phi_two_mul x)
  have huniq := hprod.unique hsin
  have hval : Phi 2 (u ^ 2) = 0 := by rw [husq]; exact Phi_two_zeroTwo j
  have hkey : deriv (Phi 2) (u ^ 2) * (2 * u ^ 1) * u = Complex.cos u := by
    rw [hval, zero_mul, add_zero] at huniq
    exact huniq
  have hcos : Complex.cos u ≠ 0 := by
    intro h0
    have hpyth := Complex.sin_sq_add_cos_sq u
    rw [hudef, sin_ofReal_rootTwo j] at hpyth
    rw [← hudef, h0] at hpyth
    simp at hpyth
  rw [← husq]
  intro hzero
  rw [hzero, zero_mul, zero_mul] at hkey
  exact hcos hkey.symm

/-! ### The alignment, exactly -/

theorem mlZero_two (j : ℕ) : mlZero 2 (j + 1) = rootTwo j := by
  unfold mlZero rootTwo
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, Real.sin_pi_div_two, div_one]
  push_cast
  ring

theorem rpow_zeroTwo (j : ℕ) : zeroTwo j ^ (((2 : ℕ) : ℝ)⁻¹) = rootTwo j := by
  rw [zeroTwo_eq_sq]
  exact Real.pow_rpow_inv_natCast (rootTwo_pos j).le (by norm_num)

/-- `mlZero 2 j = πj`: the unshifted two-term zero. -/
theorem mlZero_two_unshifted (j : ℕ) : mlZero 2 j = Real.pi * (j : ℝ) := by
  unfold mlZero
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, Real.sin_pi_div_two, div_one]
  ring

/-- **Why the offset cannot be `j`.**  At `m = 2` the unshifted comparison misses by exactly the
spacing `π`, at every `j` — so no "eventually" saves it — while `radius_lt` caps any admissible
radius below `π/\sin(π/2) = π`.  The unshifted field is therefore not merely inaccurate but
**unsatisfiable**, and this is the machine-checked half of what
`scripts/check_ml_index_alignment.py` measures for `m = 2, …, 6`. -/
theorem abs_sub_mlZero_unshifted (j : ℕ) :
    |zeroTwo j ^ (((2 : ℕ) : ℝ)⁻¹) - mlZero 2 j| = Real.pi := by
  rw [rpow_zeroTwo j, mlZero_two_unshifted j]
  unfold rootTwo
  rw [show Real.pi * ((j : ℝ) + 1) - Real.pi * (j : ℝ) = Real.pi by ring]
  exact abs_of_pos Real.pi_pos

/-- The unshifted alignment fails against **every** admissible radius, at every index. -/
theorem not_align_unshifted {radius : ℝ}
    (hlt : radius < Real.pi / Real.sin (Real.pi / (2 : ℕ))) (j : ℕ) :
    ¬ |zeroTwo j ^ (((2 : ℕ) : ℝ)⁻¹) - mlZero 2 j| < radius := by
  rw [abs_sub_mlZero_unshifted j]
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, Real.sin_pi_div_two, div_one] at hlt
  exact not_lt.mpr hlt.le

/-- **The bundle, inhabited.**  Every field of `MLZeroData` at `m = 2`. -/
noncomputable def mlZeroDataTwo : MLZeroData 2 where
  w := zeroTwo
  two_le := le_refl 2
  pos := zeroTwo_pos
  mono := strictMono_zeroTwo
  zero := Phi_two_zeroTwo
  exhaust := fun _ hz => Phi_two_exhaust hz
  simple := Phi_two_simple

@[simp] theorem mlZeroDataTwo_w : mlZeroDataTwo.w = zeroTwo := rfl

/-- **The growth at `m = 2`, outright.**  `MLSeparation.exists_growth_of_zeros` reads the growth
off the zero set for `m ≥ 3`; here the zeros are `π²(j+1)²` and `c = π` serves at every index. -/
theorem exists_growth_two :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, (c * (j : ℝ)) ^ 2 ≤ mlZeroDataTwo.w j := by
  refine ⟨Real.pi, Real.pi_pos, fun j => ?_⟩
  rw [mlZeroDataTwo_w, zeroTwo, mul_pow]
  have hj : ((j : ℝ)) ^ 2 ≤ ((j : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
  nlinarith [sq_nonneg Real.pi, Real.pi_pos]

/-- **`thm:ML-spectrum`'s hypotheses are not vacuous.**  The full chain
`MLZeroData → MLProductData → MLSpectrumData` is inhabited at `m = 2`. -/
noncomputable def mlSpectrumDataTwo : MLSpectrumData 2 :=
  (mlZeroDataTwo.toProductData exists_growth_two).toData

end NewtonBoundary
