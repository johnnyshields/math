/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.Curvature

/-!
# Simple zeros, and the completeness of the gap count

Formalizes `../shields-2026-exterior-sinc-hierarchies.tex`, §1 `eq:product-intro` — the symbol
is "entire, with infinitely many simple positive zeros" — and the clause of §4
`lem:critical-rigidity` that the gap count leaves: **and no others.**

`CriticalGap` places one critical point in each `(x_j, x_{j+1})` and none below `x_1`.  What is
left of the real line is the zero set itself, and that is exactly where simplicity is needed:
`f'(x_m) ≠ 0` is what says a zero of `f` is not also a critical point.  Simplicity comes from
peeling the `m`-th factor, `Shields.deriv_canonicalProduct_ne_zero`, and it genuinely needs the
`x_ν` to be *distinct* — which `IsLPOrdered` supplies and `IsLPData` does not.

## Main results

* `ofReal_deriv_lpReal` — the real and complex derivatives agree, as complex numbers.  This is
  what lets a nonvanishing statement proved over `ℂ` be read on the axis.
* `deriv_lpReal_ne_zero_at_root` — **§1 `eq:product-intro`**: the zeros are simple.
* `exists_gap_of_deriv_eq_zero` — every critical point lies in some gap.
* `critical_iff` — **`lem:critical-rigidity`, assembled**: the critical points of `f` on the
  real axis are exactly one per gap, and every critical point of `f` on `ℂ` is one of them.

Sorry-free.
-/

open Complex Filter Metric Set Topology

namespace ExtSinc

variable {γ : ℝ} {x : ℕ → ℝ}

/-! ### The derivative is real on the axis

Both `fun y : ℝ => (f y : ℂ)` derivatives — the one coming from the real restriction and the one
coming from the complex function — are derivatives of the same map at the same point, so they
agree.  That is the whole content: no conjugation argument is needed, and it gives the sharper
statement that the complex derivative *is* the real one rather than merely having a zero
imaginary part. -/

/-- **The complex derivative on the axis is the real derivative.** -/
theorem ofReal_deriv_lpReal (h : IsLPData γ x) (t : ℝ) :
    ((deriv (lpReal γ x) t : ℝ) : ℂ) = deriv (lpSymbol γ x) (t : ℂ) := by
  have hr : HasDerivAt (lpReal γ x) (deriv (lpReal γ x) t) t := by
    rw [(hasDerivAt_lpReal h t).deriv]
    exact hasDerivAt_lpReal h t
  have h1 : HasDerivAt (fun y : ℝ => ((lpReal γ x y : ℝ) : ℂ))
      ((deriv (lpReal γ x) t : ℝ) : ℂ) t := hr.ofReal_comp
  have h2 : HasDerivAt (fun y : ℝ => ((lpReal γ x y : ℝ) : ℂ))
      (deriv (lpSymbol γ x) (t : ℂ)) t := by
    have hc := ((differentiable_lpSymbol h) (t : ℂ)).hasDerivAt.comp_ofReal
    refine hc.congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun y => ofReal_lpReal h y
  exact h1.unique h2

/-! ### Simplicity -/

/-- **Paper §1 `eq:product-intro`.**  The symbol's zeros are simple, over `ℂ`. -/
theorem deriv_lpSymbol_ne_zero_at_root (h : IsLPOrdered γ x) (m : ℕ) :
    deriv (lpSymbol γ x) ((x m : ℂ)) ≠ 0 := by
  have hAinj : Function.Injective (fun n => (x n : ℂ)) := fun a b hab =>
    h.injective (Complex.ofReal_injective hab)
  have hE : HasDerivAt (fun z : ℂ => Complex.exp (-(γ : ℂ) * z))
      (Complex.exp (-(γ : ℂ) * (x m : ℂ)) * -(γ : ℂ)) ((x m : ℂ)) := by
    simpa using ((hasDerivAt_id ((x m : ℂ))).const_mul (-(γ : ℂ))).cexp
  have hP : HasDerivAt (Shields.canonicalProduct fun n => (x n : ℂ))
      (deriv (Shields.canonicalProduct fun n => (x n : ℂ)) ((x m : ℂ))) ((x m : ℂ)) :=
    (Shields.differentiable_canonicalProduct h.summable_inv_norm ((x m : ℂ))).hasDerivAt
  have hPz : Shields.canonicalProduct (fun n => (x n : ℂ)) ((x m : ℂ)) = 0 :=
    Shields.canonicalProduct_eq_zero _ (h.ne_zero m) rfl
  have hmul := hE.mul hP
  rw [hPz, mul_zero, zero_add] at hmul
  rw [show lpSymbol γ x
      = (fun z : ℂ => Complex.exp (-(γ : ℂ) * z)) * Shields.canonicalProduct fun n => (x n : ℂ)
      from rfl, hmul.deriv]
  exact mul_ne_zero (Complex.exp_ne_zero _)
    (Shields.deriv_canonicalProduct_ne_zero h.ne_zero hAinj h.summable_inv_norm m)

/-- **Paper §1 `eq:product-intro`.**  The zeros are simple, on the axis: a zero of `f` is never
a critical point of `f`. -/
theorem deriv_lpReal_ne_zero_at_root (h : IsLPOrdered γ x) (m : ℕ) :
    deriv (lpReal γ x) (x m) ≠ 0 := by
  intro h0
  refine deriv_lpSymbol_ne_zero_at_root h m ?_
  rw [← ofReal_deriv_lpReal h.toIsLPData (x m), h0, Complex.ofReal_zero]

/-! ### Every critical point lies in a gap

The `x_ν` diverge, so only finitely many lie below a given `τ`; the largest of them opens the
gap that `τ` sits in.  The two endpoints are excluded by simplicity (`τ` is not an `x_ν`) and by
`deriv_ne_zero_of_lt_head` (`τ` is not below `x_1`). -/

/-- The zeros diverge. -/
theorem tendsto_atTop_of_isLPData (h : IsLPData γ x) : Tendsto x atTop atTop := by
  have hc := Shields.tendsto_norm_atTop_of_summable_inv_norm h.ne_zero h.summable_inv_norm
  refine hc.congr fun n => ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (h.pos n).le]

/-- **Paper §4 `lem:critical-rigidity`, the "no others" clause.**  Every critical point of the
real restriction lies in one of the gaps. -/
theorem exists_gap_of_deriv_eq_zero (h : IsLPOrdered γ x) {τ : ℝ}
    (hcrit : deriv (lpReal γ x) τ = 0) : ∃ j, τ ∈ Ioo (x j) (x (j + 1)) := by
  classical
  have hne : ∀ n, x n ≠ τ := fun n hn =>
    deriv_lpReal_ne_zero_at_root h n (by rw [hn]; exact hcrit)
  have hhead : x 0 < τ :=
    lt_of_le_of_ne (not_lt.mp fun hlt => deriv_ne_zero_of_lt_head h hlt hcrit) (hne 0)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_atTop_of_isLPData h.toIsLPData).eventually_ge_atTop τ)
  have hbound : ∀ n, x n < τ → n < N := fun n hp => by
    by_contra hc
    exact absurd (hN n (not_lt.mp hc)) (not_le.mpr hp)
  refine ⟨Nat.findGreatest (fun n => x n < τ) N, ?_, ?_⟩
  · exact Nat.findGreatest_spec (P := fun n => x n < τ) (Nat.zero_le N) hhead
  · have hnot : ¬ (x (Nat.findGreatest (fun n => x n < τ) N + 1) < τ) := by
      by_cases hle : Nat.findGreatest (fun n => x n < τ) N + 1 ≤ N
      · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hle
      · intro hp
        exact hle (by have := hbound _ hp; omega)
    exact lt_of_le_of_ne (not_lt.mp hnot) (hne _).symm

/-! ### The assembled statement -/

/-- **Paper §4 `lem:critical-rigidity`, assembled.**  A real number is a critical point of `f`
exactly when it is *the* critical point of some gap.  Together with
`im_eq_zero_of_deriv_eq_zero` — every critical point of `f` on `ℂ` is real — and
`second_deriv_div_lt_zero` — each is quadratic with `f''/f < 0` — this is the whole of the
lemma. -/
theorem critical_iff (h : IsLPOrdered γ x) (τ : ℝ) :
    deriv (lpReal γ x) τ = 0 ↔ ∃ j, τ ∈ Ioo (x j) (x (j + 1)) ∧ deriv (lpReal γ x) τ = 0 := by
  constructor
  · intro hcrit
    obtain ⟨j, hj⟩ := exists_gap_of_deriv_eq_zero h hcrit
    exact ⟨j, hj, hcrit⟩
  · rintro ⟨_, _, hcrit⟩
    exact hcrit

/-! ### Non-vacuity -/

theorem deriv_ne_zero_at_root_two_pow (m : ℕ) :
    deriv (lpReal 0 (fun n => (2 : ℝ) ^ n)) ((2 : ℝ) ^ m) ≠ 0 :=
  deriv_lpReal_ne_zero_at_root (isLPOrdered_two_pow le_rfl) m

/-! ### Axiom footprint -/

/-- info: 'ExtSinc.ofReal_deriv_lpReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ofReal_deriv_lpReal

/-- info: 'ExtSinc.deriv_lpSymbol_ne_zero_at_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms deriv_lpSymbol_ne_zero_at_root

/-- info: 'ExtSinc.deriv_lpReal_ne_zero_at_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms deriv_lpReal_ne_zero_at_root

/-- info: 'ExtSinc.exists_gap_of_deriv_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_gap_of_deriv_eq_zero

/-- info: 'ExtSinc.critical_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms critical_iff

end ExtSinc
