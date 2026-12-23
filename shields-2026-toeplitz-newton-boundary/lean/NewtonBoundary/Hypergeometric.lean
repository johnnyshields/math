/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.MittagLefflerZeros
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# `eq:Phi-hypergeom`: the transverse profile is a generalized hypergeometric function

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, §3 (`sec:profiles`), `thm:ML-spectrum`,
`eq:Phi-hypergeom`:
\[ \Phi_m(\lambda) = {}_0F_{m-1}\Bigl(;1+\tfrac1m,\ldots,2-\tfrac1m;-\tfrac{\lambda}{m^m}\Bigr). \]

## The Gamma-function detour is not needed

The paper derives this from Gauss's multiplication formula
`Γ(mz) = (2π)^{(1-m)/2} m^{mz-1/2} ∏_{l<m} Γ(z + l/m)`, which Mathlib does not have — it carries
the `k = 2` duplication formula only, with the general case an explicit TODO in
`Analysis/SpecialFunctions/Gamma/BohrMollerup.lean`.

At the arguments this identity is used at, the multiplication formula is a statement about
**factorials**, and the transcendental constants cancel before they are ever needed.  What has to
be shown is
\[ (mj+m-1)! = (m-1)!\; m^{mj}\; j!\;\prod_{l=1}^{m-1}\Bigl(1+\tfrac lm\Bigr)_j, \]
and both sides are the same finite product `∏(m + l + mi)` over `0 ≤ l < m`, `0 ≤ i < j`,
reindexed by `(l,i) ↦ mi + l`.  So `eq:Phi-hypergeom` is a reindexing of a finite product, and
carries no analytic content at all.

## Main results

* `prod_range_mul_eq_prod_prod` — the reindexing.
* `factorial_mul_prod_range_add` — a rising product as a ratio of factorials.
* `factorial_mul_eq` — the displayed factorial identity, cast to `ℂ`.
* `Phi_eq_hyper0F` — `eq:Phi-hypergeom`.
* `mlHyperParam_zero`, `mlHyperParam_last` — the parameter list runs from `1 + 1/m` to `2 - 1/m`.

## Tags

hypergeometric function, Mittag-Leffler function, Gauss multiplication, Pochhammer
-/

namespace NewtonBoundary

open Finset

/-! ## Rising factorials -/

/-- `(ascPochhammer R n).eval r = r(r+1)⋯(r+n-1)`.  Mathlib carries the descending counterpart
`descPochhammer_eval_eq_prod_range` and not this one. -/
theorem ascPochhammer_eval_eq_prod_range {R : Type*} [CommRing R] (n : ℕ) (r : R) :
    (ascPochhammer R n).eval r = ∏ i ∈ range n, (r + i) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ascPochhammer_succ_right, ih, ← Finset.prod_range_succ]

/-- `∏_{i<j}(i+1) = j!`, in `ℂ`. -/
theorem prod_range_add_one_eq_factorial (j : ℕ) :
    ∏ i ∈ range j, ((i : ℂ) + 1) = (Nat.factorial j : ℂ) := by
  exact_mod_cast Finset.prod_range_add_one_eq_factorial j

/-- A rising product from `m` is a ratio of factorials: `(m-1)!∏_{i<N}(m+i) = (m+N-1)!`. -/
theorem factorial_mul_prod_range_add {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    Nat.factorial (m - 1) * ∏ i ∈ range N, (m + i) = Nat.factorial (m + N - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih]
    have hpos : m + N ≠ 0 := by omega
    have heq : m + (N + 1) - 1 = m + N := by omega
    rw [heq, ← Nat.mul_factorial_pred hpos, mul_comm]

/-- **The reindexing.**  `∏_{i<mj}(m+i) = ∏_{l<m}∏_{i<j}(m+l+mi)`: the map `(l,i) ↦ mi+l` is a
bijection of `[0,m)×[0,j)` onto `[0,mj)`.  This is the whole content of the multiplication
formula at these arguments. -/
theorem prod_range_mul_eq_prod_prod (m j : ℕ) :
    ∏ i ∈ range (m * j), (m + i) = ∏ l ∈ range m, ∏ i ∈ range j, (m + l + m * i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hmul : m * (j + 1) = m * j + m := by ring
    rw [hmul, Finset.prod_range_add, ih]
    have hR : ∏ l ∈ range m, ∏ i ∈ range (j + 1), (m + l + m * i)
        = (∏ l ∈ range m, ∏ i ∈ range j, (m + l + m * i)) * ∏ l ∈ range m, (m + l + m * j) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun l _ => Finset.prod_range_succ _ _
    rw [hR]
    congr 1
    exact Finset.prod_congr rfl fun l _ => by ring

/-! ## The parameter list -/

/-- The parameter list of `eq:Phi-hypergeom`: `b_l = 1 + (l+1)/m`, running over
`1 + 1/m, 1 + 2/m, …, 1 + (m-1)/m = 2 - 1/m`. -/
noncomputable def mlHyperParam (m : ℕ) (l : Fin (m - 1)) : ℂ := 1 + ((l : ℕ) + 1 : ℂ) / m

theorem mlHyperParam_zero {m : ℕ} (h : (0 : ℕ) < m - 1) :
    mlHyperParam m ⟨0, h⟩ = 1 + 1 / m := by
  simp [mlHyperParam]

theorem mlHyperParam_last {m : ℕ} (hm : 2 ≤ m) (h : m - 2 < m - 1) :
    mlHyperParam m ⟨m - 2, h⟩ = 2 - 1 / m := by
  have hm0 : (m : ℂ) ≠ 0 := by simp only [ne_eq, Nat.cast_eq_zero]; omega
  have hcast : ((m - 2 : ℕ) : ℂ) = (m : ℂ) - 2 := by
    have h2 : (2 : ℕ) ≤ m := hm
    push_cast [Nat.cast_sub h2]
    ring
  rw [mlHyperParam, hcast]
  field_simp
  ring

/-! ## The factorial identity -/

/-- **The multiplication formula at integer arguments.**  Cast to `ℂ`,
`(mj+m-1)! = (m-1)! · m^{mj} · j! · ∏_{l<m-1}(1+(l+1)/m)_j`.  Both sides are `∏(m+l+mi)`. -/
theorem factorial_mul_eq {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    (Nat.factorial (m * j + m - 1) : ℂ)
      = (Nat.factorial (m - 1) : ℂ) * (m : ℂ) ^ (m * j) * (Nat.factorial j : ℂ)
        * ∏ l : Fin (m - 1), (ascPochhammer ℂ j).eval (mlHyperParam m l) := by
  have hm0 : (m : ℂ) ≠ 0 := by simp only [ne_eq, Nat.cast_eq_zero]; omega
  -- The natural-number identity.
  have hnat : Nat.factorial (m * j + m - 1)
      = Nat.factorial (m - 1) * ∏ l ∈ range m, ∏ i ∈ range j, (m + l + m * i) := by
    rw [← prod_range_mul_eq_prod_prod m j, factorial_mul_prod_range_add hm (m * j)]
    congr 1
    omega
  -- Pull one factor `m` out of each of the `mj` terms.
  have hpull : ∀ l i : ℕ, ((m : ℂ) + l + m * i) = (m : ℂ) * (1 + (l : ℂ) / m + i) := by
    intro l i
    field_simp
  have hB : ∏ l ∈ range m, ∏ i ∈ range j, ((m : ℂ) + l + m * i)
      = (m : ℂ) ^ (m * j) * ∏ l ∈ range m, ∏ i ∈ range j, (1 + (l : ℂ) / m + i) := by
    calc ∏ l ∈ range m, ∏ i ∈ range j, ((m : ℂ) + l + m * i)
        = ∏ l ∈ range m, ∏ i ∈ range j, ((m : ℂ) * (1 + (l : ℂ) / m + i)) := by
          simp_rw [hpull]
      _ = ∏ l ∈ range m, ((m : ℂ) ^ j * ∏ i ∈ range j, (1 + (l : ℂ) / m + i)) := by
          refine Finset.prod_congr rfl fun l _ => ?_
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      _ = ((m : ℂ) ^ j) ^ m * ∏ l ∈ range m, ∏ i ∈ range j, (1 + (l : ℂ) / m + i) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      _ = (m : ℂ) ^ (m * j) * ∏ l ∈ range m, ∏ i ∈ range j, (1 + (l : ℂ) / m + i) := by
          rw [← pow_mul, mul_comm j m]
  -- Split off the `l = 0` factor, which is `j!`.
  have hC : ∏ l ∈ range m, ∏ i ∈ range j, (1 + (l : ℂ) / m + i)
      = (∏ l ∈ range (m - 1), ∏ i ∈ range j, (1 + ((l : ℂ) + 1) / m + i))
        * (Nat.factorial j : ℂ) := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Finset.prod_range_succ']
    simp only [Nat.add_sub_cancel]
    congr 1
    · exact Finset.prod_congr rfl fun l _ =>
        Finset.prod_congr rfl fun i _ => by push_cast; ring
    · rw [← prod_range_add_one_eq_factorial j]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Nat.cast_zero, zero_div, add_zero]
      ring
  -- Recognize the surviving double product as the rising factorials of the parameters.
  have hD : ∏ l : Fin (m - 1), (ascPochhammer ℂ j).eval (mlHyperParam m l)
      = ∏ l ∈ range (m - 1), ∏ i ∈ range j, (1 + ((l : ℂ) + 1) / m + i) := by
    rw [← Fin.prod_univ_eq_prod_range
      (fun l : ℕ => ∏ i ∈ range j, (1 + ((l : ℂ) + 1) / m + i)) (m - 1)]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [ascPochhammer_eval_eq_prod_range, mlHyperParam]
  rw [hnat]
  push_cast
  rw [hB, hC, hD]
  ring

/-! ## `eq:Phi-hypergeom` -/

/-- The generalized hypergeometric function with no numerator parameters,
`₀F_q(;b_1,…,b_q;x) = ∑_{j≥0} x^j/\bigl((b_1)_j⋯(b_q)_j\,j!\bigr)`. -/
noncomputable def hyper0F {q : ℕ} (b : Fin q → ℂ) (x : ℂ) : ℂ :=
  ∑' j : ℕ, x ^ j / ((∏ l, (ascPochhammer ℂ j).eval (b l)) * (Nat.factorial j : ℂ))

/-- **`eq:Phi-hypergeom`.**  `Φ_m(λ) = ₀F_{m-1}(;1+1/m,…,2-1/m;-λ/m^m)`, termwise. -/
theorem Phi_eq_hyper0F {m : ℕ} (hm : 1 ≤ m) (lam : ℂ) :
    Phi m lam = hyper0F (mlHyperParam m) (-lam / (m : ℂ) ^ m) := by
  have hm0 : (m : ℂ) ≠ 0 := by simp only [ne_eq, Nat.cast_eq_zero]; omega
  rw [Phi, hyper0F, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  have hfacne : ((Nat.factorial (m * j + m - 1) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hjne : ((Nat.factorial j : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hm1ne : ((Nat.factorial (m - 1) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hE := factorial_mul_eq hm j
  have hprodne : (∏ l, (ascPochhammer ℂ j).eval (mlHyperParam m l)) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hE
    exact hfacne hE
  have hpowne : ((m : ℂ)) ^ (m * j) ≠ 0 := pow_ne_zero _ hm0
  rw [hE, div_pow, ← pow_mul]
  field_simp

end NewtonBoundary
