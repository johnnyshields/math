/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import EdreiClass.NoEscape

/-!
# The coefficient bridge of `lem:no-escape`, and the `γ = 0` branch

Formalizes `shields-2026-edrei-spectral-classification.tex`, §7 «Meromorphic exterior
asymptotics» (`subsec:asymptotic-nonomission`, `lem:no-escape`, `eq:fAC`, `eq:level`).

`EdreiClass.NoEscape` closes the analytic half of `lem:no-escape`: at `γ > 0` outright
(`no_escape_of_gamma_pos`), and at `γ = 0` down to `exists_poly_of_minimalType`, which
turns a finite zero count into a polynomial `P` with `A + qC = P` as functions.  What
that leaves is the arithmetic step the paper takes next — "comparing Taylor coefficients
above `deg P` gives `(-1)^m e_m(α) + q e_m(β) = 0` for all large `m`" — and it is closed
here.

## The bridge

`P` is a polynomial and `A + qC` an entire function; the identification of one's
coefficients with the other's Taylor coefficients is elementary and needs no complex
analysis at all:

* `iteratedDeriv_eval_zero` — `iteratedDeriv n (P.eval) 0 = n! · P.coeff n`, from
  `Polynomial.coeff_iterate_derivative` at `m = 0` and `Nat.descFactorial_self`.
* `iteratedDeriv_add_of_differentiable` — additivity of `iteratedDeriv` for entire
  summands.  Mathlib's `iteratedFDeriv` additivity is stated for `ContDiff`; over `ℂ` the
  induction through `iteratedDeriv_succ'` and `Differentiable.deriv` is two lines and
  avoids the smoothness detour entirely.
* `coeff_eq_taylor` — the two combined: the coefficients of `P` are the Taylor
  coefficients of `A + qC`.

## `lem:no-escape` at `γ = 0`

* `no_escape_of_gamma_zero` — **both parameter families infinite.**  An entire `A + qC` of
  minimal exponential type whose Taylor coefficients are `(-1)^m e_m(α)` and `e_m(β)`,
  with `e_m(α) > 0` and `e_m(β) ≥ 0` from some index on, has infinitely many zeros.
* `eq_zero_of_gamma_zero` — **only the pole family infinite.**  Then a finite zero count
  forces `q = 0`, which `lem:no-escape` excludes by hypothesis.
* `infinite_setOf_root_of_gamma_zero` — the two packaged as the lemma states it.

The hypothesis `0 < e_m(α)` for all large `m` **is** the nonrationality of `D` written in
coefficients, and it is load-bearing rather than technical: with `γ = 0` and finitely many
parameters `A + qC` is a polynomial with finitely many zeros, so the conclusion of
`lem:no-escape` is false there — which is why the lemma assumes `D` nonrational.  This is
also why the finite-parameter symbol of `Rigidity.numerA`/`Rigidity.denomC` cannot
instantiate these theorems, and no claim below says it can.

## What the coefficients are

`esymmFin` is the elementary symmetric function of a finite family, and
`iteratedDeriv_numerA_zero`, `iteratedDeriv_denomC_zero` compute the Taylor coefficients
of `eq:fAC`'s two factors at `γ = 0`:

  `iteratedDeriv m A 0 = m! · (-1)^m e_m(α)`,   `iteratedDeriv m C 0 = m! · e_m(β)`,

which is Vieta in the form `eq:fAC` writes its products.  These fix the meaning of the
`ea`, `eb` hypotheses above; the canonical products of the paper are their limits, and the
infinite-product convergence is the one input not formalized here.

`scripts/verify_no_escape_gamma_zero.py` checks the coefficient identifications, the
`m! · coeff` derivative relation, the two-index elimination of `q`, and that finitely many
parameters really do leave finitely many zeros.

Sorry-free.
-/

open Set Filter Topology

namespace EdreiClass

namespace NoEscapeCoeff

/-! ## Taylor coefficients of a polynomial function -/

/-- Iterated differentiation of a polynomial *function* is polynomial differentiation. -/
theorem iteratedDeriv_eval (P : Polynomial ℂ) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ => P.eval z) = fun z => (Polynomial.derivative^[n] P).eval z := by
  induction n generalizing P with
  | zero => simp
  | succ n ih =>
    have hd : deriv (fun z : ℂ => P.eval z) = fun z => P.derivative.eval z :=
      funext fun z => P.deriv
    rw [iteratedDeriv_succ', hd, ih P.derivative, Function.iterate_succ_apply]

/-- **The Taylor coefficients of a polynomial function are its coefficients.**
`iteratedDeriv n (P.eval) 0 = n! · P.coeff n`. -/
theorem iteratedDeriv_eval_zero (P : Polynomial ℂ) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ => P.eval z) 0 = (Nat.factorial n : ℂ) * P.coeff n := by
  rw [iteratedDeriv_eval]
  change (Polynomial.derivative^[n] P).eval 0 = _
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
  simp [Nat.descFactorial_self, nsmul_eq_mul]

/-- Additivity of `iteratedDeriv` for entire summands.  Mathlib states the `iteratedFDeriv`
version under `ContDiff`; over `ℂ` differentiability is inherited by the derivative, so the
induction through `iteratedDeriv_succ'` needs nothing more. -/
theorem iteratedDeriv_add_of_differentiable :
    ∀ (n : ℕ) {f g : ℂ → ℂ}, Differentiable ℂ f → Differentiable ℂ g →
      iteratedDeriv n (fun z => f z + g z) = fun z => iteratedDeriv n f z + iteratedDeriv n g z
  | 0, _, _, _, _ => by simp
  | n + 1, f, g, hf, hg => by
    have hd : deriv (fun z => f z + g z) = fun z => deriv f z + deriv g z :=
      funext fun z => deriv_add (hf z) (hg z)
    rw [iteratedDeriv_succ', hd,
      iteratedDeriv_add_of_differentiable n hf.deriv hg.deriv]
    funext z
    rw [iteratedDeriv_succ', iteratedDeriv_succ']

/-- **The coefficient bridge.**  If the entire function `A + qC` is the polynomial
function `P`, then the coefficients of `P` are the Taylor coefficients of `A + qC`. -/
theorem coeff_eq_taylor {A C : ℂ → ℂ} (hA : Differentiable ℂ A) (hC : Differentiable ℂ C)
    {q : ℂ} {P : Polynomial ℂ} (hP : ∀ z, A z + q * C z = P.eval z) (m : ℕ) :
    (Nat.factorial m : ℂ) * P.coeff m = iteratedDeriv m A 0 + q * iteratedDeriv m C 0 := by
  have hfun : (fun z => A z + q * C z) = fun z : ℂ => P.eval z := funext hP
  have h1 : iteratedDeriv m (fun z => A z + q * C z) 0 = (Nat.factorial m : ℂ) * P.coeff m := by
    rw [hfun, iteratedDeriv_eval_zero]
  have h2 : iteratedDeriv m (fun z => A z + q * C z) 0
      = iteratedDeriv m A 0 + q * iteratedDeriv m C 0 := by
    rw [iteratedDeriv_add_of_differentiable m hA (hC.const_mul q)]
    simp [iteratedDeriv_const_mul_field]
  rw [← h1, h2]

/-- The coefficients of `P`, read off the Taylor coefficients of `eq:fAC`: `A` has
`m`-th coefficient `(-1)^m e_m(α)` and `C` has `e_m(β)`. -/
theorem coeff_eq_esymm {A C : ℂ → ℂ} (hA : Differentiable ℂ A) (hC : Differentiable ℂ C)
    {ea eb : ℕ → ℝ} {q : ℂ}
    (hAc : ∀ m, iteratedDeriv m A 0 = (Nat.factorial m : ℂ) * ((-1) ^ m * (ea m : ℂ)))
    (hCc : ∀ m, iteratedDeriv m C 0 = (Nat.factorial m : ℂ) * (eb m : ℂ))
    {P : Polynomial ℂ} (hP : ∀ z, A z + q * C z = P.eval z) (m : ℕ) :
    P.coeff m = (-1) ^ m * (ea m : ℂ) + q * (eb m : ℂ) := by
  have hfac : ((Nat.factorial m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h := coeff_eq_taylor hA hC hP m
  rw [hAc m, hCc m] at h
  field_simp at h
  linear_combination h

/-! ## `lem:no-escape` at `γ = 0` -/

/-- **`lem:no-escape`, the finite-zero half, for `γ = 0` with both families infinite.**
`NoEscape.exists_poly_of_minimalType` turns a finite zero count into `A + qC = P`, the
bridge above turns the coefficients of `P` into `(-1)^m e_m(α) + q e_m(β)`, and those
vanish above `deg P`, which `no_escape_coefficients` refutes.

The positivity `0 < ea m` for all large `m` is nonrationality of `D` in coefficient form:
with finitely many parameters and `γ = 0` the function `A + qC` really is a polynomial and
really does have finitely many zeros. -/
theorem no_escape_of_gamma_zero {A C : ℂ → ℂ} (hA : Differentiable ℂ A)
    (hC : Differentiable ℂ C) {ea eb : ℕ → ℝ} {q : ℂ} {M : ℕ} {s : Finset ℂ}
    (hAc : ∀ m, iteratedDeriv m A 0 = (Nat.factorial m : ℂ) * ((-1) ^ m * (ea m : ℂ)))
    (hCc : ∀ m, iteratedDeriv m C 0 = (Nat.factorial m : ℂ) * (eb m : ℂ))
    (hea : ∀ m, M ≤ m → 0 < ea m) (heb : ∀ m, M ≤ m → 0 ≤ eb m)
    (hs : ∀ z : ℂ, A z + q * C z = 0 → z ∈ s)
    (hmin : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ z, ‖A z + q * C z‖ ≤ K * Real.exp (ε * ‖z‖)) :
    False := by
  obtain ⟨P, hP⟩ :=
    NoEscape.exists_poly_of_minimalType (hA.add (hC.const_mul q)) hs hmin
  refine no_escape_coefficients (q := q) (M := max M (P.natDegree + 1))
    (fun m hm => hea m (le_of_max_le_left hm)) (fun m hm => heb m (le_of_max_le_left hm))
    (fun m hm => ?_)
  rw [← coeff_eq_esymm hA hC hAc hCc hP m]
  exact P.coeff_eq_zero_of_natDegree_lt (by omega)

/-- **`lem:no-escape`, the finite-zero half, for `γ = 0` with only the pole family
infinite.**  The relation reduces to `q e_m(β) = 0`, so a finite zero count forces `q = 0`
— the case `lem:no-escape` excludes by hypothesis. -/
theorem eq_zero_of_gamma_zero {A C : ℂ → ℂ} (hA : Differentiable ℂ A)
    (hC : Differentiable ℂ C) {ea eb : ℕ → ℝ} {q : ℂ} {M : ℕ} {s : Finset ℂ}
    (hAc : ∀ m, iteratedDeriv m A 0 = (Nat.factorial m : ℂ) * ((-1) ^ m * (ea m : ℂ)))
    (hCc : ∀ m, iteratedDeriv m C 0 = (Nat.factorial m : ℂ) * (eb m : ℂ))
    (hea : ∀ m, M ≤ m → ea m = 0) (heb : ∀ m, M ≤ m → 0 < eb m)
    (hs : ∀ z : ℂ, A z + q * C z = 0 → z ∈ s)
    (hmin : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ z, ‖A z + q * C z‖ ≤ K * Real.exp (ε * ‖z‖)) :
    q = 0 := by
  obtain ⟨P, hP⟩ :=
    NoEscape.exists_poly_of_minimalType (hA.add (hC.const_mul q)) hs hmin
  refine eq_zero_of_esymm_pos (M := max M (P.natDegree + 1))
    (fun m hm => heb m (le_of_max_le_left hm)) (fun m hm => ?_)
  have hcoeff : P.coeff m = (-1) ^ m * (ea m : ℂ) + q * (eb m : ℂ) :=
    coeff_eq_esymm hA hC hAc hCc hP m
  rw [hea m (le_of_max_le_left hm), P.coeff_eq_zero_of_natDegree_lt (by omega)] at hcoeff
  simpa using hcoeff.symm

/-- **`lem:no-escape` at `γ = 0`**, as the paper states it: the level equation
`A(t) + qC(t) = 0` of `eq:level` has infinitely many solutions. -/
theorem infinite_setOf_root_of_gamma_zero {A C : ℂ → ℂ} (hA : Differentiable ℂ A)
    (hC : Differentiable ℂ C) {ea eb : ℕ → ℝ} {q : ℂ} {M : ℕ}
    (hAc : ∀ m, iteratedDeriv m A 0 = (Nat.factorial m : ℂ) * ((-1) ^ m * (ea m : ℂ)))
    (hCc : ∀ m, iteratedDeriv m C 0 = (Nat.factorial m : ℂ) * (eb m : ℂ))
    (hea : ∀ m, M ≤ m → 0 < ea m) (heb : ∀ m, M ≤ m → 0 ≤ eb m)
    (hmin : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ z, ‖A z + q * C z‖ ≤ K * Real.exp (ε * ‖z‖)) :
    {z : ℂ | A z + q * C z = 0}.Infinite := by
  intro hfin
  exact no_escape_of_gamma_zero hA hC hAc hCc hea heb (s := hfin.toFinset)
    (fun z hz => hfin.mem_toFinset.mpr hz) hmin

/-! ## The Taylor coefficients of `eq:fAC` -/

/-- The `m`-th elementary symmetric function of a finite family.  Zero for `m` above the
number of parameters, which is exactly why a finite family cannot satisfy the positivity
hypothesis of `no_escape_of_gamma_zero`. -/
noncomputable def esymmFin {n : ℕ} (a : Fin n → ℝ) (m : ℕ) : ℝ :=
  ∑ t ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)), ∏ i ∈ t, a i

/-- Vieta in the form `eq:fAC` writes its denominator: the `m`-th coefficient of
`∏(1 + a_i X)` is `e_m(a)`. -/
theorem coeff_prod_one_add {ι : Type*} (s : Finset ι) (a : ι → ℂ) (m : ℕ) :
    (∏ i ∈ s, (1 + Polynomial.C (a i) * Polynomial.X)).coeff m
      = ∑ t ∈ Finset.powersetCard m s, ∏ i ∈ t, a i := by
  classical
  have hcomm : (fun i => (1 : Polynomial ℂ) + Polynomial.C (a i) * Polynomial.X)
      = fun i => Polynomial.C (a i) * Polynomial.X + 1 := funext fun i => add_comm _ _
  have hprod : ∏ i ∈ s, (1 + Polynomial.C (a i) * Polynomial.X)
      = ∑ t ∈ s.powerset, Polynomial.C (∏ i ∈ t, a i) * Polynomial.X ^ t.card := by
    rw [hcomm, Finset.prod_add]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, ← map_prod,
      Finset.prod_const]
  rw [hprod, Polynomial.finsetSum_coeff, Finset.powersetCard_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  by_cases h : t.card = m
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right fun hc : m = t.card => h hc.symm]

/-- Vieta in the form `eq:fAC` writes its numerator: the `m`-th coefficient of
`∏(1 - a_i X)` is `(-1)^m e_m(a)`. -/
theorem coeff_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℂ) (m : ℕ) :
    (∏ i ∈ s, (1 - Polynomial.C (a i) * Polynomial.X)).coeff m
      = (-1) ^ m * ∑ t ∈ Finset.powersetCard m s, ∏ i ∈ t, a i := by
  classical
  have hneg : ∏ i ∈ s, (1 - Polynomial.C (a i) * Polynomial.X)
      = ∏ i ∈ s, (1 + Polynomial.C (-a i) * Polynomial.X) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_neg]; ring
  rw [hneg, coeff_prod_one_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_powersetCard] at ht
  have hstep : ∀ i, -a i = (-1 : ℂ) * a i := fun i => by ring
  rw [← ht.2]
  simp only [hstep, Finset.prod_mul_distrib, Finset.prod_const]

/-- `eq:fAC` at `γ = 0`: the numerator is the polynomial `∏(1 - α_i X)`. -/
theorem numerA_eq_eval {a : ℕ} (α : Fin a → ℝ) (z : ℂ) :
    Rigidity.numerA 0 α z
      = (∏ i, (1 - Polynomial.C ((α i : ℂ)) * Polynomial.X)).eval z := by
  simp [Rigidity.numerA, Polynomial.eval_prod]

/-- `eq:fAC`: the denominator is the polynomial `∏(1 + β_j X)`. -/
theorem denomC_eq_eval {b : ℕ} (β : Fin b → ℝ) (z : ℂ) :
    Rigidity.denomC β z
      = (∏ j, (1 + Polynomial.C ((β j : ℂ)) * Polynomial.X)).eval z := by
  simp [Rigidity.denomC, Polynomial.eval_prod]

/-- **The Taylor coefficients of the numerator of `eq:fAC` at `γ = 0`**:
`iteratedDeriv m A 0 = m! · (-1)^m e_m(α)`.  This is the hypothesis shape
`no_escape_of_gamma_zero` consumes, with `e_m` made explicit. -/
theorem iteratedDeriv_numerA_zero {a : ℕ} (α : Fin a → ℝ) (m : ℕ) :
    iteratedDeriv m (Rigidity.numerA 0 α) 0
      = (Nat.factorial m : ℂ) * ((-1) ^ m * ((esymmFin α m : ℝ) : ℂ)) := by
  have hfun : Rigidity.numerA 0 α
      = fun z : ℂ => (∏ i, (1 - Polynomial.C ((α i : ℂ)) * Polynomial.X)).eval z :=
    funext (numerA_eq_eval α)
  rw [hfun, iteratedDeriv_eval_zero, coeff_prod_one_sub, esymmFin]
  norm_cast

/-- **The Taylor coefficients of the denominator of `eq:fAC`**:
`iteratedDeriv m C 0 = m! · e_m(β)`. -/
theorem iteratedDeriv_denomC_zero {b : ℕ} (β : Fin b → ℝ) (m : ℕ) :
    iteratedDeriv m (Rigidity.denomC β) 0 = (Nat.factorial m : ℂ) * ((esymmFin β m : ℝ) : ℂ) := by
  have hfun : Rigidity.denomC β
      = fun z : ℂ => (∏ j, (1 + Polynomial.C ((β j : ℂ)) * Polynomial.X)).eval z :=
    funext (denomC_eq_eval β)
  rw [hfun, iteratedDeriv_eval_zero, coeff_prod_one_add, esymmFin]
  norm_cast

/-- The finite-parameter symbol cannot instantiate `no_escape_of_gamma_zero`, and the
obstruction is not incidental: `e_m(α) = 0` for every `m` above the number of parameters.
At `γ = 0` such a `D` is rational, `A + qC` is a polynomial, and the conclusion of
`lem:no-escape` is false. -/
theorem esymmFin_eq_zero_of_lt {n : ℕ} (a : Fin n → ℝ) {m : ℕ} (hm : n < m) :
    esymmFin a m = 0 := by
  rw [esymmFin, Finset.powersetCard_eq_empty.mpr (by simpa using hm), Finset.sum_empty]

/-- The smallest instance of `iteratedDeriv_numerA_zero`, as a non-vacuity witness: with a
single parameter `A(t) = 1 - αt`, whose first Taylor coefficient is `-α`. -/
example (α : ℝ) : iteratedDeriv 1 (Rigidity.numerA 0 (fun _ : Fin 1 => α)) 0 = -(α : ℂ) := by
  rw [iteratedDeriv_numerA_zero]
  simp [esymmFin, Finset.powersetCard_one]

end NoEscapeCoeff

/-! ## Axiom footprint

The guards of `EdreiClass.AxiomCheck` for the declarations of this module. -/

/-- info: 'EdreiClass.NoEscapeCoeff.iteratedDeriv_eval_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoEscapeCoeff.iteratedDeriv_eval_zero

/--
info: 'EdreiClass.NoEscapeCoeff.iteratedDeriv_add_of_differentiable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms NoEscapeCoeff.iteratedDeriv_add_of_differentiable

/-- info: 'EdreiClass.NoEscapeCoeff.coeff_eq_taylor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoEscapeCoeff.coeff_eq_taylor

/-- info: 'EdreiClass.NoEscapeCoeff.no_escape_of_gamma_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoEscapeCoeff.no_escape_of_gamma_zero

/-- info: 'EdreiClass.NoEscapeCoeff.eq_zero_of_gamma_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoEscapeCoeff.eq_zero_of_gamma_zero

/-- info: 'EdreiClass.NoEscapeCoeff.infinite_setOf_root_of_gamma_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoEscapeCoeff.infinite_setOf_root_of_gamma_zero

/-- info: 'EdreiClass.NoEscapeCoeff.coeff_prod_one_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoEscapeCoeff.coeff_prod_one_add

/-- info: 'EdreiClass.NoEscapeCoeff.coeff_prod_one_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoEscapeCoeff.coeff_prod_one_sub

/-- info: 'EdreiClass.NoEscapeCoeff.iteratedDeriv_numerA_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoEscapeCoeff.iteratedDeriv_numerA_zero

/-- info: 'EdreiClass.NoEscapeCoeff.iteratedDeriv_denomC_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoEscapeCoeff.iteratedDeriv_denomC_zero

end EdreiClass
