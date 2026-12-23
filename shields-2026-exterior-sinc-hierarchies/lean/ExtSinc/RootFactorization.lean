/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.EmpiricalMeasure

/-!
# The Stieltjes transform of the empirical measure is a log-derivative

The proof of §8 `thm:global-staircase` of `../shields-2026-exterior-sinc-hierarchies.tex` turns on
one sentence: writing
\[
  D_{n,k}(z)=L_{n,k}z^k\prod_{j=1}^{n-k}\bigl(z-\rho^{(k)}_{n,j}\bigr),
\]
"the left side is the Stieltjes transform of `μ_{n,r}`", the left side being
`\frac1{n-k}(D_{n,k}'/D_{n,k}-k/z)`.  That is the identity proved here, for any Sturm family.

Its two halves are a factorization and an integration.  A member of a Sturm family has exactly as
many roots as its degree, each simple, so it *is* its leading coefficient times the product of its
linear factors — `eval_eq_leadingCoeff_mul_prod`, where the multiset of roots is identified with
the enumeration `sturmRoots` by nodup-and-same-members.  The logarithmic derivative of that
product is the sum of `(z - x_i)^{-1}`, and the empirical measure integrates any measurable
function to the normalized sum of its values, so the two agree.

Nothing here is asymptotic.  What §8 still needs is the *convergence* of the left side, which is
`thm:exterior-cluster` applied to `D_{n,k}'/D_{n,k}`; the identification of what is converging is
complete.

## Main results

* `roots_eq_map`, `eval_eq_leadingCoeff_mul_prod` — the member is its linear factors.
* `logDeriv_eval_eq_sum` — its logarithmic derivative is `∑_i (z - x_i)^{-1}`.
* `integral_empirical` — the empirical measure integrates to the normalized sum of values.
* `stieltjes_empirical_eq_logDeriv` — **the two are the same number**.

Sorry-free.
-/

open scoped ENNReal
open MeasureTheory Filter Topology

namespace ExtSinc

namespace SturmArray

open Polynomial

variable {Q : ℕ → Polynomial ℝ} {u v : ℝ}

/-! ### The member is its linear factors -/

theorem roots_nodup (h : IsSturmFamily Q u v) (m : ℕ) : (Q m).roots.Nodup := by
  classical
  refine Multiset.nodup_iff_count_le_one.mpr fun a => ?_
  rw [Polynomial.count_roots]
  by_cases ha : (Q m).IsRoot a
  · obtain ⟨i, rfl⟩ := (sturmRoots_spec h m).exhaust a ha
    exact le_of_eq ((sturmRoots_spec h m).simple i)
  · rw [Polynomial.rootMultiplicity_eq_zero ha]
    exact Nat.zero_le 1

/-- The roots of `Q m`, as a multiset, are the enumeration `sturmRoots`. -/
theorem roots_eq_map (h : IsSturmFamily Q u v) (m : ℕ) :
    (Q m).roots = Multiset.map (sturmRoots h m) Finset.univ.val := by
  classical
  refine (Multiset.Nodup.ext (roots_nodup h m) ?_).mpr fun a => ?_
  · exact Finset.univ.nodup.map (sturmRoots_spec h m).mono.injective
  · rw [Multiset.mem_map]
    constructor
    · intro ha
      obtain ⟨i, rfl⟩ := (sturmRoots_spec h m).exhaust a (Polynomial.isRoot_of_mem_roots ha)
      exact ⟨i, Finset.mem_univ_val i, rfl⟩
    · rintro ⟨i, -, rfl⟩
      exact Polynomial.mem_roots'.mpr ⟨h.ne_zero m, (sturmRoots_spec h m).isRoot i⟩

theorem leadingCoeff_ne_zero (h : IsSturmFamily Q u v) (m : ℕ) : (Q m).leadingCoeff ≠ 0 :=
  Polynomial.leadingCoeff_ne_zero.mpr (h.ne_zero m)

/-- **A Sturm member is its leading coefficient times its linear factors.**  It has as many roots
as its degree, so nothing is left over. -/
theorem eq_C_leadingCoeff_mul_prod (h : IsSturmFamily Q u v) (m : ℕ) :
    Q m = Polynomial.C (Q m).leadingCoeff
      * ∏ i : Fin m, (Polynomial.X - Polynomial.C (sturmRoots h m i)) := by
  have hcard : Multiset.card (Q m).roots = (Q m).natDegree := by
    rw [(sturmRoots_spec h m).card, h.degree m]
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  calc Q m = Polynomial.C (Q m).leadingCoeff
        * (Multiset.map (fun a => Polynomial.X - Polynomial.C a) (Q m).roots).prod := hfac.symm
    _ = Polynomial.C (Q m).leadingCoeff
        * ∏ i : Fin m, (Polynomial.X - Polynomial.C (sturmRoots h m i)) := by
        rw [roots_eq_map h m, Multiset.map_map]
        rfl

theorem eval_eq_leadingCoeff_mul_prod (h : IsSturmFamily Q u v) (m : ℕ) (z : ℝ) :
    (Q m).eval z = (Q m).leadingCoeff * ∏ i : Fin m, (z - sturmRoots h m i) := by
  conv_lhs => rw [eq_C_leadingCoeff_mul_prod h m]
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  simp

/-! ### Its logarithmic derivative -/

/-- **The logarithmic derivative is the sum over the roots**, which is what makes the paper's left
side a Stieltjes transform. -/
theorem logDeriv_eval_eq_sum (h : IsSturmFamily Q u v) (m : ℕ) {z : ℝ}
    (hz : ∀ i : Fin m, z ≠ sturmRoots h m i) :
    (Polynomial.derivative (Q m)).eval z / (Q m).eval z
      = ∑ i : Fin m, (z - sturmRoots h m i)⁻¹ := by
  have hsub : ∀ i : Fin m, z - sturmRoots h m i ≠ 0 := fun i => sub_ne_zero.mpr (hz i)
  have hprod : (∏ i : Fin m, (z - sturmRoots h m i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hsub i
  have hL := leadingCoeff_ne_zero h m
  have hQz : (Q m).eval z ≠ 0 := by
    rw [eval_eq_leadingCoeff_mul_prod h m]
    exact mul_ne_zero hL hprod
  -- Pass to the polynomial function and use the logarithmic derivative of a product.
  have hfun : (fun w : ℝ => (Q m).eval w)
      = fun w => (Q m).leadingCoeff * ∏ i : Fin m, (w - sturmRoots h m i) :=
    funext (eval_eq_leadingCoeff_mul_prod h m)
  have hdiff : ∀ i : Fin m, DifferentiableAt ℝ (fun w : ℝ => w - sturmRoots h m i) z := by
    intro i; fun_prop
  have hlogprod : logDeriv (fun w : ℝ => ∏ i : Fin m, (w - sturmRoots h m i)) z
      = ∑ i : Fin m, (z - sturmRoots h m i)⁻¹ := by
    rw [logDeriv_fun_prod (f := fun (i : Fin m) (w : ℝ) => w - sturmRoots h m i)
      (fun i _ => hsub i) (fun i _ => hdiff i)]
    exact Finset.sum_congr rfl fun i _ => by simp [logDeriv_apply]
  have hlogQ : logDeriv (fun w : ℝ => (Q m).eval w) z = ∑ i : Fin m, (z - sturmRoots h m i)⁻¹ := by
    rw [hfun, logDeriv_const_mul z _ hL, hlogprod]
  rw [logDeriv_apply, Polynomial.deriv] at hlogQ
  exact hlogQ

/-! ### The empirical measure integrates to the normalized sum -/

/-- Any measurable function integrates against the empirical measure to the normalized sum of its
values on the roots. -/
theorem integral_empirical (h : IsSturmFamily Q u v) (m : ℕ) {g : ℝ → ℝ}
    (hg : StronglyMeasurable g) :
    ∫ x, g (x : ℝ) ∂(empirical h m) = (m : ℝ)⁻¹ * ∑ i : Fin m, g (sturmRoots h m i) := by
  have hgs : StronglyMeasurable fun x : ↥(Set.Icc u v) => g (x : ℝ) :=
    hg.comp_measurable measurable_subtype_coe
  have hint : ∀ i : Fin m, Integrable (fun x : ↥(Set.Icc u v) => g (x : ℝ))
      (Measure.dirac (rootPoint h m i)) := fun i =>
    (integrable_dirac (by simp [enorm_lt_top]))
  rw [empirical, integral_smul_measure, integral_finsetSum_measure fun i _ => hint i]
  simp only [integral_dirac' _ _ hgs, rootPoint_coe, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul]

/-- The Stieltjes transform of a measure on the interval. -/
noncomputable def stieltjes {a b : ℝ} (μ : Measure ↥(Set.Icc a b)) (z : ℝ) : ℝ :=
  ∫ x, (z - (x : ℝ))⁻¹ ∂μ

theorem stieltjes_empirical (h : IsSturmFamily Q u v) (m : ℕ) (z : ℝ) :
    stieltjes (empirical h m) z = (m : ℝ)⁻¹ * ∑ i : Fin m, (z - sturmRoots h m i)⁻¹ :=
  integral_empirical h m ((measurable_const.sub measurable_id).inv).stronglyMeasurable

/-! ### The identification -/

/-- **Paper §8: the normalized logarithmic derivative *is* the Stieltjes transform of the
empirical measure.**  This is the sentence the proof of `thm:global-staircase` turns on, and it is
an identity at every level — nothing asymptotic enters.  What §8 still needs is the convergence of
the left side, which is `thm:exterior-cluster` applied to `D_{n,k}'/D_{n,k}`. -/
theorem stieltjes_empirical_eq_logDeriv (h : IsSturmFamily Q u v) (m : ℕ) {z : ℝ}
    (hz : ∀ i : Fin m, z ≠ sturmRoots h m i) :
    stieltjes (empirical h m) z
      = (m : ℝ)⁻¹ * ((Polynomial.derivative (Q m)).eval z / (Q m).eval z) := by
  rw [stieltjes_empirical, logDeriv_eval_eq_sum h m hz]

/-- Outside the interval every point is off the roots, so the identification applies there — which
is where the Stieltjes transform of a measure supported in `[u,v]` is taken. -/
theorem stieltjes_empirical_eq_logDeriv_of_gt (h : IsSturmFamily Q u v) (m : ℕ) {z : ℝ}
    (hz : v < z) :
    stieltjes (empirical h m) z
      = (m : ℝ)⁻¹ * ((Polynomial.derivative (Q m)).eval z / (Q m).eval z) :=
  stieltjes_empirical_eq_logDeriv h m fun i hzi =>
    absurd (hzi ▸ ((sturmRoots_spec h m).mem i).2) (lt_asymm hz)

/-! ### Axiom footprint -/

/--
info: 'ExtSinc.SturmArray.eq_C_leadingCoeff_mul_prod' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms eq_C_leadingCoeff_mul_prod

/--
info: 'ExtSinc.SturmArray.logDeriv_eval_eq_sum' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms logDeriv_eval_eq_sum

/--
info: 'ExtSinc.SturmArray.stieltjes_empirical_eq_logDeriv' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms stieltjes_empirical_eq_logDeriv

end SturmArray

end ExtSinc
