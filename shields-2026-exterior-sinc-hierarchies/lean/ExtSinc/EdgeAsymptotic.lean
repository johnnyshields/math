/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.EdgeMonotone

/-!
# From the supercritical asymptotic to the edge

`EdgeMonotone` reduces §7 `thm:hierarchy`'s confinement to two bounds on the edge, and isolates
the first as `edge_le_of_eventually_no_root`: eventual zero-freeness above `p` on every compact
interval bounds the edge by `p`.  This module closes the gap between that hypothesis and what
`lem:staircase-supercritical` of `../shields-2026-exterior-sinc-hierarchies.tex` actually
delivers, which is the asymptotic
\[
  D_{n,k}(p)=\mathcal A_k(p)\,\mathfrak R_k(p)^{-n}\bigl(1+O_J(q_J^n)\bigr)
\]
with `A_k` continuous and nonvanishing on `J`.

The step is elementary and uniform: on a compact `J` the continuous nonvanishing amplitude has a
positive minimum `δ`, so once `Cq^n < δ` the error cannot cancel the leading term anywhere on
`J` at once.  No estimate is refined here and no analysis is added — what the module does is make
the quantifiers line up, so that the *one* thing outstanding on this side of `thm:hierarchy` is
the asymptotic itself.

That asymptotic is geometric decay off a modulus gap, not a saddle-point estimate: `A_k` and
`R_k` come from `thm:exterior-cluster` (ii) and (iii), whose error is governed by the ratio of
consecutive solution moduli.  So the remaining work is the cluster machinery at the actual
staircase determinant, which is `ClusterWiring`'s direction, rather than any asymptotic method
Mathlib lacks.

## Main results

* `eventually_ne_zero_of_asymptotic` — one point: a nonzero leading term eventually dominates.
* `eventually_zero_free_of_uniform_asymptotic` — **uniformly on a compact set**, which is the
  quantifier order `lem:staircase-supercritical` states and `edge_le_of_eventually_no_root`
  consumes.
* `SturmArray.edge_le_of_eventually_zero_free` — the two joined.
* `staircase_positive_of_asymptotic` — and the whole chain for `P_{n,k}` at odd rank, ending at
  `cor:staircase-critical-positive`.

Sorry-free.
-/

open Filter Set Topology

namespace ExtSinc

/-! ### A nonzero leading term eventually dominates -/

private theorem tendsto_const_mul_pow {C q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun n : ℕ => C * q ^ n) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).const_mul C

/-- **At one point.**  If `D n` differs from `A · S n` by at most `Cq^n|S n|` with `A ≠ 0`, `q < 1`
and `S n ≠ 0`, then `D n` is eventually nonzero.  The scale `S n` cancels, so no growth
hypothesis on it is needed. -/
theorem eventually_ne_zero_of_asymptotic {D S : ℕ → ℝ} {A C q : ℝ} (hA : A ≠ 0)
    (hq : 0 ≤ q) (hq1 : q < 1) (hS : ∀ n, S n ≠ 0)
    (hasym : ∀ n, |D n - A * S n| ≤ C * q ^ n * |S n|) :
    ∀ᶠ n in atTop, D n ≠ 0 := by
  have hev : ∀ᶠ n in atTop, C * q ^ n < |A| :=
    (tendsto_const_mul_pow hq hq1).eventually (eventually_lt_nhds (abs_pos.mpr hA))
  filter_upwards [hev] with n hn h0
  have hSpos : 0 < |S n| := abs_pos.mpr (hS n)
  have hle : |A| * |S n| ≤ C * q ^ n * |S n| := by
    have : |A * S n| ≤ C * q ^ n * |S n| := by
      have := hasym n
      rwa [h0, zero_sub, abs_neg] at this
    rwa [abs_mul] at this
  exact absurd (le_of_mul_le_mul_right hle hSpos) (not_le.mpr hn)

/-- **Uniformly on a compact set.**  This is the quantifier order
`lem:staircase-supercritical` states — one `q_J` and one threshold for the whole interval — and it
is what `SturmArray.edge_le_of_eventually_no_root` consumes.  The amplitude's positive minimum on
the compact set is what makes the single threshold possible. -/
theorem eventually_zero_free_of_uniform_asymptotic {J : Set ℝ} (hJ : IsCompact J)
    (hJne : J.Nonempty) {D S : ℕ → ℝ → ℝ} {A : ℝ → ℝ} {C q : ℝ}
    (hAcont : ContinuousOn A J) (hA : ∀ p ∈ J, A p ≠ 0)
    (hq : 0 ≤ q) (hq1 : q < 1) (hS : ∀ n, ∀ p ∈ J, S n p ≠ 0)
    (hasym : ∀ n, ∀ p ∈ J, |D n p - A p * S n p| ≤ C * q ^ n * |S n p|) :
    ∀ᶠ n in atTop, ∀ p ∈ J, D n p ≠ 0 := by
  obtain ⟨p₀, hp₀, hmin⟩ := hJ.exists_isMinOn hJne hAcont.abs
  have hδ : 0 < |A p₀| := abs_pos.mpr (hA p₀ hp₀)
  have hev : ∀ᶠ n in atTop, C * q ^ n < |A p₀| :=
    (tendsto_const_mul_pow hq hq1).eventually (eventually_lt_nhds hδ)
  filter_upwards [hev] with n hn p hp h0
  have hSpos : 0 < |S n p| := abs_pos.mpr (hS n p hp)
  have hle : |A p| * |S n p| ≤ C * q ^ n * |S n p| := by
    have : |A p * S n p| ≤ C * q ^ n * |S n p| := by
      have := hasym n p hp
      rwa [h0, zero_sub, abs_neg] at this
    rwa [abs_mul] at this
  have hAp : |A p₀| ≤ |A p| := hmin hp
  exact absurd (hAp.trans (le_of_mul_le_mul_right hle hSpos)) (not_le.mpr hn)

/-! ### Joining it to the edge -/

namespace SturmArray

open Polynomial

variable {Q : ℕ → Polynomial ℝ} {u v : ℝ}

/-- Eventual zero-freeness on every compact `[a, v]` above `p` bounds the edge by `p`.  This is
`edge_le_of_eventually_no_root` with the hypothesis in the form
`lem:staircase-supercritical` states it — zero-freeness on a compact interval rather than
membership of an open one. -/
theorem edge_le_of_eventually_zero_free (h : IsSturmFamily Q u v) {p : ℝ}
    (hfree : ∀ a : ℝ, p < a → ∀ᶠ m in atTop, ∀ x ∈ Set.Icc a v, (Q m).eval x ≠ 0) :
    edge h ≤ p := by
  refine edge_le_of_eventually_no_root h fun a ha => ?_
  filter_upwards [hfree a ha] with m hm t ht htmem
  exact hm t ⟨htmem.1.le, htmem.2.le⟩ ht

end SturmArray

/-! ### The staircase array -/

open Polynomial in
/-- **The supercritical asymptotic closes `cor:staircase-critical-positive`.**  Given eventual
zero-freeness of `D_{n,k}` on every compact `[a, 1]` with `a > p` — which is
`lem:staircase-supercritical`'s conclusion, and which
`eventually_zero_free_of_uniform_asymptotic` produces from the asymptotic itself — the edge is at
most `p`, every parameter zero lies strictly below `p`, and `D_{n,k}(p) > 0` at every degree.

This is the upper half of `thm:hierarchy`'s confinement, complete apart from the asymptotic.  The
lower half, `p ≤ edge`, is `SturmArray.le_edge_of_tendsto_root` and needs the locally selected
edge zeros. -/
theorem staircase_positive_of_asymptotic {d : ℕ → ℝ} (hd0 : d 0 = 1) {k : ℕ} (hodd : Odd k)
    (hTN : ∀ j n : ℕ, ∀ r, MinorsNonneg r (symbolWindow d j n))
    (hposw : ∀ j n : ℕ, 0 < (symbolWindow d j n).det) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hfree : ∀ a : ℝ, p < a → ∀ᶠ n in atTop, ∀ x ∈ Set.Icc a (1 : ℝ),
      staircaseMinor x d k n ≠ 0) :
    (∀ n, k ≤ n → ∀ x ∈ (staircaseReduced d k n).roots, x < p)
      ∧ ∀ n, k ≤ n → 0 < staircaseMinor p d k n := by
  have hfam := (isStaircaseArray_of_staircase hd0 hodd hTN hposw).isSturmFamily hodd
  -- Transfer the zero-freeness to the shifted family, and from the minor to the reduced factor.
  have hfree' : ∀ a : ℝ, p < a → ∀ᶠ m in atTop, ∀ x ∈ Set.Icc a (1 : ℝ),
      (staircaseReduced d k (m + k)).eval x ≠ 0 := by
    intro a ha
    filter_upwards [(tendsto_add_atTop_nat k).eventually (hfree a ha)] with m hm x hx hzero
    refine hm x hx ?_
    rw [staircaseMinor_eq_eval d k (m + k) (Nat.le_add_left k m) x, hzero, mul_zero]
  have hedge : SturmArray.edge hfam ≤ p :=
    SturmArray.edge_le_of_eventually_zero_free hfam hfree'
  have hconf : ∀ n, k ≤ n → ∀ x ∈ (staircaseReduced d k n).roots, x < p := by
    intro n hn x hx
    refine SturmArray.roots_lt_edge hfam (n - k) x ?_ |>.trans_le hedge
    rw [Nat.sub_add_cancel hn]
    exact Polynomial.IsRoot.eq_zero (Polynomial.isRoot_of_mem_roots hx)
  exact ⟨hconf, (staircase_edge_iff hd0 hodd hTN hposw hp0 hp1).mp hconf⟩

/-! ### Axiom footprint -/

/--
info: 'ExtSinc.eventually_ne_zero_of_asymptotic' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms eventually_ne_zero_of_asymptotic

/--
info: 'ExtSinc.eventually_zero_free_of_uniform_asymptotic' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms eventually_zero_free_of_uniform_asymptotic

/--
info: 'ExtSinc.staircase_positive_of_asymptotic' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms staircase_positive_of_asymptotic

end ExtSinc
