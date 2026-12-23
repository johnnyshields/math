/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import EdreiClass.RootCount
import EdreiClass.RoucheCount

/-!
# The rank arithmetic of `lem:radial-rank`

Formalizes `shields-2026-edrei-spectral-classification.tex`, §7 «Meromorphic exterior
asymptotics» (`sec:exterior-asymptotics`, `lem:radial-rank`, `eq:radial-signs`, `eq:level`).

`Rigidity` proves the two steps `lem:radial-rank` draws from the rigidity lemmas of §7 — the
level function `g_c = A - cC` has a zero of multiplicity exactly two at a real critical point
`τ`, and no other point of `|t| = |τ|` carries the level `c` — and `RootCount` discharges the
`lem:circular-rigidity` hypothesis of the second for the finite-parameter symbol of `eq:fAC`.
This module is the *rank arithmetic* those two steps feed: the homotopy in the level and the
coalescence bookkeeping.

Everything is proved for the **finite-parameter** symbol of `eq:fAC`, as in `Rigidity`:
`A(t) = e^{-γt} ∏_{i<a}(1 - α_i t)`, `C(t) = ∏_{j<b}(1 + β_j t)`, `γ ≥ 0`, `α_i, β_j > 0`.

Proved:

* **`eq:radial-signs`.**  `sign_symbolFReal_pos` and `sign_symbolFReal_neg`:
  `sgn f(r) = (-1)^{Z(r)}` and `sgn f(-r) = (-1)^{P(r)}`, with `zeroCount` and `poleCount` the
  paper's `Z(r) = #\{i : α_i^{-1} < r\}` and `P(r) = #\{j : β_j^{-1} < r\}`.
  `zeroCount_eq_succ_of_crossing` and `poleCount_eq_succ_of_crossing` are the count's behavior
  across a single parameter crossing, and `symbolFReal_mul_neg_of_zero_crossing` reads the sign
  rule across one: `f` changes sign at each zero, which is the intermediate-value input to
  `lem:rank-critical-points`.

* **The circle extremum.**  `norm_lt_of_norm_eq_pos` and `norm_lt_of_norm_eq_neg`: on
  `|t| = r`, `|f|` is strictly minimal at `t = r` and strictly maximal at `t = -r`, stated
  cross-multiplied so no quotient appears.  This is the "`min_{|t|=τ}|f| = |f(τ)|`, attained
  only at `t = τ`" of the proof of `lem:radial-rank`, and it is `eq:angular-monotone` in
  integrated
  rather than differential form: the route is `RootCount.numerSq_mul_denomSq_lt`, so no
  trigonometry enters.

* **The homotopy in the level.**  `norm_mul_denomC_lt_pos` and `norm_numerA_lt_neg`: at a
  positive critical point `τ` with `c = f(τ) < 0`, every level `c'` with `c < c' < 0` has `c'C`
  strictly dominated by `A` at every point of `|t| = τ`; at a negative one, every level `c' < c`
  has `A` strictly dominated by `c'C`.  Hence `levelFn_ne_zero_on_circle_of_lt` and
  `levelFn_ne_zero_on_circle_of_gt`, no zero of `g_{c'}` on the circle, and — feeding the
  domination to `RoucheCount.rouche_of_norm_lt` —
  `circleIntegral_logDeriv_levelFn_eq_numerA` and `circleIntegral_logDeriv_levelFn_eq_denomC`:
  the counting integral of `g_{c'}` over the critical circle is constant along the whole
  homotopy and equal to that of the endpoint, `A` on the positive ray and `C` on the negative
  one.

* **The endpoints of the homotopy.**  `numerA_roots_ball` and `denomC_roots_ball` compute the
  two limit zero sets: `g_0 = A` has exactly the `α_i^{-1} < τ` inside the disk, and `C` has
  exactly the `-β_j^{-1}` with `β_j^{-1} < |τ|`.  `analyticOrderAt_numerA` and
  `analyticOrderAt_denomC` give the multiplicity of each, `#\{i : α_i^{-1} = z\}` and
  `#\{j : -β_j^{-1} = z\}`, so `sum_analyticOrder_numerA_eq_zeroCount` and
  `sum_analyticOrder_denomC_eq_poleCount` count the two sets *with multiplicity* as `Z(τ)` and
  `P(|τ|)`; `sum_analyticOrder_numerA_roots_eq_zeroCount` and
  `sum_analyticOrder_denomC_roots_eq_poleCount` restate the two on any finset enumerating the
  zero set itself, which is the form the Rouché count consumes, and `numerA_ne_zero_on_sphere`
  and `denomC_ne_zero_on_sphere` supply the "none on `|t| = r`" that pairs with the count.  All four
  counts are index counts, as `Z` and `P` are in the paper, so a repeated parameter is counted once
  per index and no distinctness is assumed; `card_numerA_roots_ball` and `card_denomC_roots_ball`
  are the specializations to injective parameters, where the zeros are simple and the point count
  agrees.

* **The coalescing pair.**  `exists_levelRoot_lt_and_gt`: on a gap `(x_k, x_{k+1})` between
  consecutive numerator zeros, every level `c'` with `f(τ) < c' < 0` is attained once strictly
  inside `|t| < τ` and once strictly outside.  These are the two roots that meet at `τ` when
  `c' ↓ f(τ)`, one arriving on the circle from inside — the step that drops the inner count from
  `k` to `k-1`.  The intermediate value theorem is the whole proof; the uniqueness of the
  critical point is not used.

* **The coalescence bookkeeping.**  `orderStat_eq_of_card` characterizes the order statistic of
  `Switching` by the two counts around the value, and `orderStat_pair_eq_of_coalescence` is the
  bookkeeping itself: `m` moduli strictly below `|τ|` and at least two equal to it put `|τ|` at
  the ordered positions `m` and `m+1`, i.e. modulus ranks `m+1` and `m+2`.
  `eq_of_mem_critical_circle` and `levelRoots_inter_circle` identify the level roots on the
  critical circle as the single point `τ` — `RootCount`'s step 2 with its remaining pole
  hypothesis discharged — so "at least two of modulus `|τ|`" is exactly the double zero of
  `Rigidity.levelFn_order_two`.

* **The assembly.**  `radial_rank_pos` and `radial_rank_neg` are the two clauses of
  `lem:radial-rank`, with everything above discharged and the inner count named.

`hstable` — that exactly `k-1` of the level roots at the critical level have modulus `< |τ|` —
is a hypothesis *here* and a theorem in `CriticalLevel`, so `CriticalLevel.radial_rank_pos` and
`radial_rank_neg` state `lem:radial-rank` with nothing assumed but the paper's own hypotheses on
`τ`.  Two things closed it.  `ArgPrinciple` supplies the argument principle for a function *not*
presented in factored form, over Mathlib's `MeromorphicOn.extract_zeros_poles`, which turns the
counting integral into a count at every level strictly inside the homotopy.  `CriticalLevel`
then reaches the critical level itself, where the domination degenerates to an equality at
`t = τ` — and it needs no limit: the two real level roots are placed directly in `(ρ, τ)` and
`(τ, σ)` by the intermediate value theorem, and the domination pushes them into the `ε`-disc.
The count runs on three circles, `|z| = ρ` and `|z - τ| = ε` for Rouché and `|z| = τ` for the
homotopy, and needs the annulus zero-free for `g_c` as well — which is what makes the argument
principle applicable at a radius the double zero sits on.

The enumeration of the level roots is likewise taken as data: with `γ > 0` the level function
is not a polynomial, so there is no `Polynomial.roots` multiset to read a multiplicity off.

`scripts/verify_radial_rank_arithmetic.py` instantiates every statement here, and
`scripts/verify_radial_rank.py` the conclusion.

Sorry-free.
-/

open Set Filter Topology

namespace EdreiClass

namespace RadialRank

open Rigidity RootCount

variable {a b : ℕ} {γ : ℝ} {α : Fin a → ℝ} {β : Fin b → ℝ}

/-! ## The real restriction of `eq:fAC`

`eq:radial-signs` is a statement about the *sign* of `f` on the two rays, so it is stated on
the real restriction of `eq:fAC` and transported to `Rigidity`'s complex objects by the three
cast lemmas below. -/

/-- Paper `eq:fAC` — the numerator `A(t) = e^{-γt} ∏_i (1 - α_i t)` on the real axis. -/
noncomputable def numerAReal (γ : ℝ) (α : Fin a → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-γ * t) * ∏ i, (1 - α i * t)

/-- Paper `eq:fAC` — the denominator `C(t) = ∏_j (1 + β_j t)` on the real axis. -/
noncomputable def denomCReal (β : Fin b → ℝ) (t : ℝ) : ℝ := ∏ j, (1 + β j * t)

/-- Paper `eq:fAC` — the symbol `f = A/C` on the real axis. -/
noncomputable def symbolFReal (γ : ℝ) (α : Fin a → ℝ) (β : Fin b → ℝ) (t : ℝ) : ℝ :=
  numerAReal γ α t / denomCReal β t

theorem numerA_ofReal (γ : ℝ) (α : Fin a → ℝ) (t : ℝ) :
    numerA γ α (t : ℂ) = ((numerAReal γ α t : ℝ) : ℂ) := by
  rw [numerA, numerAReal, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_prod]
  congr 1
  · congr 1
    push_cast
    ring
  · exact Finset.prod_congr rfl fun i _ => by push_cast; ring

theorem denomC_ofReal (β : Fin b → ℝ) (t : ℝ) :
    denomC β (t : ℂ) = ((denomCReal β t : ℝ) : ℂ) := by
  rw [denomC, denomCReal, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun j _ => by push_cast; ring

theorem symbolF_ofReal (γ : ℝ) (α : Fin a → ℝ) (β : Fin b → ℝ) (t : ℝ) :
    symbolF γ α β (t : ℂ) = ((symbolFReal γ α β t : ℝ) : ℂ) := by
  rw [symbolF, symbolFReal, numerA_ofReal, denomC_ofReal, Complex.ofReal_div]

theorem norm_numerA_ofReal (γ : ℝ) (α : Fin a → ℝ) (t : ℝ) :
    ‖numerA γ α (t : ℂ)‖ = |numerAReal γ α t| := by
  rw [numerA_ofReal, Complex.norm_real, Real.norm_eq_abs]

theorem norm_denomC_ofReal (β : Fin b → ℝ) (t : ℝ) :
    ‖denomC β (t : ℂ)‖ = |denomCReal β t| := by
  rw [denomC_ofReal, Complex.norm_real, Real.norm_eq_abs]

/-! ## `eq:radial-signs`

`Z(r)` and `P(r)` count the zeros and the poles of `f` in `|t| < r`.  Since `α_i, β_j > 0`
their reciprocals are positive, so `zeroCount α r` is the paper's "number of numerator zeros
in `(0,r)`" and `poleCount β r` its "number of denominator poles in `(-r,0)`". -/

/-- `Z(r) = #\{i : α_i^{-1} < r\}` of `eq:radial-signs`: the number of zeros of `f` in
`|t| < r`. -/
noncomputable def zeroCount (α : Fin a → ℝ) (r : ℝ) : ℕ :=
  (Finset.univ.filter fun i => (α i)⁻¹ < r).card

/-- `P(r) = #\{j : β_j^{-1} < r\}` of `eq:radial-signs`: the number of poles of `f` in
`|t| < r`. -/
noncomputable def poleCount (β : Fin b → ℝ) (r : ℝ) : ℕ :=
  (Finset.univ.filter fun j => (β j)⁻¹ < r).card

/-- The sign of a product of nonzero reals is `(-1)` to the number of negative factors. -/
theorem neg_one_pow_card_neg_mul_prod_pos {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    (∀ i ∈ s, x i ≠ 0) →
      0 < (-1 : ℝ) ^ (s.filter fun i => x i < 0).card * ∏ i ∈ s, x i := by
  classical
  induction s using Finset.induction with
  | empty => intro _; simp
  | insert c s hc ih =>
      intro hne
      have hprev := ih fun i hi => hne i (Finset.mem_insert_of_mem hi)
      have hcne : x c ≠ 0 := hne c (Finset.mem_insert_self c s)
      rw [Finset.prod_insert hc, Finset.filter_insert]
      by_cases hneg : x c < 0
      · rw [ite_eq_left hneg,
          Finset.card_insert_of_notMem fun h => hc (Finset.mem_filter.mp h).1, pow_succ]
        have hrw : (-1 : ℝ) ^ (s.filter fun i => x i < 0).card * (-1) * (x c * ∏ i ∈ s, x i)
            = -x c * ((-1 : ℝ) ^ (s.filter fun i => x i < 0).card * ∏ i ∈ s, x i) := by ring
        rw [hrw]
        exact mul_pos (by linarith) hprev
      · rw [ite_eq_right hneg]
        have hpos : 0 < x c := lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm hcne)
        have hrw : (-1 : ℝ) ^ (s.filter fun i => x i < 0).card * (x c * ∏ i ∈ s, x i)
            = x c * ((-1 : ℝ) ^ (s.filter fun i => x i < 0).card * ∏ i ∈ s, x i) := by ring
        rw [hrw]
        exact mul_pos hpos hprev

/-- On the positive ray the denominator of `eq:fAC` is positive: every factor is. -/
theorem denomCReal_pos_of_nonneg (hβ : ∀ j, 0 < β j) {t : ℝ} (ht : 0 ≤ t) :
    0 < denomCReal β t :=
  Finset.prod_pos fun j _ => by nlinarith [hβ j]

/-- On the negative ray the numerator of `eq:fAC` is positive: every factor is. -/
theorem numerAReal_pos_of_nonpos (hα : ∀ i, 0 < α i) {t : ℝ} (ht : t ≤ 0) :
    0 < numerAReal γ α t :=
  mul_pos (Real.exp_pos _) (Finset.prod_pos fun i _ => by nlinarith [hα i])

/-- **Paper `eq:radial-signs`, positive ray.**  `sgn f(r) = (-1)^{Z(r)}`: the denominator is
positive there and a numerator factor `1 - α_i r` is negative exactly when `α_i^{-1} < r`. -/
theorem sign_symbolFReal_pos (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) {r : ℝ} (hr : 0 < r)
    (hne : ∀ i, (α i)⁻¹ ≠ r) :
    0 < (-1 : ℝ) ^ zeroCount α r * symbolFReal γ α β r := by
  classical
  have hfilter : (Finset.univ.filter fun i => 1 - α i * r < 0)
      = Finset.univ.filter fun i => (α i)⁻¹ < r := by
    refine Finset.filter_congr fun i _ => ?_
    rw [inv_lt_iff_one_lt_mul₀' (hα i)]
    constructor <;> intro h <;> linarith
  have hprod : 0 < (-1 : ℝ) ^ zeroCount α r * ∏ i, (1 - α i * r) := by
    rw [zeroCount, ← hfilter]
    refine neg_one_pow_card_neg_mul_prod_pos _ _ fun i _ hz => hne i ?_
    have hai : α i ≠ 0 := (hα i).ne'
    field_simp
    linarith
  have hnum : 0 < (-1 : ℝ) ^ zeroCount α r * numerAReal γ α r := by
    rw [numerAReal, ← mul_assoc, mul_comm ((-1 : ℝ) ^ zeroCount α r), mul_assoc]
    exact mul_pos (Real.exp_pos _) hprod
  rw [symbolFReal, ← mul_div_assoc]
  exact div_pos hnum (denomCReal_pos_of_nonneg hβ hr.le)

/-- **Paper `eq:radial-signs`, negative ray.**  `sgn f(-r) = (-1)^{P(r)}`: the numerator is
positive there and a denominator factor `1 - β_j r` is negative exactly when `β_j^{-1} < r`. -/
theorem sign_symbolFReal_neg (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) {r : ℝ} (hr : 0 < r)
    (hne : ∀ j, (β j)⁻¹ ≠ r) :
    0 < (-1 : ℝ) ^ poleCount β r * symbolFReal γ α β (-r) := by
  classical
  have hfilter : (Finset.univ.filter fun j => 1 + β j * (-r) < 0)
      = Finset.univ.filter fun j => (β j)⁻¹ < r := by
    refine Finset.filter_congr fun j _ => ?_
    rw [inv_lt_iff_one_lt_mul₀' (hβ j)]
    constructor <;> intro h <;> nlinarith
  have hden : 0 < (-1 : ℝ) ^ poleCount β r * denomCReal β (-r) := by
    rw [denomCReal, poleCount, ← hfilter]
    refine neg_one_pow_card_neg_mul_prod_pos _ _ fun j _ hz => hne j ?_
    have hbj : β j ≠ 0 := (hβ j).ne'
    field_simp
    linarith
  have hnum : 0 < numerAReal γ α (-r) := numerAReal_pos_of_nonpos hα (by linarith)
  rcases Nat.even_or_odd (poleCount β r) with hP | hP
  · rw [hP.neg_one_pow, one_mul] at hden ⊢
    exact div_pos hnum hden
  · rw [hP.neg_one_pow, neg_one_mul, neg_pos] at hden
    rw [hP.neg_one_pow, neg_one_mul, neg_pos, symbolFReal]
    exact div_neg_of_pos_of_neg hnum hden

/-! ### The count across a single parameter crossing -/

/-- Crossing exactly one numerator parameter increments `Z`.  This is the step behavior
`eq:radial-signs` turns into a sign change. -/
theorem zeroCount_eq_succ_of_crossing {r r' : ℝ} (i₀ : Fin a) (hlo : r ≤ (α i₀)⁻¹)
    (hhi : (α i₀)⁻¹ < r') (hother : ∀ i, i ≠ i₀ → ((α i)⁻¹ < r ↔ (α i)⁻¹ < r')) :
    zeroCount α r' = zeroCount α r + 1 := by
  classical
  have hrr : r ≤ r' := le_trans hlo hhi.le
  have hmem : i₀ ∉ Finset.univ.filter fun i => (α i)⁻¹ < r := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    exact hlo
  have hset : (Finset.univ.filter fun i => (α i)⁻¹ < r')
      = insert i₀ (Finset.univ.filter fun i => (α i)⁻¹ < r) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      rcases eq_or_ne i i₀ with rfl | hne
      · exact Or.inl rfl
      · exact Or.inr ((hother i hne).mpr h)
    · rintro (rfl | h)
      · exact hhi
      · exact lt_of_lt_of_le h hrr
  rw [zeroCount, zeroCount, hset, Finset.card_insert_of_notMem hmem]

/-- Crossing exactly one denominator parameter increments `P`. -/
theorem poleCount_eq_succ_of_crossing {r r' : ℝ} (j₀ : Fin b) (hlo : r ≤ (β j₀)⁻¹)
    (hhi : (β j₀)⁻¹ < r') (hother : ∀ j, j ≠ j₀ → ((β j)⁻¹ < r ↔ (β j)⁻¹ < r')) :
    poleCount β r' = poleCount β r + 1 :=
  zeroCount_eq_succ_of_crossing (α := β) j₀ hlo hhi hother

/-- **`eq:radial-signs` across one zero.**  `f` changes sign as `r` crosses a single numerator
parameter reciprocal.  This is the intermediate-value input `lem:rank-critical-points` uses to
place a critical point in each gap between consecutive zeros. -/
theorem symbolFReal_mul_neg_of_zero_crossing (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    {r r' : ℝ} (hr : 0 < r) (hne : ∀ i, (α i)⁻¹ ≠ r) (hne' : ∀ i, (α i)⁻¹ ≠ r')
    (i₀ : Fin a) (hlo : r ≤ (α i₀)⁻¹) (hhi : (α i₀)⁻¹ < r')
    (hother : ∀ i, i ≠ i₀ → ((α i)⁻¹ < r ↔ (α i)⁻¹ < r')) :
    symbolFReal γ α β r * symbolFReal γ α β r' < 0 := by
  have hr' : 0 < r' := lt_of_lt_of_le hr (le_trans hlo hhi.le)
  have h1 := sign_symbolFReal_pos (γ := γ) hα hβ hr hne
  have h2 := sign_symbolFReal_pos (γ := γ) hα hβ hr' hne'
  rw [zeroCount_eq_succ_of_crossing i₀ hlo hhi hother, pow_succ] at h2
  rcases Nat.even_or_odd (zeroCount α r) with hZ | hZ
  · rw [hZ.neg_one_pow, one_mul] at h1
    rw [hZ.neg_one_pow, one_mul] at h2
    nlinarith
  · rw [hZ.neg_one_pow, neg_one_mul, neg_pos] at h1
    rw [hZ.neg_one_pow] at h2
    nlinarith

/-! ## The circle extremum

`eq:angular-monotone` says `θ ↦ |f(re^{iθ})|` is strictly increasing on `(0,π)`.  What the
proof of `lem:radial-rank` uses is its integrated consequence: on `|t| = r` the modulus of `f`
is strictly minimal at `t = r` and strictly maximal at `t = -r`.  `RootCount` proves the
integrated form directly — the squared modulus of each side of `eq:fAC` depends on `t` only
through `‖t‖` and `Re t`, monotonically — so the statements below need no trigonometry, and
they are cross-multiplied so that a pole of `f` on the circle costs nothing. -/

private theorem sq_norm_one_sub_mul (c : ℝ) (z : ℂ) :
    ‖1 - (c : ℂ) * z‖ ^ 2 = 1 - 2 * c * z.re + c ^ 2 * ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem sq_norm_one_add_mul (c : ℝ) (z : ℂ) :
    ‖1 + (c : ℂ) * z‖ ^ 2 = 1 + 2 * c * z.re + c ^ 2 * ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Every numerator profile factor is positive where `A` does not vanish. -/
theorem numerSq_factor_pos {z : ℂ} (hA : numerA γ α z ≠ 0) (i : Fin a) :
    0 < 1 - 2 * α i * z.re + α i ^ 2 * ‖z‖ ^ 2 := by
  have hne : (1 : ℂ) - (α i : ℂ) * z ≠ 0 := one_sub_ne_zero_of_numerA hA i
  rw [← sq_norm_one_sub_mul]
  positivity

/-- Every denominator profile factor is positive where `C` does not vanish. -/
theorem denomSq_factor_pos {z : ℂ} (hC : denomC β z ≠ 0) (j : Fin b) :
    0 < 1 + 2 * β j * z.re + β j ^ 2 * ‖z‖ ^ 2 := by
  have hne : (1 : ℂ) + (β j : ℂ) * z ≠ 0 := one_add_ne_zero_of_denomC hC j
  rw [← sq_norm_one_add_mul]
  positivity

private theorem lt_of_sq_lt_sq' {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u ^ 2 < v ^ 2) :
    u < v := by
  by_contra hc
  push Not at hc
  nlinarith

private theorem sq_norm_eq {t : ℂ} : t.re ^ 2 + t.im ^ 2 = ‖t‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-- A point of the circle `|t| = r` other than `r` itself has strictly smaller real part. -/
theorem re_lt_of_norm_eq {r : ℝ} {t : ℂ} (hr : 0 < r) (ht : ‖t‖ = r)
    (hne : t ≠ (r : ℂ)) : t.re < r := by
  have hsq : t.re ^ 2 + t.im ^ 2 = r ^ 2 := by rw [sq_norm_eq, ht]
  have hle : t.re ≤ r := by nlinarith [sq_nonneg t.im, hr]
  rcases hle.lt_or_eq with h | h
  · exact h
  · exact absurd (Complex.ext (by simpa using h) (by simpa using (by nlinarith : t.im = 0))) hne

/-- A point of the circle `|t| = r` other than `-r` has strictly larger real part. -/
theorem lt_re_of_norm_eq {r : ℝ} {t : ℂ} (hr : 0 < r) (ht : ‖t‖ = r)
    (hne : t ≠ ((-r : ℝ) : ℂ)) : -r < t.re := by
  have hsq : t.re ^ 2 + t.im ^ 2 = r ^ 2 := by rw [sq_norm_eq, ht]
  have hle : -r ≤ t.re := by nlinarith [sq_nonneg t.im, hr]
  rcases hle.lt_or_eq with h | h
  · exact h
  · refine absurd (Complex.ext ?_ ?_) hne
    · simpa using h.symm
    · simpa using (by nlinarith : t.im = 0)

/-- **The circle minimum of `lem:radial-rank`.**  On `|t| = r` with `r > 0` the modulus of `f`
is strictly minimal at `t = r`, attained there alone.  Cross-multiplied:
`|A(r)||C(t)| < |A(t)||C(r)|`.  This is `eq:angular-monotone` in the integrated form the proof
of `lem:radial-rank` uses. -/
theorem norm_lt_of_norm_eq_pos (hγ : 0 ≤ γ) (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hnd : 0 < γ ∨ a ≠ 0 ∨ b ≠ 0) {r : ℝ} (hr : 0 < r) {t : ℂ} (ht : ‖t‖ = r)
    (hne : t ≠ (r : ℂ)) (hA : numerA γ α t ≠ 0) (hC : denomC β t ≠ 0)
    (hAr : numerA γ α (r : ℂ) ≠ 0) (hCr : denomC β (r : ℂ) ≠ 0) :
    ‖numerA γ α (r : ℂ)‖ * ‖denomC β t‖ < ‖numerA γ α t‖ * ‖denomC β (r : ℂ)‖ := by
  have hnr : ‖((r : ℝ) : ℂ)‖ = r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hre : ((r : ℝ) : ℂ).re = r := Complex.ofReal_re r
  have key := numerSq_mul_denomSq_lt (γ := γ) (α := α) (β := β) (r := r) hγ hα hβ hnd
    (re_lt_of_norm_eq hr ht hne)
    (fun i => by have := numerSq_factor_pos hA i; rwa [ht] at this)
    (fun i => by have := numerSq_factor_pos hAr i; rwa [hnr, hre] at this)
    (fun j => by have := denomSq_factor_pos hC j; rwa [ht] at this)
    (fun j => by have := denomSq_factor_pos hCr j; rwa [hnr, hre] at this)
  have hAr2 : ‖numerA γ α ((r : ℝ) : ℂ)‖ ^ 2 = numerSq γ α r r := by
    rw [sq_norm_numerA, hnr, hre]
  have hAt2 : ‖numerA γ α t‖ ^ 2 = numerSq γ α r t.re := by rw [sq_norm_numerA, ht]
  have hCr2 : ‖denomC β ((r : ℝ) : ℂ)‖ ^ 2 = denomSq β r r := by
    rw [sq_norm_denomC, hnr, hre]
  have hCt2 : ‖denomC β t‖ ^ 2 = denomSq β r t.re := by rw [sq_norm_denomC, ht]
  refine lt_of_sq_lt_sq' (by positivity) (by positivity) ?_
  calc (‖numerA γ α ((r : ℝ) : ℂ)‖ * ‖denomC β t‖) ^ 2
      = numerSq γ α r r * denomSq β r t.re := by rw [mul_pow, hAr2, hCt2]
    _ < numerSq γ α r t.re * denomSq β r r := key
    _ = (‖numerA γ α t‖ * ‖denomC β ((r : ℝ) : ℂ)‖) ^ 2 := by rw [mul_pow, hAt2, hCr2]

/-- **The circle maximum of `lem:radial-rank`.**  On `|t| = r` the modulus of `f` is strictly
maximal at `t = -r`, attained there alone.  This is the form clause 2 of `lem:radial-rank`
uses. -/
theorem norm_lt_of_norm_eq_neg (hγ : 0 ≤ γ) (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hnd : 0 < γ ∨ a ≠ 0 ∨ b ≠ 0) {r : ℝ} (hr : 0 < r) {t : ℂ} (ht : ‖t‖ = r)
    (hne : t ≠ ((-r : ℝ) : ℂ)) (hA : numerA γ α t ≠ 0) (hC : denomC β t ≠ 0)
    (hAr : numerA γ α ((-r : ℝ) : ℂ) ≠ 0) (hCr : denomC β ((-r : ℝ) : ℂ) ≠ 0) :
    ‖numerA γ α t‖ * ‖denomC β ((-r : ℝ) : ℂ)‖
      < ‖numerA γ α ((-r : ℝ) : ℂ)‖ * ‖denomC β t‖ := by
  have hnr : ‖((-r : ℝ) : ℂ)‖ = r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith : (-r : ℝ) < 0)]
    ring
  have hre : ((-r : ℝ) : ℂ).re = -r := Complex.ofReal_re (-r)
  have key := numerSq_mul_denomSq_lt (γ := γ) (α := α) (β := β) (r := r) hγ hα hβ hnd
    (lt_re_of_norm_eq hr ht hne)
    (fun i => by have := numerSq_factor_pos hAr i; rwa [hnr, hre] at this)
    (fun i => by have := numerSq_factor_pos hA i; rwa [ht] at this)
    (fun j => by have := denomSq_factor_pos hCr j; rwa [hnr, hre] at this)
    (fun j => by have := denomSq_factor_pos hC j; rwa [ht] at this)
  have hAr2 : ‖numerA γ α ((-r : ℝ) : ℂ)‖ ^ 2 = numerSq γ α r (-r) := by
    rw [sq_norm_numerA, hnr, hre]
  have hAt2 : ‖numerA γ α t‖ ^ 2 = numerSq γ α r t.re := by rw [sq_norm_numerA, ht]
  have hCr2 : ‖denomC β ((-r : ℝ) : ℂ)‖ ^ 2 = denomSq β r (-r) := by
    rw [sq_norm_denomC, hnr, hre]
  have hCt2 : ‖denomC β t‖ ^ 2 = denomSq β r t.re := by rw [sq_norm_denomC, ht]
  refine lt_of_sq_lt_sq' (by positivity) (by positivity) ?_
  calc (‖numerA γ α t‖ * ‖denomC β ((-r : ℝ) : ℂ)‖) ^ 2
      = numerSq γ α r t.re * denomSq β r (-r) := by rw [mul_pow, hAt2, hCr2]
    _ < numerSq γ α r (-r) * denomSq β r t.re := key
    _ = (‖numerA γ α ((-r : ℝ) : ℂ)‖ * ‖denomC β t‖) ^ 2 := by rw [mul_pow, hAr2, hCt2]

/-! ## The zero sets of the two factors of `eq:fAC` -/

/-- The zeros of `A` are the reciprocals of the numerator parameters. -/
theorem numerA_eq_zero_iff (hα : ∀ i, 0 < α i) {z : ℂ} :
    numerA γ α z = 0 ↔ ∃ i, z = (((α i)⁻¹ : ℝ) : ℂ) := by
  constructor
  · intro h
    rw [numerA] at h
    obtain ⟨i, -, hi⟩ :=
      Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left (Complex.exp_ne_zero _))
    refine ⟨i, ?_⟩
    have hai : (α i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hα i).ne'
    push_cast
    field_simp
    linear_combination -hi
  · rintro ⟨i, rfl⟩
    refine numerA_eq_zero_of_factor (i := i) ?_
    have hai : (α i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hα i).ne'
    have hval : (α i : ℂ) * (((α i)⁻¹ : ℝ) : ℂ) = 1 := by push_cast; field_simp
    rw [hval]
    ring

/-- The zeros of `C` are the negated reciprocals of the denominator parameters. -/
theorem denomC_eq_zero_iff (hβ : ∀ j, 0 < β j) {z : ℂ} :
    denomC β z = 0 ↔ ∃ j, z = ((-(β j)⁻¹ : ℝ) : ℂ) := by
  constructor
  · intro h
    obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp h
    refine ⟨j, ?_⟩
    have hbj : (β j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hβ j).ne'
    push_cast
    field_simp
    linear_combination hj
  · rintro ⟨j, rfl⟩
    refine denomC_eq_zero_of_factor (j := j) ?_
    have hbj : (β j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hβ j).ne'
    have hval : (β j : ℂ) * ((-(β j)⁻¹ : ℝ) : ℂ) = -1 := by push_cast; field_simp
    rw [hval]
    ring

/-! ## The homotopy in the level

The paper moves the level `c'` from `f(τ)` toward `0` (positive axis) or toward `-∞` (negative
axis) and needs the count of level roots inside `|t| < |τ|` to be constant along the way.  What
makes it constant is that no level root ever crosses the circle, and that is what the circle
extremum gives: the levels of the homotopy are strictly nearer `0` (resp. strictly further)
than the critical level, so `g_{c'}` cannot vanish on `|t| = |τ|`. -/

/-- A zero of `A` on the circle `|t| = r` with `r > 0` is `r` itself: the zeros of `A` are the
positive reals `α_i^{-1}`. -/
theorem eq_ofReal_of_numerA_eq_zero (hα : ∀ i, 0 < α i) {r : ℝ} {t : ℂ}
    (ht : ‖t‖ = r) (h : numerA γ α t = 0) : t = (r : ℂ) := by
  rw [numerA] at h
  obtain ⟨i, -, hi⟩ :=
    Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left (Complex.exp_ne_zero _))
  have hai : (α i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hα i).ne'
  have hval : t = (((α i)⁻¹ : ℝ) : ℂ) := by
    push_cast
    field_simp
    linear_combination -hi
  have hnorm : ((α i)⁻¹ : ℝ) = r := by
    rw [hval, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hα i))] at ht
    exact ht
  rw [hval, hnorm]

/-- The denominator of `eq:fAC` does not vanish on the closed positive ray. -/
theorem denomC_ofReal_ne_zero_of_nonneg (hβ : ∀ j, 0 < β j) {t : ℝ} (ht : 0 ≤ t) :
    denomC β (t : ℂ) ≠ 0 := by
  rw [denomC_ofReal]
  exact Complex.ofReal_ne_zero.mpr (denomCReal_pos_of_nonneg hβ ht).ne'

/-- The numerator of `eq:fAC` does not vanish on the closed negative ray. -/
theorem numerA_ofReal_ne_zero_of_nonpos (hα : ∀ i, 0 < α i) {t : ℝ} (ht : t ≤ 0) :
    numerA γ α (t : ℂ) ≠ 0 := by
  rw [numerA_ofReal]
  exact Complex.ofReal_ne_zero.mpr (numerAReal_pos_of_nonpos (γ := γ) hα ht).ne'

/-- On a circle whose negative real point is not a pole, no point is a pole: the poles of `f`
are the negative reals `-β_j^{-1}`, so the only one that can sit on `|t| = r` is `-r`. -/
theorem denomC_ne_zero_of_norm_eq (hβ : ∀ j, 0 < β j) {r : ℝ}
    (hCr : denomC β ((-r : ℝ) : ℂ) ≠ 0) {t : ℂ} (ht : ‖t‖ = r) : denomC β t ≠ 0 := by
  intro h
  obtain ⟨j, rfl⟩ := (denomC_eq_zero_iff hβ).mp h
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_neg (by simpa using inv_pos.mpr (hβ j))] at ht
  have hr' : (-r : ℝ) = -(β j)⁻¹ := by linarith
  rw [hr'] at hCr
  exact hCr h

/-- **The strict Rouché comparison on the circle, positive ray.**  A level `c'` strictly nearer
`0` than `f(r)` — cross-multiplied, `|c'||C(r)| < |A(r)|` — has `c'C` strictly dominated by `A`
at *every* point of `|t| = r`.  This is the boundary hypothesis Rouché consumes, and on its own
it says that `g_{c'} = A - c'C` has no zero on the circle. -/
theorem norm_mul_denomC_lt_pos (hγ : 0 ≤ γ) (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hnd : 0 < γ ∨ a ≠ 0 ∨ b ≠ 0) {r : ℝ} (hr : 0 < r) (hAr : numerA γ α (r : ℂ) ≠ 0)
    {c' : ℂ} (hc' : ‖c'‖ * ‖denomC β (r : ℂ)‖ < ‖numerA γ α (r : ℂ)‖)
    {t : ℂ} (ht : ‖t‖ = r) : ‖c'‖ * ‖denomC β t‖ < ‖numerA γ α t‖ := by
  have hCr : denomC β (r : ℂ) ≠ 0 := denomC_ofReal_ne_zero_of_nonneg hβ hr.le
  have hCrpos : 0 < ‖denomC β (r : ℂ)‖ := norm_pos_iff.mpr hCr
  by_cases hCt : denomC β t = 0
  · rw [hCt, norm_zero, mul_zero]
    refine norm_pos_iff.mpr ?_
    have hne := levelFn_ne_zero_of_denomC_eq_zero (γ := γ) (α := α) (c := 0) hα hβ hCt
    rwa [levelFn, zero_mul, sub_zero] at hne
  · rcases eq_or_ne t (r : ℂ) with rfl | hne
    · exact hc'
    · have hAt : numerA γ α t ≠ 0 := fun h => hne (eq_ofReal_of_numerA_eq_zero hα ht h)
      have hCtpos : 0 < ‖denomC β t‖ := norm_pos_iff.mpr hCt
      have hcirc := norm_lt_of_norm_eq_pos hγ hα hβ hnd hr ht hne hAt hCt hAr hCr
      nlinarith [mul_lt_mul_of_pos_right hc' hCtpos]

/-- **The strict Rouché comparison on the circle, negative ray.**  A level `c'` strictly further
from `0` than `f(-r)` has `A` strictly dominated by `c'C` at every point of `|t| = r`. -/
theorem norm_numerA_lt_neg (hγ : 0 ≤ γ) (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hnd : 0 < γ ∨ a ≠ 0 ∨ b ≠ 0) {r : ℝ} (hr : 0 < r)
    (hCr : denomC β ((-r : ℝ) : ℂ) ≠ 0)
    {c' : ℂ} (hc' : ‖numerA γ α ((-r : ℝ) : ℂ)‖ < ‖c'‖ * ‖denomC β ((-r : ℝ) : ℂ)‖)
    {t : ℂ} (ht : ‖t‖ = r) : ‖numerA γ α t‖ < ‖c'‖ * ‖denomC β t‖ := by
  have hAr : numerA γ α ((-r : ℝ) : ℂ) ≠ 0 :=
    numerA_ofReal_ne_zero_of_nonpos hα (by linarith)
  have hArpos : 0 < ‖numerA γ α ((-r : ℝ) : ℂ)‖ := norm_pos_iff.mpr hAr
  have hCrpos : 0 < ‖denomC β ((-r : ℝ) : ℂ)‖ := norm_pos_iff.mpr hCr
  have hcpos : 0 < ‖c'‖ := by nlinarith
  have hCt : denomC β t ≠ 0 := denomC_ne_zero_of_norm_eq hβ hCr ht
  have hCtpos : 0 < ‖denomC β t‖ := norm_pos_iff.mpr hCt
  rcases eq_or_ne t ((-r : ℝ) : ℂ) with rfl | hne
  · exact hc'
  · by_cases hAt : numerA γ α t = 0
    · rw [hAt, norm_zero]
      exact mul_pos hcpos hCtpos
    · have hcirc := norm_lt_of_norm_eq_neg hγ hα hβ hnd hr ht hne hAt hCt hAr hCr
      nlinarith [mul_lt_mul_of_pos_right hc' hCtpos]

/-- **The homotopy in the level, positive ray.**  A level `c'` strictly nearer `0` than `f(r)`
puts no zero of `g_{c'} = A - c'C` on the circle `|t| = r`. -/
theorem levelFn_ne_zero_of_norm_eq_pos (hγ : 0 ≤ γ) (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hnd : 0 < γ ∨ a ≠ 0 ∨ b ≠ 0) {r : ℝ} (hr : 0 < r) (hAr : numerA γ α (r : ℂ) ≠ 0)
    {c' : ℂ} (hc' : ‖c'‖ * ‖denomC β (r : ℂ)‖ < ‖numerA γ α (r : ℂ)‖)
    {t : ℂ} (ht : ‖t‖ = r) : levelFn γ α β c' t ≠ 0 := by
  intro hz
  have hAt : numerA γ α t = c' * denomC β t := by
    rw [levelFn, sub_eq_zero] at hz
    exact hz
  have hdom := norm_mul_denomC_lt_pos hγ hα hβ hnd hr hAr hc' ht
  rw [hAt, norm_mul] at hdom
  exact lt_irrefl _ hdom

/-- **The homotopy in the level, negative ray.**  A level `c'` strictly further from `0` than
`f(-r)` puts no zero of `g_{c'}` on the circle `|t| = r`. -/
theorem levelFn_ne_zero_of_norm_eq_neg (hγ : 0 ≤ γ) (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hnd : 0 < γ ∨ a ≠ 0 ∨ b ≠ 0) {r : ℝ} (hr : 0 < r)
    (hCr : denomC β ((-r : ℝ) : ℂ) ≠ 0)
    {c' : ℂ} (hc' : ‖numerA γ α ((-r : ℝ) : ℂ)‖ < ‖c'‖ * ‖denomC β ((-r : ℝ) : ℂ)‖)
    {t : ℂ} (ht : ‖t‖ = r) : levelFn γ α β c' t ≠ 0 := by
  intro hz
  have hAt : numerA γ α t = c' * denomC β t := by
    rw [levelFn, sub_eq_zero] at hz
    exact hz
  have hdom := norm_numerA_lt_neg hγ hα hβ hnd hr hCr hc' ht
  rw [hAt, norm_mul] at hdom
  exact lt_irrefl _ hdom

/-- **Paper `lem:radial-rank`, clause 1, the homotopy in the level.**  Let `τ > 0` with
`c = f(τ) < 0`.  For every level `c'` with `c < c' < 0` the level function `g_{c'}` has no zero
on `|t| = τ`, so the number of its zeros in `|t| < τ` is constant on `(c, 0)`.  The paper's
`min_{|t|=τ}|f| = |f(τ)|` is the circle minimum above. -/
theorem levelFn_ne_zero_on_circle_of_lt (hγ : 0 ≤ γ) (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hnd : 0 < γ ∨ a ≠ 0 ∨ b ≠ 0) {τ : ℝ} (hτ : 0 < τ) (hAτ : numerA γ α (τ : ℂ) ≠ 0)
    {c c' : ℝ} (hc : symbolFReal γ α β τ = c) (hlo : c < c') (hhi : c' < 0)
    {t : ℂ} (ht : ‖t‖ = τ) : levelFn γ α β (c' : ℂ) t ≠ 0 := by
  have hD : 0 < denomCReal β τ := denomCReal_pos_of_nonneg hβ hτ.le
  have hN : numerAReal γ α τ = c * denomCReal β τ := by
    rw [← hc, symbolFReal, div_mul_cancel₀ _ hD.ne']
  have hAnorm : ‖numerA γ α (τ : ℂ)‖ = |c| * ‖denomC β (τ : ℂ)‖ := by
    rw [norm_numerA_ofReal, norm_denomC_ofReal, hN, abs_mul, abs_of_pos hD]
  refine levelFn_ne_zero_of_norm_eq_pos hγ hα hβ hnd hτ hAτ ?_ ht
  rw [hAnorm, Complex.norm_real, Real.norm_eq_abs]
  have hDnorm : 0 < ‖denomC β (τ : ℂ)‖ :=
    norm_pos_iff.mpr (denomC_ofReal_ne_zero_of_nonneg hβ hτ.le)
  have habs : |c'| < |c| := by
    rw [abs_of_neg hhi, abs_of_neg (lt_trans hlo hhi)]
    linarith
  exact mul_lt_mul_of_pos_right habs hDnorm

/-- **Paper `lem:radial-rank`, clause 2, the homotopy in the level.**  Let `τ < 0` with
`c = f(τ) < 0`.  For every level `c' < c` the level function `g_{c'}` has no zero on
`|t| = |τ|`: on that circle `|f(τ)|` is the *maximum* of `|f|`, so the relevant levels run out
to `-∞`. -/
theorem levelFn_ne_zero_on_circle_of_gt (hγ : 0 ≤ γ) (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hnd : 0 < γ ∨ a ≠ 0 ∨ b ≠ 0) {r : ℝ} (hr : 0 < r)
    (hCτ : denomC β ((-r : ℝ) : ℂ) ≠ 0)
    {c c' : ℝ} (hc : symbolFReal γ α β (-r) = c) (hc0 : c < 0) (hlt : c' < c)
    {t : ℂ} (ht : ‖t‖ = r) : levelFn γ α β (c' : ℂ) t ≠ 0 := by
  have hN : 0 < numerAReal γ α (-r) := numerAReal_pos_of_nonpos hα (by linarith)
  have hD : denomCReal β (-r) ≠ 0 := by
    intro h
    exact hCτ (by rw [denomC_ofReal, h, Complex.ofReal_zero])
  have hval : numerAReal γ α (-r) = c * denomCReal β (-r) := by
    rw [← hc, symbolFReal, div_mul_cancel₀ _ hD]
  have hAnorm : ‖numerA γ α ((-r : ℝ) : ℂ)‖ = |c| * ‖denomC β ((-r : ℝ) : ℂ)‖ := by
    rw [norm_numerA_ofReal, norm_denomC_ofReal, hval, abs_mul]
  refine levelFn_ne_zero_of_norm_eq_neg hγ hα hβ hnd hr hCτ ?_ ht
  rw [hAnorm, Complex.norm_real, Real.norm_eq_abs]
  have hDnorm : 0 < ‖denomC β ((-r : ℝ) : ℂ)‖ := norm_pos_iff.mpr hCτ
  have habs : |c| < |c'| := by
    rw [abs_of_neg hc0, abs_of_neg (lt_trans hlt hc0)]
    linarith
  exact mul_lt_mul_of_pos_right habs hDnorm

/-! ### The count along the homotopy, by Rouché

`RoucheCount.rouche_of_norm_lt` asks only for analyticity on the circle and a strict boundary
domination there, and the domination is `norm_mul_denomC_lt_pos` on the positive ray and
`norm_numerA_lt_neg` on the negative one.  So the counting integral of `g_{c'}` over the
critical circle does not move along the homotopy: it equals the counting integral of the
endpoint the paper takes its limit at — `A` on the positive ray, `C` on the negative one.

Turning this into a *number* is
`ArgPrinciple.sum_analyticOrder_levelFn_eq_zeroCount`, which does not need `g_{c'}` in factored
form.  What remains is the paper's own step from the open segment to the critical level
`c' = c`, where the domination degenerates to an equality at `t = τ`. -/

/-- **Paper `lem:radial-rank`, clause 1, the count along the homotopy.**  For every level `c'`
strictly nearer `0` than `f(r)`, the counting integral of `g_{c'} = A - c'C` over `|t| = r` is
the counting integral of `A = g_0`: no level root crosses the circle along the segment.  The
paper's range `f(τ) < c' < 0` sits inside this hypothesis, and so does its endpoint `c' = 0`. -/
theorem circleIntegral_logDeriv_levelFn_eq_numerA (hγ : 0 ≤ γ) (hα : ∀ i, 0 < α i)
    (hβ : ∀ j, 0 < β j) (hnd : 0 < γ ∨ a ≠ 0 ∨ b ≠ 0) {r : ℝ} (hr : 0 < r)
    (hAr : numerA γ α (r : ℂ) ≠ 0)
    {c' : ℂ} (hc' : ‖c'‖ * ‖denomC β (r : ℂ)‖ < ‖numerA γ α (r : ℂ)‖) :
    (∮ z in C((0 : ℂ), r), deriv (numerA γ α) z / numerA γ α z)
      = ∮ z in C((0 : ℂ), r), deriv (levelFn γ α β c') z / levelFn γ α β c' z := by
  have hsph : ∀ z ∈ Metric.sphere (0 : ℂ) |r|, ‖z‖ = r := by
    intro z hz
    simp only [Metric.mem_sphere, dist_zero_right, abs_of_pos hr] at hz
    exact hz
  have h := rouche_of_norm_lt (c := (0 : ℂ)) (R := r) (numerA γ α)
    (fun w => -(c' * denomC β w))
    (fun z _ => (differentiable_numerA (γ := γ) (α := α)).analyticAt z)
    (fun z _ => (analyticAt_const.mul ((differentiable_denomC (β := β)).analyticAt z)).neg)
    (fun z hz => by
      rw [norm_neg, norm_mul]
      exact norm_mul_denomC_lt_pos hγ hα hβ hnd hr hAr hc' (hsph z hz))
  have hpt : ∀ w : ℂ, numerA γ α w + -(c' * denomC β w) = levelFn γ α β c' w := fun w => by
    rw [levelFn]; ring
  simpa only [hpt] using h

/-- **Paper `lem:radial-rank`, clause 2, the count along the homotopy.**  For every level `c'`
strictly further from `0` than `f(-r)`, the counting integral of `g_{c'}` over `|t| = r` is the
counting integral of `C`, which is the endpoint the paper reaches as `c' → -∞`. -/
theorem circleIntegral_logDeriv_levelFn_eq_denomC (hγ : 0 ≤ γ) (hα : ∀ i, 0 < α i)
    (hβ : ∀ j, 0 < β j) (hnd : 0 < γ ∨ a ≠ 0 ∨ b ≠ 0) {r : ℝ} (hr : 0 < r)
    (hCr : denomC β ((-r : ℝ) : ℂ) ≠ 0)
    {c' : ℂ} (hc' : ‖numerA γ α ((-r : ℝ) : ℂ)‖ < ‖c'‖ * ‖denomC β ((-r : ℝ) : ℂ)‖) :
    (∮ z in C((0 : ℂ), r), deriv (denomC β) z / denomC β z)
      = ∮ z in C((0 : ℂ), r), deriv (levelFn γ α β c') z / levelFn γ α β c' z := by
  have hAr : numerA γ α ((-r : ℝ) : ℂ) ≠ 0 :=
    numerA_ofReal_ne_zero_of_nonpos hα (by linarith)
  have hc0 : c' ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_mul] at hc'
    exact absurd hc' (not_lt.mpr (norm_nonneg _))
  have hsph : ∀ z ∈ Metric.sphere (0 : ℂ) |r|, ‖z‖ = r := by
    intro z hz
    simp only [Metric.mem_sphere, dist_zero_right, abs_of_pos hr] at hz
    exact hz
  have hsph' : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖z‖ = r := by
    intro z hz
    simpa only [Metric.mem_sphere, dist_zero_right] using hz
  have h := rouche_of_norm_lt (c := (0 : ℂ)) (R := r) (fun w => -(c' * denomC β w))
    (numerA γ α)
    (fun z _ => (analyticAt_const.mul ((differentiable_denomC (β := β)).analyticAt z)).neg)
    (fun z _ => (differentiable_numerA (γ := γ) (α := α)).analyticAt z)
    (fun z hz => by
      rw [norm_neg, norm_mul]
      exact norm_numerA_lt_neg hγ hα hβ hnd hr hCr hc' (hsph z hz))
  have hfd : ∀ z : ℂ, deriv (fun w => -(c' * denomC β w)) z = -(c' * deriv (denomC β) z) :=
    fun z => (((differentiable_denomC (β := β) z).hasDerivAt.const_mul c').neg).deriv
  have hcongr : Set.EqOn (fun z => deriv (fun w => -(c' * denomC β w)) z / (-(c' * denomC β z)))
      (fun z => deriv (denomC β) z / denomC β z) (Metric.sphere (0 : ℂ) r) := by
    intro z hz
    have hCz : denomC β z ≠ 0 := denomC_ne_zero_of_norm_eq hβ hCr (hsph' z hz)
    simp only [hfd]
    field_simp
  have hpt : ∀ w : ℂ, -(c' * denomC β w) + numerA γ α w = levelFn γ α β c' w := fun w => by
    rw [levelFn]; ring
  refine (circleIntegral.integral_congr hr.le hcongr).symm.trans ?_
  simpa only [hpt] using h

/-! ## The endpoints of the homotopy

As `c' ↑ 0` the level function tends to `A`, and as `c' → -∞` its normalization tends to `C`.
The two limit zero counts inside the disk are the paper's `#\{i : x_i < τ\}` and
`#\{j : y_j < |τ|\}`; here they are computed exactly, as `zeroCount` and `poleCount`. -/

/-- The level function at level `0` is the numerator: `g_0 = A`. -/
theorem levelFn_zero_eq_numerA : levelFn γ α β 0 = numerA γ α := by
  funext z
  rw [levelFn, zero_mul, sub_zero]

/-- **The `c' ↑ 0` endpoint of the homotopy.**  The zeros of `g_0 = A` in `|t| < r` are exactly
the `α_i^{-1} < r`, so there are `Z(r)` of them for injective parameters — the paper's
`#\{i : x_i < τ\} = k`. -/
theorem numerA_roots_ball (hα : ∀ i, 0 < α i) {r : ℝ} :
    {z : ℂ | numerA γ α z = 0 ∧ ‖z‖ < r}
      = (fun i => (((α i)⁻¹ : ℝ) : ℂ)) '' {i | (α i)⁻¹ < r} := by
  ext z
  simp only [Set.mem_image]
  constructor
  · rintro ⟨hz, hnorm⟩
    obtain ⟨i, rfl⟩ := (numerA_eq_zero_iff hα).mp hz
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hα i))] at hnorm
    exact ⟨i, hnorm, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(numerA_eq_zero_iff hα).mpr ⟨i, rfl⟩, ?_⟩
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hα i))]

/-- **The `c' → -∞` endpoint of the homotopy.**  The zeros of `C` in `|t| < r` are exactly the
`-β_j^{-1}` with `β_j^{-1} < r`, so there are `P(r)` of them — the paper's
`#\{j : y_j < |τ|\} = k`. -/
theorem denomC_roots_ball (hβ : ∀ j, 0 < β j) {r : ℝ} :
    {z : ℂ | denomC β z = 0 ∧ ‖z‖ < r}
      = (fun j => ((-(β j)⁻¹ : ℝ) : ℂ)) '' {j | (β j)⁻¹ < r} := by
  ext z
  simp only [Set.mem_image]
  constructor
  · rintro ⟨hz, hnorm⟩
    obtain ⟨j, rfl⟩ := (denomC_eq_zero_iff hβ).mp hz
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by simpa using inv_pos.mpr (hβ j))] at hnorm
    exact ⟨j, show (β j)⁻¹ < r by linarith, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    have hj' : (β j)⁻¹ < r := hj
    refine ⟨(denomC_eq_zero_iff hβ).mpr ⟨j, rfl⟩, ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by simpa using inv_pos.mpr (hβ j))]
    linarith

/-- **The multiplicity of a numerator zero.**  `A = e^{-γt}∏_i(1 - α_i t)` vanishes at `z` to the
order `#\{i : α_i^{-1} = z\}`: a parameter repeated `m` times contributes a zero of order `m`.
Nothing here assumes the `α_i` distinct. -/
theorem analyticOrderAt_numerA (hα : ∀ i, 0 < α i) (z : ℂ) :
    (analyticOrderAt (numerA γ α) z).toNat
      = (Finset.univ.filter fun i => (((α i)⁻¹ : ℝ) : ℂ) = z).card := by
  classical
  set s : Finset (Fin a) := Finset.univ.filter fun i => (((α i)⁻¹ : ℝ) : ℂ) = z with hsdef
  have hmem : ∀ i, i ∈ s ↔ (((α i)⁻¹ : ℝ) : ℂ) = z := by
    intro i; rw [hsdef]; simp
  have hαne : ∀ i, ((α i : ℝ) : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.mpr (hα i).ne'
  -- at an index of `s` the factor is `-α_i·(w - z)`
  have hfac : ∀ i ∈ s, ∀ w : ℂ, 1 - (α i : ℂ) * w = -(α i : ℂ) * (w - z) := by
    intro i hi w
    have hne := hαne i
    rw [← (hmem i).mp hi]
    push_cast
    field_simp
    ring
  set g : ℂ → ℂ := fun w => Complex.exp (-(γ : ℂ) * w) *
    ((∏ i ∈ s, -(α i : ℂ)) * ∏ i ∈ sᶜ, (1 - (α i : ℂ) * w)) with hgdef
  have hprod : ∀ w : ℂ, numerA γ α w = (w - z) ^ s.card * g w := by
    intro w
    rw [numerA, hgdef, ← Finset.prod_mul_prod_compl s fun i => 1 - (α i : ℂ) * w,
      Finset.prod_congr rfl fun i hi => hfac i hi w, Finset.prod_mul_distrib,
      Finset.prod_const]
    ring
  have hgdiff : Differentiable ℂ g :=
    ((differentiable_id.const_mul _).cexp).mul
      ((Differentiable.fun_finsetProd fun _ _ =>
        (differentiable_const (1 : ℂ)).sub (differentiable_id.const_mul _)).const_mul _)
  have hgz : g z ≠ 0 := by
    refine mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero ?_ ?_)
    · exact Finset.prod_ne_zero_iff.mpr fun i _ => neg_ne_zero.mpr (hαne i)
    · refine Finset.prod_ne_zero_iff.mpr fun i hi hzero => ?_
      refine (Finset.mem_compl.mp hi) ((hmem i).mpr ?_)
      have h1 : (α i : ℂ) * z = 1 := by linear_combination -hzero
      push_cast
      exact inv_eq_of_mul_eq_one_right h1
  have hord : analyticOrderAt (numerA γ α) z = (s.card : ℕ∞) :=
    ((differentiable_numerA (γ := γ) (α := α)).analyticAt z).analyticOrderAt_eq_natCast.mpr
      ⟨g, hgdiff.analyticAt z, hgz,
        Filter.Eventually.of_forall fun w => by simpa [smul_eq_mul] using hprod w⟩
  rw [hord]
  simp

/-- **The multiplicity of a denominator zero.**  `C = ∏_j(1 + β_j t)` vanishes at `z` to the
order `#\{j : -β_j^{-1} = z\}`, with no distinctness assumed. -/
theorem analyticOrderAt_denomC (hβ : ∀ j, 0 < β j) (z : ℂ) :
    (analyticOrderAt (denomC β) z).toNat
      = (Finset.univ.filter fun j => ((-(β j)⁻¹ : ℝ) : ℂ) = z).card := by
  classical
  set s : Finset (Fin b) := Finset.univ.filter fun j => ((-(β j)⁻¹ : ℝ) : ℂ) = z with hsdef
  have hmem : ∀ j, j ∈ s ↔ ((-(β j)⁻¹ : ℝ) : ℂ) = z := by
    intro j; rw [hsdef]; simp
  have hβne : ∀ j, ((β j : ℝ) : ℂ) ≠ 0 := fun j => Complex.ofReal_ne_zero.mpr (hβ j).ne'
  have hfac : ∀ j ∈ s, ∀ w : ℂ, 1 + (β j : ℂ) * w = (β j : ℂ) * (w - z) := by
    intro j hj w
    have hne := hβne j
    rw [← (hmem j).mp hj]
    push_cast
    field_simp
    ring
  set g : ℂ → ℂ := fun w =>
    (∏ j ∈ s, (β j : ℂ)) * ∏ j ∈ sᶜ, (1 + (β j : ℂ) * w) with hgdef
  have hprod : ∀ w : ℂ, denomC β w = (w - z) ^ s.card * g w := by
    intro w
    rw [denomC, hgdef, ← Finset.prod_mul_prod_compl s fun j => 1 + (β j : ℂ) * w,
      Finset.prod_congr rfl fun j hj => hfac j hj w, Finset.prod_mul_distrib,
      Finset.prod_const]
    ring
  have hgdiff : Differentiable ℂ g :=
    (Differentiable.fun_finsetProd fun _ _ =>
      (differentiable_const (1 : ℂ)).add (differentiable_id.const_mul _)).const_mul _
  have hgz : g z ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · exact Finset.prod_ne_zero_iff.mpr fun j _ => hβne j
    · refine Finset.prod_ne_zero_iff.mpr fun j hj hzero => ?_
      refine (Finset.mem_compl.mp hj) ((hmem j).mpr ?_)
      have h1 : (β j : ℂ) * (-z) = 1 := by linear_combination -hzero
      push_cast
      rw [inv_eq_of_mul_eq_one_right h1, neg_neg]
  have hord : analyticOrderAt (denomC β) z = (s.card : ℕ∞) :=
    ((differentiable_denomC (β := β)).analyticAt z).analyticOrderAt_eq_natCast.mpr
      ⟨g, hgdiff.analyticAt z, hgz,
        Filter.Eventually.of_forall fun w => by simpa [smul_eq_mul] using hprod w⟩
  rw [hord]
  simp

/-- **The `c' ↑ 0` endpoint count, with multiplicity.**  The zeros of `g_0 = A` in `|t| < r`,
counted with multiplicity, number `Z(r)` — the paper's `#\{i : x_i < τ\}`, which counts the
parameter indices below `r` and not the distinct points they occupy.  This is the count the
Rouché step consumes, and it holds whether or not the `α_i` repeat. -/
theorem sum_analyticOrder_numerA_eq_zeroCount (hα : ∀ i, 0 < α i) {r : ℝ} :
    ∑ z ∈ (Finset.univ.filter fun i => (α i)⁻¹ < r).image
        (fun i => (((α i)⁻¹ : ℝ) : ℂ)),
      (analyticOrderAt (numerA γ α) z).toNat = zeroCount α r := by
  classical
  set S : Finset (Fin a) := Finset.univ.filter fun i => (α i)⁻¹ < r with hSdef
  set F : Fin a → ℂ := fun i => (((α i)⁻¹ : ℝ) : ℂ) with hFdef
  have hfib : ∀ z ∈ S.image F,
      (Finset.univ.filter fun i => F i = z) = S.filter fun i => F i = z := by
    intro z hz
    obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp hz
    have hi₀' : (α i₀)⁻¹ < r := by rw [hSdef] at hi₀; simpa using hi₀
    ext i
    refine ⟨fun hi => ?_, fun hi => Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩⟩
    have hFi : F i = F i₀ := (Finset.mem_filter.mp hi).2
    have heq : (α i)⁻¹ = (α i₀)⁻¹ := Complex.ofReal_injective hFi
    refine Finset.mem_filter.mpr ⟨?_, hFi⟩
    rw [hSdef]
    simpa using (heq ▸ hi₀' : (α i)⁻¹ < r)
  calc ∑ z ∈ S.image F, (analyticOrderAt (numerA γ α) z).toNat
      = ∑ z ∈ S.image F, (Finset.univ.filter fun i => F i = z).card :=
        Finset.sum_congr rfl fun z _ => analyticOrderAt_numerA hα z
    _ = ∑ z ∈ S.image F, (S.filter fun i => F i = z).card :=
        Finset.sum_congr rfl fun z hz => by rw [hfib z hz]
    _ = S.card := (Finset.card_eq_sum_card_image F S).symm
    _ = zeroCount α r := rfl

/-- **The `c' → -∞` endpoint count, with multiplicity.**  The zeros of `C` in `|t| < r`,
counted with multiplicity, number `P(r)` — the paper's `#\{j : y_j < |τ|\}`, again an index
count, so a repeated `β_j` is counted once per index. -/
theorem sum_analyticOrder_denomC_eq_poleCount (hβ : ∀ j, 0 < β j) {r : ℝ} :
    ∑ z ∈ (Finset.univ.filter fun j => (β j)⁻¹ < r).image
        (fun j => ((-(β j)⁻¹ : ℝ) : ℂ)),
      (analyticOrderAt (denomC β) z).toNat = poleCount β r := by
  classical
  set S : Finset (Fin b) := Finset.univ.filter fun j => (β j)⁻¹ < r with hSdef
  set F : Fin b → ℂ := fun j => ((-(β j)⁻¹ : ℝ) : ℂ) with hFdef
  have hfib : ∀ z ∈ S.image F,
      (Finset.univ.filter fun j => F j = z) = S.filter fun j => F j = z := by
    intro z hz
    obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_image.mp hz
    have hj₀' : (β j₀)⁻¹ < r := by rw [hSdef] at hj₀; simpa using hj₀
    ext j
    refine ⟨fun hj => ?_, fun hj => Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2⟩⟩
    have hFj : F j = F j₀ := (Finset.mem_filter.mp hj).2
    have heq : (β j)⁻¹ = (β j₀)⁻¹ := neg_injective (Complex.ofReal_injective hFj)
    refine Finset.mem_filter.mpr ⟨?_, hFj⟩
    rw [hSdef]
    simpa using (heq ▸ hj₀' : (β j)⁻¹ < r)
  calc ∑ z ∈ S.image F, (analyticOrderAt (denomC β) z).toNat
      = ∑ z ∈ S.image F, (Finset.univ.filter fun j => F j = z).card :=
        Finset.sum_congr rfl fun z _ => analyticOrderAt_denomC hβ z
    _ = ∑ z ∈ S.image F, (S.filter fun j => F j = z).card :=
        Finset.sum_congr rfl fun z hz => by rw [hfib z hz]
    _ = S.card := (Finset.card_eq_sum_card_image F S).symm
    _ = poleCount β r := rfl

/-- **The `c' ↑ 0` endpoint, stated on the zero set itself.**  Any finset enumerating the zeros
of `g_0 = A` in `|t| < r` sums its multiplicities to `Z(r)`.  This is the form the Rouché count
consumes, and it is `ArgPrinciple.sum_analyticOrder_levelFn_eq_zeroCount` at the endpoint of the
homotopy. -/
theorem sum_analyticOrder_numerA_roots_eq_zeroCount (hα : ∀ i, 0 < α i) {r : ℝ}
    (s : Finset ℂ) (hs : ∀ w, w ∈ s ↔ (numerA γ α w = 0 ∧ ‖w‖ < r)) :
    ∑ w ∈ s, (analyticOrderAt (numerA γ α) w).toNat = zeroCount α r := by
  classical
  have hset : s = (Finset.univ.filter fun i => (α i)⁻¹ < r).image
      fun i => (((α i)⁻¹ : ℝ) : ℂ) := by
    ext w
    rw [hs w]
    have hmem := Set.ext_iff.mp (numerA_roots_ball (γ := γ) (α := α) hα (r := r)) w
    simp only [Set.mem_ofPred_eq, Set.mem_image] at hmem
    rw [hmem]
    simp [Finset.mem_image, Finset.mem_filter]
  rw [hset]
  exact sum_analyticOrder_numerA_eq_zeroCount hα

/-- **The `c' → -∞` endpoint, stated on the zero set itself.**  Any finset enumerating the zeros
of `C` in `|t| < r` sums its multiplicities to `P(r)`. -/
theorem sum_analyticOrder_denomC_roots_eq_poleCount (hβ : ∀ j, 0 < β j) {r : ℝ}
    (s : Finset ℂ) (hs : ∀ w, w ∈ s ↔ (denomC β w = 0 ∧ ‖w‖ < r)) :
    ∑ w ∈ s, (analyticOrderAt (denomC β) w).toNat = poleCount β r := by
  classical
  have hset : s = (Finset.univ.filter fun j => (β j)⁻¹ < r).image
      fun j => ((-(β j)⁻¹ : ℝ) : ℂ) := by
    ext w
    rw [hs w]
    have hmem := Set.ext_iff.mp (denomC_roots_ball (β := β) hβ (r := r)) w
    simp only [Set.mem_ofPred_eq, Set.mem_image] at hmem
    rw [hmem]
    simp [Finset.mem_image, Finset.mem_filter]
  rw [hset]
  exact sum_analyticOrder_denomC_eq_poleCount hβ

/-- **No zero of `A` on a circle avoiding the parameter reciprocals.**  Every zero of `A` is one
of the real points `α_i^{-1}`, so a radius that is none of them carries none — the "and none on
`|t| = r`" that the endpoint separation needs alongside the count. -/
theorem numerA_ne_zero_on_sphere (hα : ∀ i, 0 < α i) {r : ℝ} (hr : ∀ i, (α i)⁻¹ ≠ r)
    {z : ℂ} (hz : ‖z‖ = r) : numerA γ α z ≠ 0 := by
  intro h
  obtain ⟨i, rfl⟩ := (numerA_eq_zero_iff hα).mp h
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hα i))] at hz
  exact hr i hz

/-- The clause-2 twin of `numerA_ne_zero_on_sphere`: the zeros of `C` are the `-β_j^{-1}`, of
modulus `β_j^{-1}`, so a radius avoiding those carries none. -/
theorem denomC_ne_zero_on_sphere (hβ : ∀ j, 0 < β j) {r : ℝ} (hr : ∀ j, (β j)⁻¹ ≠ r)
    {z : ℂ} (hz : ‖z‖ = r) : denomC β z ≠ 0 := by
  intro h
  obtain ⟨j, rfl⟩ := (denomC_eq_zero_iff hβ).mp h
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_neg (by simpa using inv_pos.mpr (hβ j))] at hz
  exact hr j (by linarith)

/-- The distinct-parameter specialization of `sum_analyticOrder_numerA_eq_zeroCount`: with the
`α_i` injective every zero of `A` is simple, so the *points* of the zero set in `|t| < r`
number `Z(r)` as well. -/
theorem card_numerA_roots_ball (hinj : Function.Injective α) {r : ℝ} :
    ((Finset.univ.filter fun i => (α i)⁻¹ < r).image
        fun i => (((α i)⁻¹ : ℝ) : ℂ)).card = zeroCount α r := by
  rw [zeroCount, Finset.card_image_of_injective]
  intro i j hij
  have h : (((α i)⁻¹ : ℝ) : ℂ) = (((α j)⁻¹ : ℝ) : ℂ) := hij
  exact hinj (inv_injective (Complex.ofReal_injective h))

/-- The distinct-parameter specialization of `sum_analyticOrder_denomC_eq_poleCount`. -/
theorem card_denomC_roots_ball (hinj : Function.Injective β) {r : ℝ} :
    ((Finset.univ.filter fun j => (β j)⁻¹ < r).image
        fun j => ((-(β j)⁻¹ : ℝ) : ℂ)).card = poleCount β r := by
  rw [poleCount, Finset.card_image_of_injective]
  intro i j hij
  have h : ((-(β i)⁻¹ : ℝ) : ℂ) = ((-(β j)⁻¹ : ℝ) : ℂ) := hij
  exact hinj (inv_injective (neg_injective (Complex.ofReal_injective h)))

/-! ## The coalescing pair

The proof of `lem:radial-rank` needs more than the count: it needs to know that at `c' = c` the
two level roots that meet at `τ` arrive from opposite sides of the circle.  That half is
elementary — the symbol vanishes at both ends of the gap `(x_k, x_{k+1})` and reaches `c` at
`τ`, so every intermediate level is attained once on each side by the intermediate value
theorem.  No monotonicity of `f` and no critical-point uniqueness is needed for it. -/

theorem continuous_numerAReal : Continuous (numerAReal γ α) := by
  unfold numerAReal
  fun_prop

theorem continuous_denomCReal : Continuous (denomCReal β) := by
  unfold denomCReal
  fun_prop

theorem continuousOn_symbolFReal (hβ : ∀ j, 0 < β j) {s : Set ℝ} (hs : ∀ t ∈ s, 0 ≤ t) :
    ContinuousOn (symbolFReal γ α β) s :=
  continuous_numerAReal.continuousOn.div continuous_denomCReal.continuousOn
    fun t ht => (denomCReal_pos_of_nonneg hβ (hs t ht)).ne'

/-- The symbol vanishes at each numerator parameter reciprocal — these are the `x_i` bounding
the gaps `lem:radial-rank` works in. -/
theorem symbolFReal_inv_eq_zero (hα : ∀ i, 0 < α i) (i : Fin a) :
    symbolFReal γ α β (α i)⁻¹ = 0 := by
  have hzero : numerAReal γ α (α i)⁻¹ = 0 := by
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
    field_simp
    rw [div_self (hα i).ne', sub_self]
  rw [symbolFReal, hzero, zero_div]

/-- On the closed positive ray a real point is a level root exactly when the real symbol takes
the level: `g_c(t) = 0 ↔ f(t) = c`. -/
theorem levelFn_ofReal_eq_zero_iff (hβ : ∀ j, 0 < β j) {t : ℝ} (ht : 0 ≤ t) {c : ℝ} :
    levelFn γ α β (c : ℂ) (t : ℂ) = 0 ↔ symbolFReal γ α β t = c := by
  have hD : denomCReal β t ≠ 0 := (denomCReal_pos_of_nonneg hβ ht).ne'
  rw [levelFn, numerA_ofReal, denomC_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.ofReal_eq_zero, sub_eq_zero, symbolFReal, div_eq_iff hD]

/-- **Paper `lem:radial-rank`, the coalescing pair.**  Let `0 ≤ u < τ < v` with `f(u) = f(v) = 0`
— consecutive numerator zeros — and let `c = f(τ) < 0` be the critical value.  Then every level
`c'` with `c < c' < 0` is attained at a point of `(u,τ)` and at a point of `(τ,v)`: one level
root strictly inside the disk `|t| < τ` and one strictly outside.  These are the two roots that
coalesce at `τ` when `c' ↓ c`, one of them arriving on the circle from inside, which is what
drops the inner count from `k` to `k-1`.

The intermediate value theorem is the whole proof; neither the uniqueness of the critical point
nor any monotonicity of `f` is used. -/
theorem exists_levelRoot_lt_and_gt (hβ : ∀ j, 0 < β j) {u τ v : ℝ} (hu : 0 ≤ u)
    (huτ : u < τ) (hτv : τ < v) (hfu : symbolFReal γ α β u = 0)
    (hfv : symbolFReal γ α β v = 0) {c c' : ℝ} (hcτ : symbolFReal γ α β τ = c)
    (hlo : c < c') (hhi : c' < 0) :
    (∃ t ∈ Ioo u τ, levelFn γ α β (c' : ℂ) (t : ℂ) = 0) ∧
      ∃ t ∈ Ioo τ v, levelFn γ α β (c' : ℂ) (t : ℂ) = 0 := by
  have hcont : ∀ s : Set ℝ, (∀ t ∈ s, 0 ≤ t) → ContinuousOn (symbolFReal γ α β) s :=
    fun s hs => continuousOn_symbolFReal hβ hs
  constructor
  · have hsub : Ioo (symbolFReal γ α β τ) (symbolFReal γ α β u)
        ⊆ symbolFReal γ α β '' Ioo u τ :=
      intermediate_value_Ioo' huτ.le
        (hcont _ fun t ht => le_trans hu ht.1)
    obtain ⟨t, ht, hval⟩ := hsub (by rw [hcτ, hfu]; exact ⟨hlo, hhi⟩)
    exact ⟨t, ht, (levelFn_ofReal_eq_zero_iff hβ (le_trans hu ht.1.le)).mpr hval⟩
  · have hsub : Ioo (symbolFReal γ α β τ) (symbolFReal γ α β v)
        ⊆ symbolFReal γ α β '' Ioo τ v :=
      intermediate_value_Ioo hτv.le
        (hcont _ fun t ht => le_trans (le_trans hu huτ.le) ht.1)
    obtain ⟨t, ht, hval⟩ := hsub (by rw [hcτ, hfv]; exact ⟨hlo, hhi⟩)
    exact ⟨t, ht, (levelFn_ofReal_eq_zero_iff hβ
      (le_trans (le_trans hu huτ.le) ht.1.le)).mpr hval⟩

/-! ## The coalescence bookkeeping

`Shields.orderStat` is the `k`-th smallest of a finite family of reals, in the min–max form,
re-exported by `Switching`.  The rank statement of `lem:radial-rank` is a statement about it:
with `m` level roots of modulus strictly below `|τ|` and a double root *on* the circle, the
ordered moduli carry `|τ|` at positions `m` and `m+1`, i.e. at modulus ranks `m+1` and `m+2`.
That is `Shields.orderStat_pair_eq_of_coalescence`, over the counting characterization
`Shields.orderStat_eq_of_card`. -/

/-- Non-vacuity of the bookkeeping: with moduli `1, 2, 3, 3` the coalescence value `3` sits at
the ordered positions `2` and `3`, which are the modulus ranks `3` and `4` of the paper's
one-based counting. -/
example : orderStat 2 (![1, 2, 3, 3] : Fin 4 → ℝ) = 3
    ∧ orderStat 3 (![1, 2, 3, 3] : Fin 4 → ℝ) = 3 := by
  refine orderStat_pair_eq_of_coalescence _ (m := 2) ?_ ?_
  · have h : (Finset.univ.filter fun i : Fin 4 => (![1, 2, 3, 3] : Fin 4 → ℝ) i < 3)
        = {0, 1} := by
      ext i
      fin_cases i <;> norm_num
    rw [h]
    decide
  · have h : (Finset.univ.filter fun i : Fin 4 => (![1, 2, 3, 3] : Fin 4 → ℝ) i = 3)
        = {2, 3} := by
      ext i
      fin_cases i <;> norm_num <;> decide
    rw [h]
    decide

/-! ## The critical circle carries only `τ`

`RootCount.eq_of_levelFn_eq_zero_of_norm_eq` is `lem:radial-rank`'s step 2, and it still asks
that the competing point not be a pole of `f`.  That hypothesis is free: a pole is never a
level root. -/

/-- **Paper `lem:radial-rank`, step 2, with the pole hypothesis discharged.**  At a real
critical level, every level root of modulus `|τ|` is `τ` itself. -/
theorem eq_of_mem_critical_circle (hγ : 0 ≤ γ) (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hnd : 0 < γ ∨ a ≠ 0 ∨ b ≠ 0) {τ : ℝ} (hC : denomC β (τ : ℂ) ≠ 0)
    (hA : numerA γ α (τ : ℂ) ≠ 0) {w : ℂ} (hw : ‖w‖ = ‖(τ : ℂ)‖)
    (hlev : levelFn γ α β (symbolF γ α β (τ : ℂ)) w = 0) : w = (τ : ℂ) := by
  have hCw : denomC β w ≠ 0 := by
    intro h
    exact levelFn_ne_zero_of_denomC_eq_zero (γ := γ) (c := symbolF γ α β (τ : ℂ)) hα hβ h hlev
  exact RootCount.eq_of_levelFn_eq_zero_of_norm_eq hγ hα hβ hnd hC hA hw hCw hlev

/-- The level roots on the critical circle are the single point `τ`: `lem:radial-rank`'s
"exactly two zeros of `g_c`, counted with multiplicity, lie on `|t| = |τ|`" has all of its
multiplicity at one point. -/
theorem levelRoots_inter_circle (hγ : 0 ≤ γ) (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hnd : 0 < γ ∨ a ≠ 0 ∨ b ≠ 0) {τ : ℝ} (hC : denomC β (τ : ℂ) ≠ 0)
    (hA : numerA γ α (τ : ℂ) ≠ 0) :
    {w : ℂ | levelFn γ α β (symbolF γ α β (τ : ℂ)) w = 0 ∧ ‖w‖ = |τ|} = {(τ : ℂ)} := by
  have hnorm : ‖((τ : ℝ) : ℂ)‖ = |τ| := by rw [Complex.norm_real, Real.norm_eq_abs]
  ext w
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨hlev, hw⟩
    exact eq_of_mem_critical_circle hγ hα hβ hnd hC hA (by rw [hw, hnorm]) hlev
  · rintro rfl
    exact ⟨levelFn_self_eq_zero hC, hnorm⟩

/-! ## `lem:radial-rank` assembled

The two clauses in the shape the paper states them.  `t` enumerates the level roots at the
critical level with multiplicity; `hstable` is the count the Rouché homotopy produces, and it
is the one statement here that is assumed rather than proved. -/

/-- **Paper `lem:radial-rank`, clause 1.**  Let `τ > 0` be a real critical point with
`f(τ) < 0` and exactly `k` numerator zeros in `(0,τ)`, so `Z(τ) = k`.  Then the double level
point at `τ` occupies modulus ranks `k` and `k+1`: the moduli of the level roots, in increasing
order, carry `τ` at the zero-based positions `k-1` and `k`.

`hstable` is the paper's count — `k-1` level roots strictly inside the disk — which its proof
obtains by running Rouché along the segment of levels `(f(τ), 0)` and evaluating at the
endpoint `c' ↑ 0`, where `numerA_roots_ball` gives `Z(τ) = k`.  The Rouché step is
`circleIntegral_logDeriv_levelFn_eq_numerA`, which fixes the counting integral along the whole
segment, and `ArgPrinciple.sum_analyticOrder_levelFn_eq_zeroCount` turns it into a count.  What
stood between that and `hstable` is closed in `CriticalLevel`, which reaches the critical level
without a limit.

`hdouble` is the double zero of `Rigidity.levelFn_order_two`, read on the enumeration:
`τ` occurs at least twice.  The proof converts it into a statement about *moduli* through
`eq_of_mem_critical_circle`, which is where step 2 of the lemma is consumed. -/
theorem radial_rank_pos (hγ : 0 ≤ γ) (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hnd : 0 < γ ∨ a ≠ 0 ∨ b ≠ 0) {τ : ℝ} (hτ : 0 < τ) (hA : numerA γ α (τ : ℂ) ≠ 0)
    {k n : ℕ} (hk : zeroCount α τ = k) (t : Fin n → ℂ)
    (hroot : ∀ ν, levelFn γ α β (symbolF γ α β (τ : ℂ)) (t ν) = 0)
    (hstable : (Finset.univ.filter fun ν => ‖t ν‖ < τ).card + 1 = zeroCount α τ)
    (hdouble : 2 ≤ (Finset.univ.filter fun ν => t ν = (τ : ℂ)).card) :
    orderStat (k - 1) (fun ν => ‖t ν‖) = τ ∧ orderStat k (fun ν => ‖t ν‖) = τ := by
  classical
  have hC : denomC β (τ : ℂ) ≠ 0 := denomC_ofReal_ne_zero_of_nonneg hβ hτ.le
  have hnorm : ‖((τ : ℝ) : ℂ)‖ = τ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]
  -- on the critical circle the only level root is `τ`, so the two filters agree
  have hfilter : (Finset.univ.filter fun ν => ‖t ν‖ = τ)
      = Finset.univ.filter fun ν => t ν = (τ : ℂ) := by
    refine Finset.filter_congr fun ν _ => ?_
    constructor
    · intro h
      exact eq_of_mem_critical_circle hγ hα hβ hnd hC hA (by rw [h, hnorm]) (hroot ν)
    · intro h
      rw [h, hnorm]
  rw [hk] at hstable
  set m := (Finset.univ.filter fun ν => ‖t ν‖ < τ).card with hm
  have hkm : k - 1 = m := by omega
  have hk' : k = m + 1 := by omega
  obtain ⟨h1, h2⟩ :=
    orderStat_pair_eq_of_coalescence (fun ν => ‖t ν‖) (m := m) (τ := τ) rfl
      (by rw [hfilter]; exact hdouble)
  exact ⟨by rw [hkm]; exact h1, by rw [hk']; exact h2⟩

/-- **Paper `lem:radial-rank`, clause 2.**  Let `τ = -r < 0` be a real critical point with
`f(τ) < 0` and exactly `k` denominator poles in `(-r, 0)`, so `P(r) = k`.  Then the double
level point at `τ` occupies modulus ranks `k` and `k+1`.

The homotopy runs out to `-∞` rather than up to `0`: `levelFn_ne_zero_on_circle_of_gt` keeps
`|t| = r` free of roots for every level below `f(τ)`,
`circleIntegral_logDeriv_levelFn_eq_denomC` fixes the counting integral along it, and the
endpoint count is `denomC_roots_ball`, `P(r) = k`.  As in clause 1 the resulting count is
`hstable`. -/
theorem radial_rank_neg (hγ : 0 ≤ γ) (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hnd : 0 < γ ∨ a ≠ 0 ∨ b ≠ 0) {r : ℝ} (hr : 0 < r)
    (hC : denomC β ((-r : ℝ) : ℂ) ≠ 0)
    {k n : ℕ} (hk : poleCount β r = k) (t : Fin n → ℂ)
    (hroot : ∀ ν, levelFn γ α β (symbolF γ α β ((-r : ℝ) : ℂ)) (t ν) = 0)
    (hstable : (Finset.univ.filter fun ν => ‖t ν‖ < r).card + 1 = poleCount β r)
    (hdouble : 2 ≤ (Finset.univ.filter fun ν => t ν = ((-r : ℝ) : ℂ)).card) :
    orderStat (k - 1) (fun ν => ‖t ν‖) = r ∧ orderStat k (fun ν => ‖t ν‖) = r := by
  classical
  have hA : numerA γ α ((-r : ℝ) : ℂ) ≠ 0 :=
    numerA_ofReal_ne_zero_of_nonpos hα (by linarith)
  have hnorm : ‖((-r : ℝ) : ℂ)‖ = r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith : (-r : ℝ) < 0)]
    ring
  have hfilter : (Finset.univ.filter fun ν => ‖t ν‖ = r)
      = Finset.univ.filter fun ν => t ν = ((-r : ℝ) : ℂ) := by
    refine Finset.filter_congr fun ν _ => ?_
    constructor
    · intro h
      exact eq_of_mem_critical_circle hγ hα hβ hnd hC hA (by rw [h, hnorm]) (hroot ν)
    · intro h
      rw [h, hnorm]
  rw [hk] at hstable
  set m := (Finset.univ.filter fun ν => ‖t ν‖ < r).card with hm
  have hkm : k - 1 = m := by omega
  have hk' : k = m + 1 := by omega
  obtain ⟨h1, h2⟩ :=
    orderStat_pair_eq_of_coalescence (fun ν => ‖t ν‖) (m := m) (τ := r) rfl
      (by rw [hfilter]; exact hdouble)
  exact ⟨by rw [hkm]; exact h1, by rw [hk']; exact h2⟩

end RadialRank

/-! ## Axiom footprint -/

/-- info: 'EdreiClass.RadialRank.sign_symbolFReal_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RadialRank.sign_symbolFReal_pos

/-- info: 'EdreiClass.RadialRank.sign_symbolFReal_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RadialRank.sign_symbolFReal_neg

/-- info: 'EdreiClass.RadialRank.zeroCount_eq_succ_of_crossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RadialRank.zeroCount_eq_succ_of_crossing

/-- info: 'EdreiClass.RadialRank.symbolFReal_mul_neg_of_zero_crossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RadialRank.symbolFReal_mul_neg_of_zero_crossing

/-- info: 'EdreiClass.RadialRank.norm_lt_of_norm_eq_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RadialRank.norm_lt_of_norm_eq_pos

/-- info: 'EdreiClass.RadialRank.norm_lt_of_norm_eq_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RadialRank.norm_lt_of_norm_eq_neg

/-- info: 'EdreiClass.RadialRank.norm_mul_denomC_lt_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RadialRank.norm_mul_denomC_lt_pos

/-- info: 'EdreiClass.RadialRank.norm_numerA_lt_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RadialRank.norm_numerA_lt_neg

/-- info: 'EdreiClass.RadialRank.circleIntegral_logDeriv_levelFn_eq_numerA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms RadialRank.circleIntegral_logDeriv_levelFn_eq_numerA

/-- info: 'EdreiClass.RadialRank.circleIntegral_logDeriv_levelFn_eq_denomC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms RadialRank.circleIntegral_logDeriv_levelFn_eq_denomC

/-- info: 'EdreiClass.RadialRank.levelFn_ne_zero_on_circle_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RadialRank.levelFn_ne_zero_on_circle_of_lt

/-- info: 'EdreiClass.RadialRank.levelFn_ne_zero_on_circle_of_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RadialRank.levelFn_ne_zero_on_circle_of_gt

/-- info: 'EdreiClass.RadialRank.numerA_roots_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RadialRank.numerA_roots_ball

/-- info: 'EdreiClass.RadialRank.denomC_roots_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RadialRank.denomC_roots_ball

/-- info: 'EdreiClass.RadialRank.analyticOrderAt_numerA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RadialRank.analyticOrderAt_numerA

/-- info: 'EdreiClass.RadialRank.analyticOrderAt_denomC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RadialRank.analyticOrderAt_denomC

/-- info: 'EdreiClass.RadialRank.sum_analyticOrder_numerA_eq_zeroCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RadialRank.sum_analyticOrder_numerA_eq_zeroCount

/-- info: 'EdreiClass.RadialRank.sum_analyticOrder_denomC_eq_poleCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RadialRank.sum_analyticOrder_denomC_eq_poleCount

/-- info: 'EdreiClass.RadialRank.sum_analyticOrder_numerA_roots_eq_zeroCount' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms RadialRank.sum_analyticOrder_numerA_roots_eq_zeroCount

/-- info: 'EdreiClass.RadialRank.sum_analyticOrder_denomC_roots_eq_poleCount' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms RadialRank.sum_analyticOrder_denomC_roots_eq_poleCount

/-- info: 'EdreiClass.RadialRank.numerA_ne_zero_on_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RadialRank.numerA_ne_zero_on_sphere

/-- info: 'EdreiClass.RadialRank.denomC_ne_zero_on_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RadialRank.denomC_ne_zero_on_sphere

/-- info: 'EdreiClass.RadialRank.card_numerA_roots_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RadialRank.card_numerA_roots_ball

/-- info: 'EdreiClass.RadialRank.card_denomC_roots_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RadialRank.card_denomC_roots_ball

/-- info: 'EdreiClass.RadialRank.levelFn_ofReal_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RadialRank.levelFn_ofReal_eq_zero_iff

/-- info: 'EdreiClass.RadialRank.symbolFReal_inv_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RadialRank.symbolFReal_inv_eq_zero

/-- info: 'EdreiClass.RadialRank.exists_levelRoot_lt_and_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RadialRank.exists_levelRoot_lt_and_gt

/-- info: 'Shields.orderStat_eq_of_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.orderStat_eq_of_card

/-- info: 'Shields.orderStat_pair_eq_of_coalescence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.orderStat_pair_eq_of_coalescence

/-- info: 'EdreiClass.RadialRank.eq_of_mem_critical_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RadialRank.eq_of_mem_critical_circle

/-- info: 'EdreiClass.RadialRank.levelRoots_inter_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RadialRank.levelRoots_inter_circle

/-- info: 'EdreiClass.RadialRank.radial_rank_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RadialRank.radial_rank_pos

/-- info: 'EdreiClass.RadialRank.radial_rank_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RadialRank.radial_rank_neg

end EdreiClass
