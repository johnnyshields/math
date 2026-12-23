/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The endpoint multiplicities of `eq:Pnk`

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, the endpoint
multiplicities `\delta_0(n,k)`, `\delta_1(n,k)` of `eq:Pnk` that
`cor:atomic-compactification` divides by `n - k`.  The closed forms are the
`eq:delta0` and `eq:delta1` of the companion classification, whose appendix
«Rational endpoint-order combinatorics» proves them; the three pieces of that
proof this module carries are the arithmetic ones.

`P_{n,k} = \mathcal D_{n,k}/p^k`, so `\delta_0(n,k)` is
`ord_{p=0} \mathcal D_{n,k} - k`.  `EdreiRecon.EndpointOrder` is where that
identification is made; here are the counts it is made against.

* **The packing minimum.**  `packing_bound` is the lower bound on the size of a
  set of sites meeting every window constraint, proved by the descent
  `S(L) \ge S(L-r)+s`; `periodicSet` is the periodic minimizer and
  `packing_bound_attained` shows it admissible with exactly that cardinality, so
  `packing_isLeast` is an exact minimum.  The two closed forms — a sum of `s`
  ceilings, and `s\lfloor L/r\rfloor + \min(s, L \bmod r)` — are reconciled by
  `sum_ceilDiv_eq_packing` over `Nat` and `sum_ceilDivInt_eq_packing` over `Int`.

* **The fixed-sign valuation.**  `det_pencil_eq_sum_piecewise` expands a pencil
  determinant over subsets of rows; `neg_one_pow_sum_sdiff_shift` is the sign
  collapse `(-1)^{\sum I_C + \sum J_C} = (-1)^{k|C|}` for `I_C = [n] \setminus (C+k)`,
  `J_C = [n] \setminus C`; and `coeff_eq_zero_of_lt_of_fixed_sign` with
  `coeff_ne_zero_of_fixed_sign` say that a polynomial whose coefficient at each
  exponent is a same-signed sum of nonnegative amplitudes has its order at the
  origin equal to the least exponent carrying a strictly positive amplitude.
  `order_eq_min_of_fixed_sign` takes that coefficient form as a hypothesis in its
  type; `EndpointOrder.order_eq_min_of_shiftPencil` discharges it for the pencil
  of `eq:pencil-matrix`.

* **The endpoint arithmetic.**  `rawOrder` is the valuation in the form the
  packing count produces it, `delta0`/`delta1` are `eq:delta0`/`eq:delta1`, and
  `rawOrder_eq_delta0` is the passage between them.
  `delta0_delta1_exclusive` is the exclusivity of the two excess exponents, and
  `rawOrder_zero_b` the pure-polynomial specialization `b = 0`.

`eq:delta0` genuinely needs `Int`: its ceiling arguments `n-a-j+1` are negative
on the range where the count is used (already at `a = 2, b = 0, k = 1, n = 1,
j = 1`), so truncated `Nat` subtraction would read them wrong.  The packing
minimum does not: its hypothesis that `E` contains `0,\ldots,s-1` inside
`{0,\ldots,L-1}` forces `s \le L`, and there `L-j+1` never truncates.  Both
readings are carried, and `ceilDiv_eq_ceilDivInt` identifies them where both
apply.

The skew-hook criterion and the block condition it translates into are not here:
they are theorems about supersymmetric skew Schur functions, carried by
`Shields.Combinatorics.Young.LGVOddTableau`, and enter
`endpoint_order_of_block_condition` as a hypothesis discharged in
`EdreiRecon.EndpointOrder`.

Conventions are re-derived, independently of the Lean, in
`scripts/check_delta_zero_multiplicity.py`: the exact valuations of
`\mathcal D_{n,k}` at both endpoints against the closed forms over a sweep of
`(a,b,k,n)`, the packing minimum by exhaustion, and the `Int` reading of the
ceilings at a negative numerator.

Sorry-free.
-/
open scoped BigOperators

namespace EdreiRecon.Packing

/-! ## Ceiling arithmetic

The appendix writes its counts as ceiling sums, `eq:app-packing-bound` and
`eq:delta0`, and its proofs as floor/remainder recursions.  These lemmas move
between the two forms. -/

/-- The per-term value of the ceiling sum in `eq:app-packing-bound`, over `Nat`.
For `1 ≤ j ≤ min r L` the term `⌈(L-j+1)/r⌉` is `⌊L/r⌋`, raised by one exactly on
the first `L mod r` values of `j`. -/
theorem ceilDiv_tail (r L j : ℕ) (hr : 0 < r) (hjr : j ≤ r) (hjL : j ≤ L) :
    (L - j + 1) ⌈/⌉ r = L / r + (if j ≤ L % r then 1 else 0) := by
  have hmod : r * (L / r) + L % r = L := Nat.div_add_mod L r
  have hlt : L % r < r := Nat.mod_lt _ hr
  have hce : (L - j + 1) ⌈/⌉ r = (L - j) / r + 1 := by
    rw [Nat.ceilDiv_eq_add_pred_div]
    have h : L - j + 1 + r - 1 = L - j + r := by omega
    rw [h, Nat.add_div_right _ hr]
  rw [hce]
  by_cases hjt : j ≤ L % r
  · rw [ite_eq_left hjt]
    have hsplit : L - j = (L % r - j) + r * (L / r) := by omega
    rw [hsplit, Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt (by omega)]
    omega
  · rw [ite_eq_right hjt]
    have hpos : 0 < L / r := by
      rcases Nat.eq_zero_or_pos (L / r) with h | h
      · exfalso
        have hLr : L < r := by
          rcases Nat.div_eq_zero_iff.1 h with h0 | h0
          · omega
          · exact h0
        rw [Nat.mod_eq_of_lt hLr] at hjt
        omega
      · exact h
    obtain ⟨q, hq⟩ : ∃ q, L / r = q + 1 := ⟨L / r - 1, by omega⟩
    rw [hq] at hmod
    have hmul : r * (q + 1) = r * q + r := by ring
    have hsplit : L - j = (r + L % r - j) + r * q := by omega
    rw [hsplit, Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt (by omega), hq]
    omega

/-- **`eq:app-packing-bound`, the two closed forms, over `Nat`.**  The ceiling sum
equals the floor/remainder expression.  The hypothesis `s ≤ L` is inherited from
`lem:app-packing`, whose `E ⊆ {0,…,L-1}` contains `0,…,s-1`; without it the `Nat`
reading of `L-j+1` truncates and the identity fails (already at `r = s = 1`,
`L = 0`). -/
theorem sum_ceilDiv_eq_packing (r s L : ℕ) (hr : 0 < r) (hsr : s ≤ r) (hsL : s ≤ L) :
    ∑ j ∈ Finset.Icc 1 s, (L - j + 1) ⌈/⌉ r = s * (L / r) + min s (L % r) := by
  have hterm : ∀ j ∈ Finset.Icc 1 s,
      (L - j + 1) ⌈/⌉ r = L / r + (if j ≤ L % r then 1 else 0) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact ceilDiv_tail r L j hr (hj.2.trans hsr) (hj.2.trans hsL)
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
    smul_eq_mul, ← Finset.card_filter]
  have hfil : {j ∈ Finset.Icc 1 s | j ≤ L % r} = Finset.Icc 1 (min s (L % r)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]
    omega
  rw [hfil, Nat.card_Icc]
  simp

/-- Ceiling division of an integer by a positive integer.  `eq:delta0` needs this
rather than `Nat.ceilDiv`: its arguments `n-a-j+1` are genuinely negative on the
range of `prop:app-endpoint-orders`. -/
noncomputable def ceilDivInt (x r : ℤ) : ℤ := ⌈(x : ℚ) / (r : ℚ)⌉

/-- The shift `⌈(x+r)/r⌉ = 1 + ⌈x/r⌉`, which is the passage from
`eq:app-order-raw` to `eq:app-order-delta` in `prop:app-endpoint-orders`.  Over
`Int` it is unconditional; the `Nat` reading of the same display is false. -/
theorem ceilDivInt_add_self (x r : ℤ) (hr : r ≠ 0) :
    ceilDivInt (x + r) r = 1 + ceilDivInt x r := by
  have hr' : (r : ℚ) ≠ 0 := Int.cast_ne_zero.2 hr
  unfold ceilDivInt
  have h : ((x + r : ℤ) : ℚ) / (r : ℚ) = (x : ℚ) / (r : ℚ) + 1 := by
    push_cast
    field_simp
  rw [h, Int.ceil_add_one]
  omega

/-- `ceilDivInt` pinned by the interval it names: `⌈x/r⌉ = c` exactly when `x`
lands in `(r(c-1), rc]`.  Every evaluation below goes through this. -/
theorem ceilDivInt_eq_of {x r c : ℤ} (hr : 0 < r) (h1 : r * (c - 1) < x) (h2 : x ≤ r * c) :
    ceilDivInt x r = c := by
  have hrQ : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
  unfold ceilDivInt
  rw [Int.ceil_eq_iff]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hrQ]
    have h : ((r * (c - 1) : ℤ) : ℚ) < ((x : ℤ) : ℚ) := by exact_mod_cast h1
    push_cast at h
    linarith
  · rw [div_le_iff₀ hrQ]
    have h : ((x : ℤ) : ℚ) ≤ ((r * c : ℤ) : ℚ) := by exact_mod_cast h2
    push_cast at h
    linarith

/-- The per-term value of the ceiling sum, over `Int`.  Same statement as
`ceilDiv_tail`, but with no hypothesis `j ≤ L`: over `Int` the argument `L-j+1`
is allowed to be nonpositive and the ceiling reads it correctly. -/
theorem ceilDivInt_tail (r L j : ℕ) (hr : 0 < r) (hjr : j ≤ r) (hj : 1 ≤ j) :
    ceilDivInt ((L : ℤ) - j + 1) (r : ℤ) = (L / r : ℕ) + (if j ≤ L % r then 1 else 0) := by
  have hmod : r * (L / r) + L % r = L := Nat.div_add_mod L r
  have hlt : L % r < r := Nat.mod_lt _ hr
  have hmodZ : (r : ℤ) * ((L / r : ℕ) : ℤ) + ((L % r : ℕ) : ℤ) = (L : ℤ) := by exact_mod_cast hmod
  have hltZ : ((L % r : ℕ) : ℤ) < (r : ℤ) := by exact_mod_cast hlt
  have hrZ : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr
  have hjZ : (1 : ℤ) ≤ (j : ℤ) := by exact_mod_cast hj
  have hjrZ : (j : ℤ) ≤ (r : ℤ) := by exact_mod_cast hjr
  by_cases hjt : j ≤ L % r
  · have hjtZ : (j : ℤ) ≤ ((L % r : ℕ) : ℤ) := by exact_mod_cast hjt
    rw [ite_eq_left hjt]
    refine ceilDivInt_eq_of hrZ ?_ ?_ <;> nlinarith [hmodZ]
  · have hjtZ : ((L % r : ℕ) : ℤ) < (j : ℤ) := by
      exact_mod_cast Nat.lt_of_not_le hjt
    rw [ite_eq_right hjt]
    refine ceilDivInt_eq_of hrZ ?_ ?_ <;> nlinarith [hmodZ]

/-- **`eq:app-packing-bound`, the two closed forms, over `Int`.**  Unlike
`sum_ceilDiv_eq_packing` this needs no `s ≤ L`. -/
theorem sum_ceilDivInt_eq_packing (r s L : ℕ) (hr : 0 < r) (hsr : s ≤ r) :
    ∑ j ∈ Finset.Icc 1 s, ceilDivInt ((L : ℤ) - j + 1) (r : ℤ)
      = s * ((L / r : ℕ) : ℤ) + ((min s (L % r) : ℕ) : ℤ) := by
  have hterm : ∀ j ∈ Finset.Icc 1 s,
      ceilDivInt ((L : ℤ) - j + 1) (r : ℤ)
        = ((L / r : ℕ) : ℤ) + (if j ≤ L % r then (1 : ℤ) else 0) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact ceilDivInt_tail r L j hr (hj.2.trans hsr) hj.1
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc]
  have hcount : ∑ j ∈ Finset.Icc 1 s, (if j ≤ L % r then (1 : ℤ) else 0)
      = ((min s (L % r) : ℕ) : ℤ) := by
    rw [← Finset.sum_filter]
    have hfil : {j ∈ Finset.Icc 1 s | j ≤ L % r} = Finset.Icc 1 (min s (L % r)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]
      omega
    rw [hfil, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    have h : min s (L % r) + 1 - 1 = min s (L % r) := by omega
    rw [h]
  rw [hcount, nsmul_eq_mul]
  have h : s + 1 - 1 = s := by omega
  rw [h]

/-- The `Nat` and `Int` ceiling divisions agree where the `Nat` reading is
faithful, i.e. once `j ≤ L`. -/
theorem ceilDiv_eq_ceilDivInt (r L j : ℕ) (hr : 0 < r) (hjr : j ≤ r) (hj : 1 ≤ j)
    (hjL : j ≤ L) :
    (((L - j + 1) ⌈/⌉ r : ℕ) : ℤ) = ceilDivInt ((L : ℤ) - j + 1) (r : ℤ) := by
  rw [ceilDiv_tail r L j hr hjr hjL, ceilDivInt_tail r L j hr hjr hj]
  split <;> push_cast <;> ring

/-! ## The packing minimum `lem:app-packing`

The lower bound is the appendix's own descent: the last window of `r` sites holds
at least `s` points and is disjoint from the prefix, so `S(L) ≥ S(L-r)+s`, while
`S(L) ≥ min(s,L)` below `r` comes from the prescribed initial sites. -/

/-- **`lem:app-packing`, the lower bound**, in the floor/remainder form of
`eq:app-packing-bound`.  `E` is arbitrary; only its trace on `{0,…,L-1}` is
counted, so the statement is the one the induction needs. -/
theorem card_ge_of_window (r s : ℕ) (hr : 0 < r) (E : Finset ℕ) :
    ∀ L : ℕ, (∀ j, j < s → j < L → j ∈ E) →
      (∀ t, t + r ≤ L → s ≤ (E ∩ Finset.Ico t (t + r)).card) →
      s * (L / r) + min s (L % r) ≤ (E ∩ Finset.range L).card := by
  intro L
  induction L using Nat.strongRecOn with
  | ind L ih =>
    intro hinit hwin
    by_cases hLr : L < r
    · rw [Nat.div_eq_of_lt hLr, Nat.mod_eq_of_lt hLr, Nat.mul_zero, Nat.zero_add]
      have hsub : Finset.range (min s L) ⊆ E ∩ Finset.range L := by
        intro j hj
        rw [Finset.mem_range, lt_min_iff] at hj
        exact Finset.mem_inter.2 ⟨hinit j hj.1 hj.2, Finset.mem_range.2 hj.2⟩
      calc min s L = (Finset.range (min s L)).card := (Finset.card_range _).symm
        _ ≤ _ := Finset.card_le_card hsub
    · rw [Nat.not_lt] at hLr
      have hLr' : L - r + r = L := by omega
      have hunion : E ∩ Finset.range L
          = (E ∩ Finset.range (L - r)) ∪ (E ∩ Finset.Ico (L - r) L) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        constructor
        · rintro ⟨hx, hxL⟩
          by_cases h : x < L - r
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr ⟨hx, by omega, hxL⟩
        · rintro (⟨hx, h⟩ | ⟨hx, h1, h2⟩) <;> exact ⟨hx, by omega⟩
      have hdisj : Disjoint (E ∩ Finset.range (L - r)) (E ∩ Finset.Ico (L - r) L) := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        rw [Finset.mem_inter, Finset.mem_range] at hx
        rw [Finset.mem_inter, Finset.mem_Ico] at hx'
        omega
      have hIH : s * ((L - r) / r) + min s ((L - r) % r) ≤ (E ∩ Finset.range (L - r)).card :=
        ih (L - r) (by omega) (fun j h1 h2 => hinit j h1 (by omega))
          (fun t h => hwin t (by omega))
      have hW : s ≤ (E ∩ Finset.Ico (L - r) L).card := by
        have := hwin (L - r) (by omega)
        rwa [hLr'] at this
      have hdiv : L / r = (L - r) / r + 1 := by
        conv_lhs => rw [← hLr']
        exact Nat.add_div_right _ hr
      have hmodeq : L % r = (L - r) % r := by
        conv_lhs => rw [← hLr']
        exact Nat.add_mod_right _ _
      rw [hunion, Finset.card_union_of_disjoint hdisj, hdiv, hmodeq, Nat.mul_add, Nat.mul_one]
      omega

/-- **`eq:app-periodic-set`**, in the tail coordinate of `lem:app-packing`: the
sites of `{0,…,L-1}` whose residue mod `r` lies below `s`. -/
def periodicSet (r s L : ℕ) : Finset ℕ := {x ∈ Finset.range L | x % r < s}

theorem mem_periodicSet {r s L x : ℕ} : x ∈ periodicSet r s L ↔ x < L ∧ x % r < s := by
  simp [periodicSet]

/-- `eq:app-periodic-set` as the appendix writes it, `{ℓr+j-1 : ℓ ≥ 0, 1 ≤ j ≤ s}`,
agrees with the residue description used here. -/
theorem mem_periodicSet_iff_paper {r s L x : ℕ} (hsr : s ≤ r) :
    x ∈ periodicSet r s L ↔ x < L ∧ ∃ l j, 1 ≤ j ∧ j ≤ s ∧ x = l * r + (j - 1) := by
  rw [mem_periodicSet]
  constructor
  · rintro ⟨hxL, hres⟩
    refine ⟨hxL, x / r, x % r + 1, by omega, by omega, ?_⟩
    have h1 : r * (x / r) + x % r = x := Nat.div_add_mod x r
    have h2 : x / r * r = r * (x / r) := Nat.mul_comm _ _
    omega
  · rintro ⟨hxL, l, j, hj1, hjs, rfl⟩
    refine ⟨hxL, ?_⟩
    have h : (l * r + (j - 1)) % r = j - 1 := by
      rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
    omega

/-- Shift invariance of the residue window count: the number of sites of a length
`r` window lying in `periodicSet` does not depend on where the window starts. -/
private theorem sum_window_shift (r s : ℕ) (t : ℕ) :
    ∑ i ∈ Finset.range r, (if (t + i) % r < s then 1 else 0)
      = ∑ i ∈ Finset.range r, (if i % r < s then 1 else 0) := by
  induction t with
  | zero => simp
  | succ t iht =>
    refine Eq.trans ?_ iht
    have h1 : ∑ i ∈ Finset.range (r + 1), (if (t + i) % r < s then 1 else 0)
        = (∑ i ∈ Finset.range r, (if (t + i) % r < s then 1 else 0))
          + (if (t + r) % r < s then 1 else 0) := Finset.sum_range_succ _ _
    have h2 : ∑ i ∈ Finset.range (r + 1), (if (t + i) % r < s then 1 else 0)
        = (∑ i ∈ Finset.range r, (if (t + (i + 1)) % r < s then 1 else 0))
          + (if (t + 0) % r < s then 1 else 0) := Finset.sum_range_succ' _ _
    have h3 : (t + r) % r = t % r := Nat.add_mod_right t r
    have h4 : ∑ i ∈ Finset.range r, (if (t + (i + 1)) % r < s then 1 else 0)
        = ∑ i ∈ Finset.range r, (if (t + 1 + i) % r < s then 1 else 0) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have h : t + (i + 1) = t + 1 + i := by omega
      rw [h]
    rw [h3] at h1
    rw [h4] at h2
    simp only [Nat.add_zero] at h2
    omega

/-- **`eq:app-periodic-set` is admissible**: every window of `r` consecutive sites
meets it in exactly `s` points, which is `eq:app-block-condition` with equality. -/
theorem card_window_periodic (r s t : ℕ) (hsr : s ≤ r) :
    ({x ∈ Finset.Ico t (t + r) | x % r < s}).card = s := by
  rw [Finset.card_filter, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  rw [sum_window_shift r s t, ← Finset.card_filter]
  have hfil : {i ∈ Finset.range r | i % r < s} = Finset.range s := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, hi2⟩
      rwa [Nat.mod_eq_of_lt hi] at hi2
    · intro hi
      refine ⟨by omega, ?_⟩
      rw [Nat.mod_eq_of_lt (by omega)]
      exact hi
  rw [hfil, Finset.card_range]

/-- **`eq:app-periodic-set` attains `eq:app-packing-bound`.** -/
theorem card_periodicSet (r s : ℕ) (hr : 0 < r) (hsr : s ≤ r) :
    ∀ L : ℕ, (periodicSet r s L).card = s * (L / r) + min s (L % r) := by
  intro L
  induction L using Nat.strongRecOn with
  | ind L ih =>
    by_cases hLr : L < r
    · rw [Nat.div_eq_of_lt hLr, Nat.mod_eq_of_lt hLr, Nat.mul_zero, Nat.zero_add]
      have hfil : periodicSet r s L = Finset.range (min s L) := by
        ext x
        rw [mem_periodicSet, Finset.mem_range, lt_min_iff]
        constructor
        · rintro ⟨hx, hres⟩
          rw [Nat.mod_eq_of_lt (by omega)] at hres
          exact ⟨hres, hx⟩
        · rintro ⟨h1, h2⟩
          refine ⟨h2, ?_⟩
          rw [Nat.mod_eq_of_lt (by omega)]
          exact h1
      rw [hfil, Finset.card_range]
    · rw [Nat.not_lt] at hLr
      have hLr' : L - r + r = L := by omega
      have hunion : periodicSet r s L
          = periodicSet r s (L - r) ∪ {x ∈ Finset.Ico (L - r) (L - r + r) | x % r < s} := by
        ext x
        simp only [mem_periodicSet, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico, hLr']
        constructor
        · rintro ⟨hx, hres⟩
          by_cases h : x < L - r
          · exact Or.inl ⟨h, hres⟩
          · exact Or.inr ⟨⟨by omega, hx⟩, hres⟩
        · rintro (⟨h, hres⟩ | ⟨⟨h1, h2⟩, hres⟩) <;> exact ⟨by omega, hres⟩
      have hdisj : Disjoint (periodicSet r s (L - r))
          {x ∈ Finset.Ico (L - r) (L - r + r) | x % r < s} := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        rw [mem_periodicSet] at hx
        rw [Finset.mem_filter, Finset.mem_Ico] at hx'
        omega
      have hdiv : L / r = (L - r) / r + 1 := by
        conv_lhs => rw [← hLr']
        exact Nat.add_div_right _ hr
      have hmodeq : L % r = (L - r) % r := by
        conv_lhs => rw [← hLr']
        exact Nat.add_mod_right _ _
      rw [hunion, Finset.card_union_of_disjoint hdisj, card_window_periodic r s (L - r) hsr,
        ih (L - r) (by omega), hdiv, hmodeq, Nat.mul_add, Nat.mul_one]
      omega

/-- **`lem:app-packing`, `eq:app-packing-bound`.**  `E ⊆ {0,…,L-1}` contains
`0,…,s-1` and meets every window of `r` consecutive sites in at least `s` points;
then its cardinality is at least the ceiling sum. -/
theorem packing_bound (r s L : ℕ) (hr : 0 < r) (hsr : s ≤ r) (hsL : s ≤ L)
    (E : Finset ℕ) (hE : E ⊆ Finset.range L)
    (hinit : ∀ j, j < s → j ∈ E)
    (hwin : ∀ t, t + r ≤ L → s ≤ (E ∩ Finset.Ico t (t + r)).card) :
    ∑ j ∈ Finset.Icc 1 s, (L - j + 1) ⌈/⌉ r ≤ E.card := by
  rw [sum_ceilDiv_eq_packing r s L hr hsr hsL]
  have := card_ge_of_window r s hr E L (fun j h _ => hinit j h) hwin
  rwa [Finset.inter_eq_left.2 hE] at this

/-- **`lem:app-packing`, sharpness.**  `eq:app-periodic-set` satisfies every
hypothesis of `packing_bound` and its cardinality is exactly the bound, so
`eq:app-packing-bound` is an equality. -/
theorem packing_bound_attained (r s L : ℕ) (hr : 0 < r) (hsr : s ≤ r) (hsL : s ≤ L) :
    periodicSet r s L ⊆ Finset.range L ∧
    (∀ j, j < s → j ∈ periodicSet r s L) ∧
    (∀ t, t + r ≤ L → s ≤ (periodicSet r s L ∩ Finset.Ico t (t + r)).card) ∧
    (periodicSet r s L).card = ∑ j ∈ Finset.Icc 1 s, (L - j + 1) ⌈/⌉ r := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [mem_periodicSet] at hx
    exact Finset.mem_range.2 hx.1
  · intro j hj
    rw [mem_periodicSet]
    refine ⟨by omega, ?_⟩
    rw [Nat.mod_eq_of_lt (by omega)]
    exact hj
  · intro t ht
    have heq : periodicSet r s L ∩ Finset.Ico t (t + r)
        = {x ∈ Finset.Ico t (t + r) | x % r < s} := by
      ext x
      simp only [Finset.mem_inter, mem_periodicSet, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨_, hres⟩, h1, h2⟩
        exact ⟨⟨h1, h2⟩, hres⟩
      · rintro ⟨⟨h1, h2⟩, hres⟩
        exact ⟨⟨by omega, hres⟩, h1, h2⟩
    rw [heq, card_window_periodic r s t hsr]
  · rw [card_periodicSet r s hr hsr L, sum_ceilDiv_eq_packing r s L hr hsr hsL]

/-- **`lem:app-packing` as an exact minimum.**  The bound is attained, so the
minimum of `|E|` over the admissible family is the ceiling sum. -/
theorem packing_isLeast (r s L : ℕ) (hr : 0 < r) (hsr : s ≤ r) (hsL : s ≤ L) :
    IsLeast {c : ℕ | ∃ E : Finset ℕ, E ⊆ Finset.range L ∧ (∀ j, j < s → j ∈ E) ∧
      (∀ t, t + r ≤ L → s ≤ (E ∩ Finset.Ico t (t + r)).card) ∧ E.card = c}
      (∑ j ∈ Finset.Icc 1 s, (L - j + 1) ⌈/⌉ r) := by
  obtain ⟨h1, h2, h3, h4⟩ := packing_bound_attained r s L hr hsr hsL
  refine ⟨⟨periodicSet r s L, h1, h2, h3, h4⟩, ?_⟩
  rintro c ⟨E, hE, hinit, hwin, rfl⟩
  exact packing_bound r s L hr hsr hsL E hE hinit hwin

/-! ## `lem:app-Laplace`

Three pieces are proved: the expansion of the pencil determinant `eq:app-q-pencil`
over subsets of rows, the collapse of the Laplace sign attached to the
complementary pair `(I_C, J_C)`, and the noncancellation that turns the expansion
into `eq:app-valuation-minor`.  What is not proved is the identification of each
subset term with a signed complementary minor — see the module docstring. -/

section LaplaceExpansion

variable {N : Type*} [DecidableEq N] [Fintype N] {R : Type*} [CommRing R]

/-- **The row-subset expansion behind `eq:app-Laplace`.**  A determinant is
multilinear in its rows, so `det (A + B)` expands over the subsets `s` of rows
taken from `A`.  `Finset.piecewise` is the matrix whose rows in `s` come from `A`
and whose remaining rows come from `B`. -/
theorem det_add_eq_sum_piecewise (A B : Matrix N N R) :
    (A + B).det = ∑ s : Finset N, Matrix.det (Matrix.of (s.piecewise A B)) :=
  MultilinearMap.map_add_univ (Matrix.detRowAlternating (R := R) (n := N)).toMultilinearMap A B

/-- The scalars of the pencil `eq:app-q-pencil` leave each subset term with the
exponents `|s|` and `n - |s|` of `eq:app-Laplace`. -/
theorem det_piecewise_smul (A B : Matrix N N R) (c d : R) (s : Finset N) :
    Matrix.det (Matrix.of (s.piecewise (c • A) (d • B)))
      = c ^ s.card * d ^ sᶜ.card * Matrix.det (Matrix.of (s.piecewise A B)) := by
  have hfun : (Matrix.of (s.piecewise (c • A) (d • B)))
      = Matrix.of (fun i => (if i ∈ s then c else d) • (s.piecewise A B) i) := by
    funext i j
    by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi]
  rw [hfun, show Matrix.det (Matrix.of (fun i => (if i ∈ s then c else d) • (s.piecewise A B) i))
      = (∏ i : N, (if i ∈ s then c else d)) • Matrix.det (Matrix.of (s.piecewise A B)) from
    MultilinearMap.map_smul_univ
      (Matrix.detRowAlternating (R := R) (n := N)).toMultilinearMap _ _]
  have hprod : (∏ i : N, (if i ∈ s then c else d)) = c ^ s.card * d ^ sᶜ.card := by
    rw [Finset.prod_ite]
    simp [Finset.filter_notMem_eq_sdiff, Finset.compl_eq_univ_sdiff]
  rw [hprod, smul_eq_mul]

/-- **`eq:app-Laplace` up to the minor identification.**  The determinant of the
pencil `eq:app-q-pencil` is the subset sum with the exponents the appendix
records.  The remaining step — that each `det (s.piecewise A B)` is
`(-1)^(∑ I_C + ∑ J_C)` times a complementary minor of `A` — is what Mathlib does
not supply; its sign is `neg_one_pow_sum_sdiff_shift`. -/
theorem det_pencil_eq_sum_piecewise (A B : Matrix N N R) (p : R) :
    (p • A + (1 - p) • B).det
      = ∑ s : Finset N,
          p ^ s.card * (1 - p) ^ sᶜ.card * Matrix.det (Matrix.of (s.piecewise A B)) := by
  rw [det_add_eq_sum_piecewise]
  exact Finset.sum_congr rfl (fun s _ => det_piecewise_smul A B p (1 - p) s)

end LaplaceExpansion

/-- The index sets of `eq:app-IJ`: `I_C = [n] \ (C+k)` and `J_C = [n] \ C`.  Their
index sums differ from `2 ∑ [n]` by `2 ∑ C + k|C|`. -/
theorem sum_sdiff_shift_add (n k : ℕ) (C : Finset ℕ)
    (hC : C ⊆ Finset.range n) (hCk : C.image (· + k) ⊆ Finset.range n) :
    (∑ i ∈ Finset.range n \ C.image (· + k), i) + (∑ j ∈ Finset.range n \ C, j)
      + (2 * (∑ x ∈ C, x) + k * C.card) = 2 * ∑ x ∈ Finset.range n, x := by
  have hinj : Set.InjOn (· + k) C := fun a _ b _ h => by dsimp only at h; omega
  have himg : ∑ i ∈ C.image (· + k), i = (∑ x ∈ C, x) + k * C.card := by
    rw [Finset.sum_image hinj, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      Nat.mul_comm]
  have h1 : (∑ i ∈ Finset.range n \ C.image (· + k), i) + (∑ i ∈ C.image (· + k), i)
      = ∑ x ∈ Finset.range n, x := Finset.sum_sdiff hCk
  have h2 : (∑ j ∈ Finset.range n \ C, j) + (∑ j ∈ C, j) = ∑ x ∈ Finset.range n, x :=
    Finset.sum_sdiff hC
  rw [himg] at h1
  omega

/-- **The sign step of `lem:app-Laplace`**: the Laplace sign of the complementary
pair `(I_C, J_C)` of `eq:app-IJ` collapses to `(-1)^(k|C|)`, which is what makes
the terms of `eq:app-Laplace` at a fixed exponent share one sign. -/
theorem neg_one_pow_sum_sdiff_shift {R : Type*} [Monoid R] [HasDistribNeg R]
    (n k : ℕ) (C : Finset ℕ)
    (hC : C ⊆ Finset.range n) (hCk : C.image (· + k) ⊆ Finset.range n) :
    (-1 : R) ^ ((∑ i ∈ Finset.range n \ C.image (· + k), i) + (∑ j ∈ Finset.range n \ C, j))
      = (-1 : R) ^ (k * C.card) := by
  have hsum := sum_sdiff_shift_add n k C hC hCk
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (∑ i ∈ Finset.range n \ C.image (· + k), i)
      + (∑ j ∈ Finset.range n \ C, j) + k * C.card = 2 * m :=
    ⟨∑ x ∈ Finset.range n, x - ∑ x ∈ C, x, by omega⟩
  have hsq : ((-1 : R) ^ (k * C.card)) * ((-1 : R) ^ (k * C.card)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hkey : (-1 : R) ^ ((∑ i ∈ Finset.range n \ C.image (· + k), i)
      + (∑ j ∈ Finset.range n \ C, j)) * (-1 : R) ^ (k * C.card) = 1 := by
    rw [← pow_add, hm, pow_mul, neg_one_sq, one_pow]
  calc (-1 : R) ^ ((∑ i ∈ Finset.range n \ C.image (· + k), i)
        + (∑ j ∈ Finset.range n \ C, j))
      = (-1 : R) ^ ((∑ i ∈ Finset.range n \ C.image (· + k), i)
          + (∑ j ∈ Finset.range n \ C, j))
        * ((-1 : R) ^ (k * C.card) * (-1 : R) ^ (k * C.card)) := by rw [hsq, mul_one]
    _ = ((-1 : R) ^ ((∑ i ∈ Finset.range n \ C.image (· + k), i)
          + (∑ j ∈ Finset.range n \ C, j)) * (-1 : R) ^ (k * C.card))
        * (-1 : R) ^ (k * C.card) := by rw [mul_assoc]
    _ = (-1 : R) ^ (k * C.card) := by rw [hkey, one_mul]

section FixedSign

variable {ι : Type*}

/-- The coefficient of a fixed-sign expansion.  `P = ∑_{i ∈ T} ε(f i) Δ_i X^{f i}`
is `eq:app-Laplace` with `f i` the exponent `m_C`, `Δ_i` the minor `Δ_C` and `ε`
the sign, which depends only on the exponent. -/
theorem coeff_fixed_sign (T : Finset ι) (f : ι → ℕ) (Δ : ι → ℝ) (ε : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ T, Polynomial.C (ε (f i) * Δ i) * Polynomial.X ^ (f i)).coeff m
      = ε m * ∑ i ∈ {i ∈ T | f i = m}, Δ i := by
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases h : f i = m
  · subst h
    simp
  · rw [ite_eq_right (fun hc => h hc.symm), ite_eq_right h]
    ring

/-- **`eq:app-valuation-minor`, below the minimum.**  No exponent smaller than the
least one carrying a strictly positive amplitude contributes: the nonnegative
amplitudes there all vanish, so no cancellation is needed to see the coefficient
is zero. -/
theorem coeff_eq_zero_of_lt_of_fixed_sign (T : Finset ι) (f : ι → ℕ) (Δ : ι → ℝ)
    (ε : ℕ → ℝ) (hΔ : ∀ i ∈ T, 0 ≤ Δ i) (m : ℕ) (hmin : ∀ i ∈ T, 0 < Δ i → m ≤ f i)
    (j : ℕ) (hj : j < m) :
    (∑ i ∈ T, Polynomial.C (ε (f i) * Δ i) * Polynomial.X ^ (f i)).coeff j = 0 := by
  rw [coeff_fixed_sign]
  have : ∑ i ∈ {i ∈ T | f i = j}, Δ i = 0 := by
    refine Finset.sum_eq_zero (fun i hi => ?_)
    rw [Finset.mem_filter] at hi
    rcases lt_or_eq_of_le (hΔ i hi.1) with h | h
    · exact absurd (hmin i hi.1 h) (by omega)
    · exact h.symm
  rw [this, mul_zero]

/-- **`eq:app-valuation-minor`, at the minimum.**  At the least exponent carrying a
strictly positive amplitude the coefficient is nonzero: the amplitudes are
nonnegative and share one sign there, so a nonzero term cannot cancel. -/
theorem coeff_ne_zero_of_fixed_sign (T : Finset ι) (f : ι → ℕ) (Δ : ι → ℝ)
    (ε : ℕ → ℝ) (hΔ : ∀ i ∈ T, 0 ≤ Δ i) (hε : ∀ m, ε m ≠ 0) (m : ℕ)
    (hm : ∃ i ∈ T, f i = m ∧ 0 < Δ i) :
    (∑ i ∈ T, Polynomial.C (ε (f i) * Δ i) * Polynomial.X ^ (f i)).coeff m ≠ 0 := by
  rw [coeff_fixed_sign]
  obtain ⟨i₀, hi₀T, hi₀f, hi₀pos⟩ := hm
  have hpos : 0 < ∑ i ∈ {i ∈ T | f i = m}, Δ i := by
    refine Finset.sum_pos' (fun i hi => hΔ i (Finset.mem_filter.1 hi).1) ⟨i₀, ?_, hi₀pos⟩
    exact Finset.mem_filter.2 ⟨hi₀T, hi₀f⟩
  exact mul_ne_zero (hε m) (ne_of_gt hpos)

/-- **`eq:app-valuation-minor`.**  For a polynomial given by a fixed-sign expansion
the order of vanishing at the origin is the least exponent whose amplitude is
strictly positive.  The expansion `eq:app-Laplace` is the hypothesis `hP`; it is
not proved here. -/
theorem order_eq_min_of_fixed_sign (T : Finset ι) (f : ι → ℕ) (Δ : ι → ℝ) (ε : ℕ → ℝ)
    (hΔ : ∀ i ∈ T, 0 ≤ Δ i) (hε : ∀ m, ε m ≠ 0)
    (P : Polynomial ℝ)
    (hP : P = ∑ i ∈ T, Polynomial.C (ε (f i) * Δ i) * Polynomial.X ^ (f i))
    (m : ℕ) (hm : ∃ i ∈ T, f i = m ∧ 0 < Δ i)
    (hmin : ∀ i ∈ T, 0 < Δ i → m ≤ f i) :
    P.coeff m ≠ 0 ∧ ∀ j < m, P.coeff j = 0 := by
  subst hP
  exact ⟨coeff_ne_zero_of_fixed_sign T f Δ ε hΔ hε m hm,
    fun j hj => coeff_eq_zero_of_lt_of_fixed_sign T f Δ ε hΔ m hmin j hj⟩

end FixedSign

/-! ## Endpoint valuations `prop:app-endpoint-orders`

The block condition `lem:app-block-condition` rests on the skew supersymmetric
hook criterion `lem:app-skew-hook`, which is a theorem about supersymmetric skew
Schur functions rather than about the counts here; it enters as a hypothesis and
`EdreiRecon.EndpointOrder` discharges it from
`Shields.Combinatorics.Young.LGVOddTableau`.  What is proved here is everything
downstream of it: the exact minimum, the raw and delta forms of the order, and
the exclusivity of the two excess exponents. -/

/-- **`eq:app-order-raw`**: the endpoint order at `p = 0` predicted by
`lem:app-packing` on the tail `{b,…,n-1}`, for `b < k ≤ a`. -/
def rawOrder (n k a b : ℕ) : ℕ :=
  b + ∑ j ∈ Finset.Icc 1 (k - b), (n - b - j + 1) ⌈/⌉ (a - b)

/-- **`eq:delta0`**, the excess endpoint multiplicity at `p = 0`. -/
noncomputable def delta0 (n k a b : ℕ) : ℤ :=
  if b < a ∧ b < k then
    ∑ j ∈ Finset.Icc 1 (k - b), ceilDivInt ((n : ℤ) - a - j + 1) ((a : ℤ) - b)
  else 0

/-- `⌈x/r⌉ ≥ 0` exactly when `x` exceeds `-r`.  The ceilings of `eq:delta0` sit
just above that threshold, which is why the closed form counts a multiplicity
rather than merely bounding one. -/
theorem ceilDivInt_nonneg {x r : ℤ} (hr : 0 < r) (hx : -r < x) : 0 ≤ ceilDivInt x r := by
  have hrQ : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
  have hlt : (-1 : ℚ) < (x : ℚ) / (r : ℚ) := by
    rw [lt_div_iff₀ hrQ]
    have hxQ : ((-r : ℤ) : ℚ) < (x : ℚ) := by exact_mod_cast hx
    push_cast at hxQ
    linarith
  have hc : (-1 : ℤ) < ⌈(x : ℚ) / (r : ℚ)⌉ := Int.lt_ceil.2 (by push_cast; exact hlt)
  unfold ceilDivInt
  omega

/-- **`eq:delta1`**, the excess endpoint multiplicity at `p = 1`. -/
noncomputable def delta1 (n k a b : ℕ) : ℤ :=
  if a < b ∧ a < k then
    ∑ j ∈ Finset.Icc 1 (k - a), ceilDivInt ((n : ℤ) - b - j + 1) ((b : ℤ) - a)
  else 0

/-- **`eq:app-order-delta`.**  The raw form `eq:app-order-raw` and the delta form
agree: `b + ∑ ⌈(n-b-j+1)/r⌉ = k + δ₀(n,k)`.  The `Nat` ceilings on the left and
the `Int` ceilings inside `δ₀` are related by the shift `ceilDivInt_add_self`,
which is where `Int` is unavoidable — the `Nat` reading of that display is
false. -/
theorem rawOrder_eq_delta0 (n k a b : ℕ) (hba : b < a) (hbk : b < k) (hka : k ≤ a)
    (hkn : k ≤ n) :
    ((rawOrder n k a b : ℕ) : ℤ) = (k : ℤ) + delta0 n k a b := by
  have hr : 0 < a - b := by omega
  set s := k - b with hs
  set L := n - b with hL
  have hsr : s ≤ a - b := by omega
  have hsL : s ≤ L := by omega
  have hraw : ((rawOrder n k a b : ℕ) : ℤ)
      = (b : ℤ) + ∑ j ∈ Finset.Icc 1 s, ceilDivInt ((L : ℤ) - j + 1) ((a - b : ℕ) : ℤ) := by
    rw [rawOrder]
    push_cast
    congr 1
    refine Finset.sum_congr (by rw [hs]) (fun j hj => ?_)
    rw [Finset.mem_Icc] at hj
    have hjs : j ≤ s := by omega
    have hjL : j ≤ L := by omega
    have hnb : n - b - j = L - j := by omega
    rw [hnb]
    exact ceilDiv_eq_ceilDivInt (a - b) L j hr (hjs.trans hsr) hj.1 hjL
  rw [hraw, delta0, ite_eq_left ⟨hba, hbk⟩]
  have hshift : ∀ j ∈ Finset.Icc 1 s,
      ceilDivInt ((L : ℤ) - j + 1) ((a - b : ℕ) : ℤ)
        = 1 + ceilDivInt ((n : ℤ) - a - j + 1) ((a : ℤ) - b) := by
    intro j hj
    have hcast : ((a - b : ℕ) : ℤ) = (a : ℤ) - b := by omega
    have hne : ((a : ℤ) - b) ≠ 0 := by omega
    have harg : (L : ℤ) - j + 1 = ((n : ℤ) - a - j + 1) + ((a : ℤ) - b) := by
      have : (L : ℤ) = (n : ℤ) - b := by rw [hL]; omega
      rw [this]; ring
    rw [hcast, harg, ceilDivInt_add_self _ _ hne]
  rw [Finset.sum_congr rfl hshift, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc]
  have hcard : s + 1 - 1 = s := by omega
  rw [hcard, nsmul_eq_mul, mul_one]
  have : (k : ℤ) = (b : ℤ) + (s : ℤ) := by rw [hs]; omega
  rw [this]
  ring

/-- **`prop:app-endpoint-orders`, part 2, `eq:app-order-raw`**, given the block
condition.  The minimum of `|I_C|` over the sets satisfying
`eq:app-block-condition` is `eq:app-order-raw`: the initial `b` sites are forced,
and `lem:app-packing` prices the tail exactly.  `lem:app-block-condition` — hence
the skew-hook criterion `lem:app-skew-hook`, which needs supersymmetric Schur
functions — is the hypothesis `hblock`, taken as given. -/
theorem endpoint_order_of_block_condition (n k a b : ℕ) (hba : b < a) (hbk : b < k)
    (hka : k ≤ a) (hkn : k ≤ n)
    (Adm : Finset ℕ → Prop)
    (hblock : ∀ I : Finset ℕ, Adm I ↔ (I ⊆ Finset.range n ∧ (∀ j, j < k → j ∈ I) ∧
      ∀ t, b ≤ t → t + (a - b) ≤ n →
        (k - b) ≤ (I ∩ Finset.Ico t (t + (a - b))).card)) :
    IsLeast {c : ℕ | ∃ I : Finset ℕ, Adm I ∧ I.card = c} (rawOrder n k a b) := by
  have hr : 0 < a - b := by omega
  set r := a - b with hrdef
  set s := k - b with hs
  set L := n - b with hL
  have hsr : s ≤ r := by omega
  have hsL : s ≤ L := by omega
  -- The tail coordinate: `x ↦ x - b` carries `{b,…,n-1}` onto `{0,…,L-1}`.
  have key : ∀ I : Finset ℕ, Adm I →
      rawOrder n k a b ≤ I.card := by
    intro I hI
    rw [hblock] at hI
    obtain ⟨hIrange, hIinit, hIwin⟩ := hI
    -- split off the forced prefix `{0,…,b-1}`
    set E := (I.filter (fun x => b ≤ x)).image (fun x => x - b) with hEdef
    have hEsub : E ⊆ Finset.range L := by
      intro x hx
      rw [hEdef, Finset.mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [Finset.mem_filter] at hy
      have := Finset.mem_range.1 (hIrange hy.1)
      exact Finset.mem_range.2 (by omega)
    have hEinit : ∀ j, j < s → j ∈ E := by
      intro j hj
      rw [hEdef, Finset.mem_image]
      exact ⟨j + b, Finset.mem_filter.2 ⟨hIinit (j + b) (by omega), by omega⟩, by omega⟩
    have hEwin : ∀ t, t + r ≤ L → s ≤ (E ∩ Finset.Ico t (t + r)).card := by
      intro t ht
      have hshift : I ∩ Finset.Ico (t + b) (t + b + r)
          ⊆ (E ∩ Finset.Ico t (t + r)).image (fun x => x + b) := by
        intro y hy
        rw [Finset.mem_inter, Finset.mem_Ico] at hy
        rw [Finset.mem_image]
        refine ⟨y - b, ?_, by omega⟩
        refine Finset.mem_inter.2 ⟨?_, Finset.mem_Ico.2 ⟨by omega, by omega⟩⟩
        rw [hEdef, Finset.mem_image]
        exact ⟨y, Finset.mem_filter.2 ⟨hy.1, by omega⟩, rfl⟩
      have h1 := hIwin (t + b) (by omega) (by omega)
      have h2 : (I ∩ Finset.Ico (t + b) (t + b + r)).card
          ≤ (E ∩ Finset.Ico t (t + r)).card := by
        calc (I ∩ Finset.Ico (t + b) (t + b + r)).card
            ≤ ((E ∩ Finset.Ico t (t + r)).image (fun x => x + b)).card :=
              Finset.card_le_card hshift
          _ ≤ (E ∩ Finset.Ico t (t + r)).card := Finset.card_image_le
      omega
    have hEbound : ∑ j ∈ Finset.Icc 1 s, (L - j + 1) ⌈/⌉ r ≤ E.card :=
      packing_bound r s L hr hsr hsL E hEsub hEinit hEwin
    -- `|I| ≥ b + |E|`, the prefix being disjoint from the shifted tail
    have hprefix : Finset.range b ∪ (E.image (fun x => x + b)) ⊆ I := by
      intro x hx
      rw [Finset.mem_union] at hx
      rcases hx with h | h
      · rw [Finset.mem_range] at h
        exact hIinit x (by omega)
      · rw [Finset.mem_image] at h
        obtain ⟨y, hy, rfl⟩ := h
        rw [hEdef, Finset.mem_image] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        rw [Finset.mem_filter] at hz
        have : z - b + b = z := by omega
        rw [this]
        exact hz.1
    have hdisj : Disjoint (Finset.range b) (E.image (fun x => x + b)) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      rw [Finset.mem_range] at hx
      rw [Finset.mem_image] at hx'
      obtain ⟨y, _, rfl⟩ := hx'
      omega
    have hcardE : E.card = (E.image (fun x => x + b)).card :=
      (Finset.card_image_of_injective _ (add_left_injective b)).symm
    have : b + E.card ≤ I.card := by
      calc b + E.card = (Finset.range b).card + (E.image (fun x => x + b)).card := by
            rw [Finset.card_range, hcardE]
        _ = (Finset.range b ∪ (E.image (fun x => x + b))).card :=
            (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ I.card := Finset.card_le_card hprefix
    rw [rawOrder]
    have hsum : ∑ j ∈ Finset.Icc 1 (k - b), (n - b - j + 1) ⌈/⌉ (a - b)
        = ∑ j ∈ Finset.Icc 1 s, (L - j + 1) ⌈/⌉ r := by
      rw [hs, hL, hrdef]
    omega
  -- the periodic minimizer realizes the bound
  refine ⟨⟨Finset.range b ∪ (periodicSet r s L).image (fun x => x + b), ?_, ?_⟩, ?_⟩
  · rw [hblock]
    obtain ⟨hp1, hp2, hp3, hp4⟩ := packing_bound_attained r s L hr hsr hsL
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_union] at hx
      rcases hx with h | h
      · exact Finset.mem_range.2 (by rw [Finset.mem_range] at h; omega)
      · rw [Finset.mem_image] at h
        obtain ⟨y, hy, rfl⟩ := h
        rw [mem_periodicSet] at hy
        exact Finset.mem_range.2 (by omega)
    · intro j hj
      rw [Finset.mem_union]
      by_cases hjb : j < b
      · exact Or.inl (Finset.mem_range.2 hjb)
      · refine Or.inr (Finset.mem_image.2 ⟨j - b, hp2 (j - b) (by omega), by omega⟩)
    · intro t htb ht
      have h3 := hp3 (t - b) (by omega)
      have hsub : (periodicSet r s L ∩ Finset.Ico (t - b) (t - b + r)).image (fun x => x + b)
          ⊆ (Finset.range b ∪ (periodicSet r s L).image (fun x => x + b))
              ∩ Finset.Ico t (t + r) := by
        intro y hy
        rw [Finset.mem_image] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        rw [Finset.mem_inter, Finset.mem_Ico] at hz
        refine Finset.mem_inter.2 ⟨Finset.mem_union.2 (Or.inr (Finset.mem_image.2
          ⟨z, hz.1, rfl⟩)), Finset.mem_Ico.2 ⟨by omega, by omega⟩⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (add_left_injective b)] at this
      omega
  · obtain ⟨hp1, hp2, hp3, hp4⟩ := packing_bound_attained r s L hr hsr hsL
    have hdisj : Disjoint (Finset.range b) ((periodicSet r s L).image (fun x => x + b)) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      rw [Finset.mem_range] at hx
      rw [Finset.mem_image] at hx'
      obtain ⟨y, _, rfl⟩ := hx'
      omega
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_range,
      Finset.card_image_of_injective _ (add_left_injective b), hp4, rawOrder, hs, hL, hrdef]
  · rintro c ⟨I, hI, rfl⟩
    exact key I hI

/-- **`cor:app-pure-polynomial`**: at `b = 0` the raw order is `∑_{j=1}^{k} ⌈(n-j+1)/a⌉`. -/
theorem rawOrder_zero_b (n k a : ℕ) :
    rawOrder n k a 0 = ∑ j ∈ Finset.Icc 1 k, (n - j + 1) ⌈/⌉ a := by
  rw [rawOrder]
  simp

/-- **`cor:app-pure-polynomial` at `k = 1`**: `ord B_n = ⌈n/a⌉`. -/
theorem rawOrder_zero_b_one (n a : ℕ) (hn : 1 ≤ n) :
    rawOrder n 1 a 0 = n ⌈/⌉ a := by
  rw [rawOrder_zero_b]
  rw [show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton]
  congr 1
  omega

/-- **`prop:app-order-one`, last sentence.**  `δ₀` and `δ₁` are never both
nonzero: the first requires `a > b`, the second `b > a`.  Unconditional. -/
theorem delta0_delta1_exclusive (n k a b : ℕ) :
    delta0 n k a b = 0 ∨ delta1 n k a b = 0 := by
  rw [delta0, delta1]
  by_cases h : b < a
  · right
    rw [ite_eq_right (by omega : ¬(a < b ∧ a < k))]
  · left
    rw [ite_eq_right (by omega : ¬(b < a ∧ b < k))]

/-- The `a = b` case of `eq:delta0`/`eq:delta1`: both excess exponents vanish
identically, which is what makes the increment always one on a balanced
stratum. -/
theorem delta_eq_zero_of_eq (n k a : ℕ) : delta0 n k a a = 0 ∧ delta1 n k a a = 0 := by
  constructor
  · rw [delta0, ite_eq_right (by omega : ¬(a < a ∧ a < k))]
  · rw [delta1, ite_eq_right (by omega : ¬(a < a ∧ a < k))]

/-- **`eq:app-order-small-k`**: for `k ≤ b` there is no excess, so the order is
`k`.  Immediate from `eq:delta0`, whose guard `b < k` fails. -/
theorem delta0_eq_zero_of_le (n k a b : ℕ) (hkb : k ≤ b) : delta0 n k a b = 0 := by
  rw [delta0, ite_eq_right (by omega : ¬(b < a ∧ b < k))]


/-- **`eq:delta0` is nonnegative on its own range.**  Each ceiling of `eq:delta0`
has argument `n-a-j+1 > -(a-b)` once `k ≤ n`: the worst index `j = k-b` would
need `n ≤ k-1`.  So the closed form is a count, and `Int.toNat` loses nothing. -/
theorem delta0_nonneg (n k a b : ℕ) (hkn : k ≤ n) : 0 ≤ delta0 n k a b := by
  rw [delta0]
  split
  · rename_i h
    obtain ⟨hba, hbk⟩ := h
    refine Finset.sum_nonneg fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    refine ceilDivInt_nonneg (by omega) ?_
    have hjk : (j : ℤ) ≤ (k : ℤ) - b := by
      have : j ≤ k - b := hj.2
      omega
    have hkZ : (k : ℤ) ≤ (n : ℤ) := by exact_mod_cast hkn
    omega
  · exact le_rfl

/-- The transposed reading of `delta0_nonneg`. -/
theorem delta1_nonneg (n k a b : ℕ) (hkn : k ≤ n) : 0 ≤ delta1 n k a b := by
  have h := delta0_nonneg n k b a hkn
  rwa [delta0] at h

end EdreiRecon.Packing
