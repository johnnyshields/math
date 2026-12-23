/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.RealAxis

/-!
# One critical point in each gap

Formalizes `../shields-2026-exterior-sinc-hierarchies.tex`, §4 «Critical geometry and modulus
ranks» (`sec:geometry`): the counting assertions of `lem:critical-rigidity` — for each `j` there
is exactly one critical point `τ_j ∈ (x_j, x_{j+1})`, and none below `x_1`.

The paper's engine is the logarithmic derivative on the real axis,

    L(t) = f'(t)/f(t) = -γ - ∑_ν (x_ν - t)⁻¹,

which decreases strictly from `+∞` to `-∞` across a gap.  Two departures from that proof, both
of which shorten it:

* **Strict decrease needs no differentiation.**  The paper reads it off `L' = -∑(x_ν - t)⁻² < 0`.
  But every *term* `t ↦ (x_ν - t)⁻¹` is already strictly increasing across a gap — the gap avoids
  every `x_ν`, so `x_ν - t` keeps its sign there and `u ↦ u⁻¹` is antitone on each side of `0`.
  `tsum_lt_tsum` then gives strict monotonicity of the sum directly, and the termwise
  differentiation of an infinite series never has to be justified.
* **Existence is Rolle, not the endpoint limits.**  The paper gets a zero of `L` from
  `L → ±∞` at the ends of the gap, which needs the tail of the sum controlled uniformly near a
  pole.  Since `x_j` and `x_{j+1}` are consecutive *zeros of `f`* and `f` is real and
  differentiable on `ℝ` (`RealAxis`), Rolle's theorem supplies a critical point outright, and
  strict monotonicity of `L` makes it unique.

## Main results

* `logDerivReal` — the real `L`, and `ofReal_logDerivReal` identifying it with `logDeriv f`.
* `logDerivReal_lt_of_mem_gap` — `L` is strictly antitone across a gap.
* `exists_unique_critical_gap` — **`lem:critical-rigidity`**: exactly one critical point in
  each `(x_j, x_{j+1})`.
* `deriv_ne_zero_of_lt_head` — **`lem:critical-rigidity`**: no critical point below `x_1`.

Sorry-free.
-/

open Complex Filter Metric Set Topology

namespace ExtSinc

variable {γ : ℝ} {x : ℕ → ℝ}

/-! ### The real logarithmic derivative -/

/-- Paper §4, proof of `lem:critical-rigidity` — `L(t) = -γ - ∑_ν (x_ν - t)⁻¹`. -/
noncomputable def logDerivReal (γ : ℝ) (x : ℕ → ℝ) (t : ℝ) : ℝ := -γ - ∑' n, (x n - t)⁻¹

/-- The terms are summable on the real axis. -/
theorem summable_inv_sub_real (h : IsLPData γ x) (t : ℝ) : Summable fun n => (x n - t)⁻¹ := by
  rw [← Complex.summable_ofReal]
  refine (Shields.summable_inv_sub h.ne_zero h.summable_inv_norm (t : ℂ)).congr fun n => ?_
  rw [Complex.ofReal_inv, Complex.ofReal_sub]

/-- `L` is the logarithmic derivative of the symbol. -/
theorem ofReal_logDerivReal (h : IsLPData γ x) {t : ℝ} (ht : ∀ n, x n ≠ t) :
    ((logDerivReal γ x t : ℝ) : ℂ) = logDeriv (lpSymbol γ x) (t : ℂ) := by
  have hz : ∀ n, ((x n : ℂ)) ≠ (t : ℂ) := fun n hn => ht n (by exact_mod_cast hn)
  rw [logDeriv_lpSymbol h hz, logDerivReal, Complex.ofReal_sub, Complex.ofReal_neg,
    Complex.ofReal_tsum]
  congr 1
  exact tsum_congr fun n => by rw [Complex.ofReal_inv, Complex.ofReal_sub]

/-! ### Strict monotonicity across a gap

Every term is strictly increasing there, so the sum is, so `L` is strictly decreasing.  The
sign of `x_ν - t` is constant across the gap, which is the only thing the termwise comparison
needs. -/

/-- The product `(x_ν - t)(x_ν - t')` is positive across a gap: the gap avoids every `x_ν`, so
`x_ν - ·` keeps its sign there.  The two cases are `x_ν` below the gap and `x_ν` above it. -/
theorem prod_sub_pos_of_mem_gap (h : IsLPOrdered γ x) {j : ℕ} {t t' : ℝ}
    (ht : t ∈ Ioo (x j) (x (j + 1))) (ht' : t' ∈ Ioo (x j) (x (j + 1))) (n : ℕ) :
    0 < (x n - t) * (x n - t') := by
  rcases Nat.lt_or_ge j n with hgt | hle
  · -- `x_ν` sits above the gap: both factors positive
    have hx : x (j + 1) ≤ x n := h.mono.monotone hgt
    have h1 : 0 < x n - t := by linarith [ht.2, hx]
    have h2 : 0 < x n - t' := by linarith [ht'.2, hx]
    positivity
  · -- `x_ν` sits below the gap: both factors negative
    have hx : x n ≤ x j := h.mono.monotone hle
    have h1 : x n - t < 0 := by linarith [ht.1, hx]
    have h2 : x n - t' < 0 := by linarith [ht'.1, hx]
    exact mul_pos_of_neg_of_neg h1 h2

/-- The term `t ↦ (x_ν - t)⁻¹` increases strictly across a gap. -/
theorem inv_sub_lt_of_mem_gap (h : IsLPOrdered γ x) {j : ℕ} {t t' : ℝ}
    (ht : t ∈ Ioo (x j) (x (j + 1))) (ht' : t' ∈ Ioo (x j) (x (j + 1))) (hlt : t < t') (n : ℕ) :
    (x n - t)⁻¹ < (x n - t')⁻¹ := by
  have hnt : x n - t ≠ 0 := sub_ne_zero.mpr (h.not_mem_of_mem_gap ht n)
  have hnt' : x n - t' ≠ 0 := sub_ne_zero.mpr (h.not_mem_of_mem_gap ht' n)
  have hprodpos : 0 < (x n - t) * (x n - t') := prod_sub_pos_of_mem_gap h ht ht' n
  have hdiff : (x n - t')⁻¹ - (x n - t)⁻¹ = (t' - t) / ((x n - t) * (x n - t')) := by
    field_simp
    ring
  have hpos : 0 < (x n - t')⁻¹ - (x n - t)⁻¹ := by
    rw [hdiff]
    exact div_pos (by linarith) hprodpos
  linarith

/-- **Paper §4 `lem:critical-rigidity`.**  `L` is strictly antitone across a gap. -/
theorem logDerivReal_lt_of_mem_gap (h : IsLPOrdered γ x) {j : ℕ} {t t' : ℝ}
    (ht : t ∈ Ioo (x j) (x (j + 1))) (ht' : t' ∈ Ioo (x j) (x (j + 1))) (hlt : t < t') :
    logDerivReal γ x t' < logDerivReal γ x t := by
  have hsum : ∑' n, (x n - t)⁻¹ < ∑' n, (x n - t')⁻¹ :=
    Summable.tsum_lt_tsum (i := 0) (fun n => (inv_sub_lt_of_mem_gap h ht ht' hlt n).le)
      (inv_sub_lt_of_mem_gap h ht ht' hlt 0)
      (summable_inv_sub_real h.toIsLPData t) (summable_inv_sub_real h.toIsLPData t')
  rw [logDerivReal, logDerivReal]
  linarith

/-! ### The bridge from `L` to the derivative

At a point off the zero set, `f'(t) = L(t) f(t)`, so a zero of `f'` there is a zero of `L` and
conversely. -/

/-- `f'(t) = L(t) f(t)` on the real axis, off the zero set. -/
theorem deriv_lpReal_eq (h : IsLPData γ x) {t : ℝ} (ht : ∀ n, x n ≠ t) :
    deriv (lpReal γ x) t = logDerivReal γ x t * lpReal γ x t := by
  have hne : lpSymbol γ x (t : ℂ) ≠ 0 := by
    rw [← ofReal_lpReal h t]
    exact_mod_cast lpReal_ne_zero h ht
  have hc : deriv (lpSymbol γ x) (t : ℂ)
      = ((logDerivReal γ x t * lpReal γ x t : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ofReal_logDerivReal h ht, ofReal_lpReal h t, logDeriv_apply,
      div_mul_cancel₀ _ hne]
  rw [(hasDerivAt_lpReal h t).deriv, hc, Complex.ofReal_re]

/-- A critical point off the zero set is exactly a zero of `L`. -/
theorem deriv_eq_zero_iff (h : IsLPData γ x) {t : ℝ} (ht : ∀ n, x n ≠ t) :
    deriv (lpReal γ x) t = 0 ↔ logDerivReal γ x t = 0 := by
  rw [deriv_lpReal_eq h ht, mul_eq_zero]
  constructor
  · rintro (h0 | h0)
    · exact h0
    · exact absurd h0 (lpReal_ne_zero h ht)
  · exact fun h0 => Or.inl h0

/-! ### Existence and uniqueness -/

/-- **Paper §4 `lem:critical-rigidity`.**  Each gap `(x_j, x_{j+1})` carries **exactly one**
critical point.

Existence is Rolle's theorem between the consecutive zeros `x_j`, `x_{j+1}` of the real
restriction; uniqueness is strict antitonicity of `L` across the gap. -/
theorem exists_unique_critical_gap (h : IsLPOrdered γ x) (j : ℕ) :
    ∃! τ, τ ∈ Ioo (x j) (x (j + 1)) ∧ deriv (lpReal γ x) τ = 0 := by
  have hab : x j < x (j + 1) := h.mono (Nat.lt_succ_self j)
  have hzj : lpReal γ x (x j) = 0 := (lpReal_eq_zero_iff h.toIsLPData (x j)).mpr ⟨j, rfl⟩
  have hzj1 : lpReal γ x (x (j + 1)) = 0 :=
    (lpReal_eq_zero_iff h.toIsLPData (x (j + 1))).mpr ⟨j + 1, rfl⟩
  obtain ⟨τ, hτmem, hτ⟩ := exists_deriv_eq_zero (f := lpReal γ x) hab
    (continuous_lpReal h.toIsLPData).continuousOn (by rw [hzj, hzj1])
  refine ⟨τ, ⟨hτmem, hτ⟩, ?_⟩
  rintro σ ⟨hσmem, hσ⟩
  by_contra hne
  have hLτ : logDerivReal γ x τ = 0 :=
    (deriv_eq_zero_iff h.toIsLPData (h.not_mem_of_mem_gap hτmem)).mp hτ
  have hLσ : logDerivReal γ x σ = 0 :=
    (deriv_eq_zero_iff h.toIsLPData (h.not_mem_of_mem_gap hσmem)).mp hσ
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd (logDerivReal_lt_of_mem_gap h hσmem hτmem hlt)
      (by rw [hLτ, hLσ]; exact lt_irrefl 0)
  · exact absurd (logDerivReal_lt_of_mem_gap h hτmem hσmem hgt)
      (by rw [hLτ, hLσ]; exact lt_irrefl 0)

/-- **Paper §4 `lem:critical-rigidity`.**  There is no critical point below the first zero: on
`(-∞, x_1)` every term of `∑ (x_ν - t)⁻¹` is positive, so `L(t) = -γ - ∑ < 0`, using `γ ≥ 0`. -/
theorem deriv_ne_zero_of_lt_head (h : IsLPOrdered γ x) {t : ℝ} (ht : t < x 0) :
    deriv (lpReal γ x) t ≠ 0 := by
  have hpos : ∀ n, 0 < (x n - t)⁻¹ := fun n => by
    have : x 0 ≤ x n := h.mono.monotone (Nat.zero_le n)
    exact inv_pos.mpr (by linarith)
  have hne : ∀ n, x n ≠ t := fun n hn => by
    have : x 0 ≤ x n := h.mono.monotone (Nat.zero_le n)
    rw [hn] at this
    exact absurd ht (not_lt.mpr this)
  have hsumpos : 0 < ∑' n, (x n - t)⁻¹ :=
    lt_of_lt_of_le (hpos 0) ((summable_inv_sub_real h.toIsLPData t).le_tsum 0
      fun j _ => (hpos j).le)
  have hL : logDerivReal γ x t < 0 := by
    rw [logDerivReal]
    have := h.gamma_nonneg
    linarith
  rw [ne_eq, deriv_eq_zero_iff h.toIsLPData hne]
  exact hL.ne

/-! ### Non-vacuity

The gap statement is inhabited at the symbol `x_ν = 2^ν`, whose gaps `(2^j, 2^{j+1})` are
genuine intervals. -/

theorem exists_critical_gap_two_pow (j : ℕ) :
    ∃! τ, τ ∈ Ioo ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)) ∧
      deriv (lpReal 0 (fun n => (2 : ℝ) ^ n)) τ = 0 :=
  exists_unique_critical_gap (isLPOrdered_two_pow le_rfl) j

/-! ### Axiom footprint -/

/-- info: 'ExtSinc.logDerivReal_lt_of_mem_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms logDerivReal_lt_of_mem_gap

/-- info: 'ExtSinc.deriv_lpReal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms deriv_lpReal_eq

/-- info: 'ExtSinc.exists_unique_critical_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_unique_critical_gap

/-- info: 'ExtSinc.deriv_ne_zero_of_lt_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms deriv_ne_zero_of_lt_head

/-- info: 'ExtSinc.exists_critical_gap_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_critical_gap_two_pow

end ExtSinc
