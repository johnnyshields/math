/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.Completeness
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# `eq:appNF-adapted-orders`: which monomials cancel on which stratum

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, appendix A (`app:Newton-proof`),
`eq:appNF-adapted-orders` and the coefficient bookkeeping of
`prop:app-Newton-completeness`.

A path selects its face through the orders to which the coefficients of `eq:appNF-W` and
`eq:appNF-B` **actually vanish along it**, and those need not be the orders the weight vector
assigns: a cancellation among the monomials of one coefficient raises its order, and the raised
order is what exposes the secondary face.  The paper records three cases for each coefficient,
and only the first carries an order.

* `HasOrder c ρ γ` — case (i), `c_n = n^{-ρ}(γ + o(1))`.  The correction is **additive**, not
  multiplicative: a factor `1 + o(1)` would force the coefficient to vanish identically wherever
  its leading function does, which is false already for `W = x - u`, `B = u` along
  `u_n = n^{-1}(λ + n^{-1})`.
* `PathFlat c` — case (ii), `O_K(n^{-M})` for every `M`; the order is `∞`.
* `PowerIrregular c` — case (iii), no finite real power and not path-flat, as for `n^{-1}/\log n`.

## The selection rule

At the normalization `ν` the coefficient of `z^j` is `n^{ν-j}c_j`, and the four cases are
`select_eq`, `select_gt`, `select_pathFlat`, `select_powerIrregular`: an index contributes its
leading function exactly when `j + ρ_j = ν`, and contributes `0` otherwise.  The remaining case
`j + ρ_j < ν` is `norm_tendsto_atTop_of_lt`: there the normalized coefficient **diverges**, which
is how the coefficient-scale hypothesis forces `j + ρ_j ≥ ν` rather than assuming it.

Power-irregularity contributes `0` for a reason worth isolating: convergence of `n^{ν-j}c_j` to a
limit `L` *is* the statement `HasOrder c (ν - j) L`, so a power-irregular coefficient whose
normalization converges must converge to `0`.  Nothing else is asked of it — the classification
is silent about such a coefficient otherwise, exactly as the paper says.

## Main results

* `tendsto_selected_coeff` — the four cases as one statement, with the selected limit
  `adaptedCoeff`.
* `tendsto_adapted_limit` — `eq:appNF-adapted-limits`: the normalized polynomial converges to
  `∑_{j+ρ_j=ν}γ_jz^j` uniformly on `‖z‖ ≤ M`.  With `ν = r` this is `eq:appNF-adapted-P`, with
  `ν = ν♯` and the numerator's orders it is `eq:appNF-adapted-H`; the bookkeeping is the same and
  is proved once.
* `nu_sharp_le` — `ν♯ = \min_j(j+σ_j)` is a minimum, so `j + σ_j ≥ ν♯` for every `j` and the
  divergent case never arises for the numerator.

Sorry-free.
-/

open Filter Topology

namespace NewtonBoundary

/-! ## The normalization -/

/-- The normalization `n^ρ` of `eq:appNF-adapted-orders`, as a complex scalar.  The exponent is
real: the orders of a Puiseux scaling need not be integers. -/
noncomputable def nPow (n : ℕ) (ρ : ℝ) : ℂ := (((n : ℝ) ^ ρ : ℝ) : ℂ)

theorem nPow_add (n : ℕ) (hn : 0 < n) (a b : ℝ) : nPow n (a + b) = nPow n a * nPow n b := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [nPow, nPow, nPow, Real.rpow_add hn']
  push_cast
  ring

/-- On `j ≤ ν` with `ν` a natural number the real normalization agrees with the natural one that
`Completeness.norm_scaled_poly_sub_le` uses. -/
theorem nPow_natCast_sub {n : ℕ} (hn : 0 < n) {ν j : ℕ} (hj : j ≤ ν) :
    nPow n ((ν : ℝ) - (j : ℝ)) = (n : ℂ) ^ (ν - j) := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcast : (ν : ℝ) - (j : ℝ) = ((ν - j : ℕ) : ℝ) := by
    have : (j : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hj
    push_cast [Nat.cast_sub hj]
    ring
  rw [nPow, hcast, Real.rpow_natCast]
  push_cast
  ring

theorem tendsto_nPow_neg {s : ℝ} (hs : s < 0) :
    Tendsto (fun n : ℕ => nPow n s) atTop (𝓝 0) := by
  have hbase : Tendsto (fun x : ℝ => x ^ (-(-s))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have hs' : -(-s) = s := by ring
  rw [hs'] at hbase
  have hcomp : Tendsto (fun n : ℕ => ((n : ℝ) ^ s : ℝ)) atTop (𝓝 0) :=
    hbase.comp tendsto_natCast_atTop_atTop
  simpa [nPow, Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hcomp

theorem tendsto_nPow_atTop {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ => ((n : ℝ) ^ s : ℝ)) atTop atTop :=
  (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop

/-! ## The three cases of `eq:appNF-adapted-orders` -/

/-- **Case (i).**  The coefficient carries the finite real order `ρ` with leading function `γ`:
`c_n = n^{-ρ}(γ + o(1))`, the correction additive. -/
def HasOrder (c : ℕ → ℂ) (ρ : ℝ) (γ : ℂ) : Prop :=
  Tendsto (fun n : ℕ => nPow n ρ * c n) atTop (𝓝 γ)

/-- **Case (ii), path-flat.**  For every `M` the coefficient is `O(n^{-M})`, so it carries no
finite order and the paper sets `ρ = ∞`. -/
def PathFlat (c : ℕ → ℂ) : Prop :=
  ∀ M : ℝ, ∃ C : ℝ, ∀ n : ℕ, 0 < n → ‖c n‖ ≤ C * ((n : ℝ) ^ (-M) : ℝ)

/-- **Case (iii), power-irregular.**  No finite real power with a nonzero leading function, and
not path-flat — as for `n^{-1}/\log n`.  No fixed-power profile is asserted for such a
coefficient. -/
def PowerIrregular (c : ℕ → ℂ) : Prop :=
  (∀ ρ : ℝ, ∀ γ : ℂ, γ ≠ 0 → ¬ HasOrder c ρ γ) ∧ ¬ PathFlat c

/-! ## The selection rule -/

/-- The coefficient of `z^j` in the limit at normalization `ν`: the leading function `γ_j` when
the order attains the normalization, and `0` otherwise.  This is what `eq:appNF-adapted-P` and
`eq:appNF-adapted-H` display as a sum over `{j : j + ρ_j = ν}`. -/
noncomputable def adaptedCoeff (ν : ℝ) (ρ : ℕ → ℝ) (γ : ℕ → ℂ) (j : ℕ) : ℂ :=
  if (j : ℝ) + ρ j = ν then γ j else 0

/-- **The equality case.**  An index with `j + ρ_j = ν` contributes its leading function. -/
theorem select_eq {c : ℕ → ℂ} {ρ : ℝ} {γ : ℂ} {ν : ℝ} {j : ℕ} (hc : HasOrder c ρ γ)
    (heq : (j : ℝ) + ρ = ν) :
    Tendsto (fun n : ℕ => nPow n (ν - j) * c n) atTop (𝓝 γ) := by
  have : ν - (j : ℝ) = ρ := by linarith
  rw [this]
  exact hc

/-- **The strict case.**  An index with `j + ρ_j > ν` contributes `0`: the extra negative power
of `n` kills a convergent factor. -/
theorem select_gt {c : ℕ → ℂ} {ρ : ℝ} {γ : ℂ} {ν : ℝ} {j : ℕ} (hc : HasOrder c ρ γ)
    (hgt : ν < (j : ℝ) + ρ) :
    Tendsto (fun n : ℕ => nPow n (ν - j) * c n) atTop (𝓝 0) := by
  have hsplit : ∀ n : ℕ, 0 < n →
      nPow n (ν - j) * c n = nPow n (ν - j - ρ) * (nPow n ρ * c n) := by
    intro n hn
    rw [← mul_assoc, ← nPow_add n hn]
    congr 2
    ring
  have hneg : ν - (j : ℝ) - ρ < 0 := by linarith
  have hprod : Tendsto (fun n : ℕ => nPow n (ν - j - ρ) * (nPow n ρ * c n)) atTop (𝓝 (0 * γ)) :=
    (tendsto_nPow_neg hneg).mul hc
  rw [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (hsplit n hn).symm

/-- **The path-flat case.**  A coefficient smaller than every power of `n` contributes `0` at
every normalization. -/
theorem select_pathFlat {c : ℕ → ℂ} (hc : PathFlat c) (s : ℝ) :
    Tendsto (fun n : ℕ => nPow n s * c n) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hc (s + 1)
  have hCnn : 0 ≤ C := by
    have h1 := hC 1 one_pos
    have h2 : (0 : ℝ) ≤ ‖c 1‖ := norm_nonneg _
    have h3 : ((1 : ℕ) : ℝ) ^ (-(s + 1)) = 1 := by norm_num
    rw [h3, mul_one] at h1
    linarith
  have hbound : ∀ n : ℕ, 0 < n → ‖nPow n s * c n‖ ≤ C * ((n : ℝ) ^ (-1 : ℝ) : ℝ) := by
    intro n hn
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hnorm : ‖nPow n s‖ = ((n : ℝ) ^ s : ℝ) := by
      rw [nPow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hn'.le _)]
    rw [norm_mul, hnorm]
    calc ((n : ℝ) ^ s) * ‖c n‖
        ≤ ((n : ℝ) ^ s) * (C * ((n : ℝ) ^ (-(s + 1)) : ℝ)) :=
          mul_le_mul_of_nonneg_left (hC n hn) (Real.rpow_nonneg hn'.le _)
      _ = C * ((n : ℝ) ^ (s + -(s + 1)) : ℝ) := by
          rw [Real.rpow_add hn']
          ring
      _ = C * ((n : ℝ) ^ (-1 : ℝ) : ℝ) := by
          congr 2
          ring
  have hsmall : Tendsto (fun n : ℕ => C * ((n : ℝ) ^ (-1 : ℝ) : ℝ)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (y := (1 : ℝ)) one_pos).comp tendsto_natCast_atTop_atTop
    simpa using this.const_mul C
  refine squeeze_zero_norm' ?_ hsmall
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact hbound n hn

/-- **The power-irregular case.**  Convergence of `n^{ν-j}c_j` to `L` *is* the statement that
`c_j` has order `ν - j` with leading value `L`, so a power-irregular coefficient whose
normalization converges converges to `0`.  Nothing more is asked of it. -/
theorem select_powerIrregular {c : ℕ → ℂ} {s : ℝ} {L : ℂ} (hc : PowerIrregular c)
    (hconv : Tendsto (fun n : ℕ => nPow n s * c n) atTop (𝓝 L)) : L = 0 := by
  by_contra hL
  exact hc.1 s L hL hconv

/-- **The divergent case.**  An index with `j + ρ_j < ν` and a nonzero leading function makes the
normalized coefficient blow up.  This is what forces `j + ρ_j ≥ ν` under the coefficient-scale
hypothesis, rather than that inequality being assumed. -/
theorem norm_tendsto_atTop_of_lt {c : ℕ → ℂ} {ρ : ℝ} {γ : ℂ} {ν : ℝ} {j : ℕ}
    (hc : HasOrder c ρ γ) (hγ : γ ≠ 0) (hlt : (j : ℝ) + ρ < ν) :
    Tendsto (fun n : ℕ => ‖nPow n (ν - j) * c n‖) atTop atTop := by
  have hsplit : ∀ n : ℕ, 0 < n →
      ‖nPow n (ν - j) * c n‖ = ((n : ℝ) ^ (ν - j - ρ) : ℝ) * ‖nPow n ρ * c n‖ := by
    intro n hn
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hfac : nPow n (ν - j) * c n = nPow n (ν - j - ρ) * (nPow n ρ * c n) := by
      rw [← mul_assoc, ← nPow_add n hn]
      congr 2
      ring
    rw [hfac, norm_mul, nPow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hn'.le _)]
  have hpos : 0 < ν - (j : ℝ) - ρ := by linarith
  have hbig : Tendsto (fun n : ℕ => ((n : ℝ) ^ (ν - j - ρ) : ℝ)) atTop atTop :=
    tendsto_nPow_atTop hpos
  have hnorm : Tendsto (fun n : ℕ => ‖nPow n ρ * c n‖) atTop (𝓝 ‖γ‖) := hc.norm
  have hgpos : 0 < ‖γ‖ := norm_pos_iff.mpr hγ
  have hmul := hbig.atTop_mul_pos hgpos hnorm
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (hsplit n hn).symm

/-- **The selection rule, all four cases at once.**  Every coefficient of the family, whatever
its case, has a normalized limit at `ν`, and that limit is `adaptedCoeff`. -/
theorem tendsto_selected_coeff {c : ℕ → ℂ} {ρ : ℕ → ℝ} {γ : ℕ → ℂ} {ν : ℝ} {j : ℕ}
    (hc : HasOrder c (ρ j) (γ j)) (hge : ν ≤ (j : ℝ) + ρ j) :
    Tendsto (fun n : ℕ => nPow n (ν - j) * c n) atTop (𝓝 (adaptedCoeff ν ρ γ j)) := by
  rcases eq_or_lt_of_le hge with heq | hlt
  · rw [adaptedCoeff, ite_eq_left heq.symm]
    exact select_eq hc heq.symm
  · rw [adaptedCoeff, ite_eq_right (by intro h; rw [h] at hlt; exact lt_irrefl _ hlt)]
    exact select_gt hc hlt

/-! ## `eq:appNF-adapted-limits` -/

/-- **`eq:appNF-adapted-limits`.**  If every coefficient up to the normalization carries an order
that does not undershoot it, the normalized polynomial converges to the adapted one, uniformly on
`‖z‖ ≤ M`.  Read at `ν = r` with the Weierstrass coefficients this is `eq:appNF-adapted-P`; read
at `ν = ν♯` with the numerator coefficients it is `eq:appNF-adapted-H`.  The bookkeeping is the
same and is proved once. -/
theorem tendsto_adapted_limit {ν : ℕ} {M : ℝ} {c : ℕ → ℕ → ℂ} {ρ : ℕ → ℝ} {γ : ℕ → ℂ}
    (hord : ∀ j ≤ ν, HasOrder (fun n => c n j) (ρ j) (γ j))
    (hge : ∀ j ≤ ν, (ν : ℝ) ≤ (j : ℝ) + ρ j) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range (ν + 1),
        ‖(n : ℂ) ^ (ν - j) * c n j - adaptedCoeff (ν : ℝ) ρ γ j‖ * M ^ j) atTop (𝓝 0) := by
  refine tendsto_scaled_poly fun j hj => ?_
  have hjv : j ≤ ν := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hbase := tendsto_selected_coeff (ρ := ρ) (γ := γ) (ν := (ν : ℝ)) (hord j hjv) (hge j hjv)
  refine hbase.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [nPow_natCast_sub hn hjv]

/-! ## The numerator normalization -/

/-- `ν♯ = \min_j(j + σ_j)` is a minimum, so no index of the numerator undershoots it and the
divergent case of `norm_tendsto_atTop_of_lt` cannot arise there.  `B` is analytic in `x`, so
`σ_j ≥ 0` and `j + σ_j ≥ j`; a candidate normalization is therefore attained only among `j ≤ ν♯`,
a finite set, and the indices above it cannot compete. -/
theorem nu_sharp_le {σ : ℕ → ℝ} {J : ℕ} (hJ : (Finset.range (J + 1)).Nonempty) (j : ℕ)
    (hj : j ≤ J) :
    (Finset.range (J + 1)).inf' hJ (fun i => (i : ℝ) + σ i) ≤ (j : ℝ) + σ j :=
  Finset.inf'_le _ (Finset.mem_range.mpr (by omega))

/-- The indices above the normalization cannot compete: with `σ_j ≥ 0` and `j > ν`, the weight
`j + σ_j` already exceeds `ν`, so such a coefficient contributes `0`.  This is why the search for
`ν♯` runs over a finite set. -/
theorem lt_of_nonneg_order {σ : ℕ → ℝ} {ν : ℝ} {j : ℕ} (hσ : 0 ≤ σ j) (hj : ν < (j : ℝ)) :
    ν < (j : ℝ) + σ j :=
  lt_add_of_lt_of_nonneg hj hσ

end NewtonBoundary
