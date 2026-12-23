import NewtonBoundary.ChebyshevUnfolding

/-!
# The Mehler--Heine limit in its own parametrization

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, §4 «M\"obius collapse and the
point-to-band opening» (`sec:mobius-opening`), the parametrization-independent form of
`cor:Cheb-sinc`:

    (1/n) U_{n-1}(1 - λ/(2n²)) ⟶ sinc √λ .

`ChebyshevUnfolding.tendsto_uEval_cos_div` proves the limit along the exact parametrization
`x = cos(θ/n)`.  The corollary's own statement is at the argument `1 - λ/(2n²)`, and the two
agree only to `O(n^{-4})`; transferring between them by an estimate would need a bound on
`U'_{n-1}` near `1`, which is neither here nor in Mathlib.

No such bound is needed.  Put

    t_n = √λ/(2n),      φ_n = 2 arcsin t_n ,

so that `cos φ_n = 1 - 2t_n² = 1 - λ/(2n²)` **exactly**: the argument is a cosine on the nose,
not to `O(n^{-4})`.  Then `U_{n-1}(cos φ) sin φ = sin(nφ)` gives

    (1/n) U_{n-1}(1 - λ/(2n²)) = sin(n φ_n) / (n sin φ_n),

and both parts are elementary: `n sin φ_n = √λ √(1 - t_n²)` is an identity, and `n φ_n → √λ`
because `arcsin` is squeezed between `t` and `t/√(1-t²)` — the first from `sin u ≤ u`, the
second from `u < tan u`.

Proved here:

* `arcsin_le_div_sqrt`, `self_le_arcsin` — the two-sided bound on `arcsin`.
* `cos_two_arcsin`, `sin_two_arcsin` — the exact cosine and sine of `φ_n`.
* `tendsto_two_mul_arcsin` — `n φ_n → √λ`, by the squeeze.
* `tendsto_uEval_mehler_heine` — **the limit**, for every `λ ≥ 0`.

Composed with `ChebyshevUnfolding.chebQ_eq_generating_coeff` and the endpoint values of
`eq:Cheb-Q`, this is `cor:Cheb-sinc` at the argument the corollary states it at,
`p_{ε,±} ∓ h_ε λ/(2n²)`, rather than along the parametrization `p = m_ε ± h_ε cos(θ/n)` that
`ChebyshevUnfolding.tendsto_chebQ_sinc` uses.

Sorry-free.
-/

namespace NewtonBoundary

open Filter Real Polynomial.Chebyshev

open scoped Topology

/-! ### Two-sided bounds on `arcsin` -/

/-- `t ≤ arcsin t` on `[0,1]`: apply `sin u ≤ u` at `u = arcsin t`. -/
theorem self_le_arcsin {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : t ≤ arcsin t := by
  have hs : Real.sin (arcsin t) = t := Real.sin_arcsin (by linarith) ht1
  have hnn : 0 ≤ arcsin t := Real.arcsin_nonneg.mpr ht0
  have := Real.sin_le hnn
  linarith [hs ▸ this]

/-- `arcsin t ≤ t/√(1-t²)` on `[0,1)`: apply `u < tan u` at `u = arcsin t`, where
`sin u = t` and `cos u = √(1-t²)`. -/
theorem arcsin_le_div_sqrt {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    arcsin t ≤ t / Real.sqrt (1 - t ^ 2) := by
  have ht1' : t ≤ 1 := ht1.le
  have hs : Real.sin (arcsin t) = t := Real.sin_arcsin (by linarith) ht1'
  have hc : Real.cos (arcsin t) = Real.sqrt (1 - t ^ 2) := by
    rw [Real.cos_arcsin]
  have hcpos : 0 < Real.sqrt (1 - t ^ 2) := by
    refine Real.sqrt_pos.mpr ?_
    nlinarith
  rcases eq_or_lt_of_le ht0 with heq | hpos
  · rw [← heq, Real.arcsin_zero, zero_div]
  · have hu0 : 0 < arcsin t := Real.arcsin_pos.mpr hpos
    have hu2 : arcsin t < π / 2 := by
      refine lt_of_le_of_ne (Real.arcsin_le_pi_div_two t) ?_
      intro h
      rw [h, Real.sin_pi_div_two] at hs
      linarith
    have htan := Real.lt_tan hu0 hu2
    rw [Real.tan_eq_sin_div_cos, hs, hc] at htan
    rw [le_div_iff₀ hcpos]
    exact le_of_lt ((lt_div_iff₀ hcpos).mp htan)

/-! ### The exact cosine and sine of the doubled angle -/

/-- `cos(2 arcsin t) = 1 - 2t²`, exactly. -/
theorem cos_two_arcsin {t : ℝ} (ht0 : -1 ≤ t) (ht1 : t ≤ 1) :
    Real.cos (2 * arcsin t) = 1 - 2 * t ^ 2 := by
  have hs : Real.sin (arcsin t) = t := Real.sin_arcsin ht0 ht1
  have hpy := Real.sin_sq_add_cos_sq (arcsin t)
  rw [Real.cos_two_mul]
  nlinarith [hs, hpy]

/-- `sin(2 arcsin t) = 2t√(1-t²)`, exactly. -/
theorem sin_two_arcsin {t : ℝ} (ht0 : -1 ≤ t) (ht1 : t ≤ 1) :
    Real.sin (2 * arcsin t) = 2 * t * Real.sqrt (1 - t ^ 2) := by
  have hs : Real.sin (arcsin t) = t := Real.sin_arcsin ht0 ht1
  have hc : Real.cos (arcsin t) = Real.sqrt (1 - t ^ 2) := Real.cos_arcsin t
  rw [Real.sin_two_mul, hs, hc]

/-! ### The angle scales to `√λ` -/

/-- **`n φ_n → √λ`.**  With `t_n = √λ/(2n)` the angle `φ_n = 2 arcsin t_n` satisfies
`√λ ≤ nφ_n ≤ √λ/√(1-t_n²)`, and the right side tends to `√λ`. -/
theorem tendsto_two_mul_arcsin (lam : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * (2 * arcsin (Real.sqrt lam / (2 * (n : ℝ))))) atTop
      (𝓝 (Real.sqrt lam)) := by
  set L := Real.sqrt lam with hL
  have hL0 : 0 ≤ L := Real.sqrt_nonneg lam
  have ht0 : Tendsto (fun n : ℕ => L / (2 * (n : ℝ))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => L / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat L
    have h3 : Tendsto (fun n : ℕ => L / (n : ℝ) / 2) atTop (𝓝 0) := by
      simpa using h2.div_const 2
    refine h3.congr fun n => ?_
    rw [div_div, mul_comm]
  have hroot : Tendsto (fun n : ℕ => Real.sqrt (1 - (L / (2 * (n : ℝ))) ^ 2)) atTop (𝓝 1) := by
    have hsq : Tendsto (fun n : ℕ => 1 - (L / (2 * (n : ℝ))) ^ 2) atTop (𝓝 1) := by
      have hp := ht0.pow 2
      simpa using (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop) (α := ℕ)).sub hp
    have hc : Tendsto Real.sqrt (𝓝 (1 : ℝ)) (𝓝 (Real.sqrt 1)) := Real.continuous_sqrt.tendsto 1
    rw [Real.sqrt_one] at hc
    exact hc.comp hsq
  have hupper : Tendsto (fun n : ℕ => L / Real.sqrt (1 - (L / (2 * (n : ℝ))) ^ 2)) atTop (𝓝 L) := by
    have hdiv := (tendsto_const_nhds (x := L) (f := atTop) (α := ℕ)).div hroot one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil L))] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hLn : L ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil L) (by exact_mod_cast le_trans (le_max_right 1 _) hn)
    have htn0 : 0 ≤ L / (2 * (n : ℝ)) := by positivity
    have htn1 : L / (2 * (n : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hmul : (n : ℝ) * (2 * (L / (2 * (n : ℝ)))) = L := by field_simp
    calc L = (n : ℝ) * (2 * (L / (2 * (n : ℝ)))) := hmul.symm
      _ ≤ (n : ℝ) * (2 * arcsin (L / (2 * (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left (by linarith [self_le_arcsin htn0 htn1]) hn0.le
  · filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil L))] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hLn : L ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil L) (by exact_mod_cast le_trans (le_max_right 1 _) hn)
    have htn0 : 0 ≤ L / (2 * (n : ℝ)) := by positivity
    have htn1 : L / (2 * (n : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have hpos : 0 < Real.sqrt (1 - (L / (2 * (n : ℝ))) ^ 2) := by
      refine Real.sqrt_pos.mpr ?_
      nlinarith
    have hmul : (n : ℝ) * (2 * (L / (2 * (n : ℝ)))) = L := by field_simp
    have hb := arcsin_le_div_sqrt htn0 htn1
    calc (n : ℝ) * (2 * arcsin (L / (2 * (n : ℝ))))
        ≤ (n : ℝ) * (2 * (L / (2 * (n : ℝ)) / Real.sqrt (1 - (L / (2 * (n : ℝ))) ^ 2))) :=
          mul_le_mul_of_nonneg_left (by linarith) hn0.le
      _ = L / Real.sqrt (1 - (L / (2 * (n : ℝ))) ^ 2) := by
          field_simp

/-! ### The limit -/

/-- **The Mehler--Heine limit in the corollary's own parametrization.**
`(1/n)U_{n-1}(1 - λ/(2n²)) → sinc √λ`, for every `λ ≥ 0`.

The argument is written as `cos φ_n` with `φ_n = 2 arcsin(√λ/(2n))`, which is an **identity**
and not an approximation, so `U_{n-1}(cos φ)sin φ = sin(nφ)` applies directly and no estimate
on `U'_{n-1}` is needed.  The numerator converges because `nφ_n → √λ`; the denominator
`n sin φ_n = √λ√(1 - λ/(4n²))` converges to `√λ` by inspection. -/
theorem tendsto_uEval_mehler_heine {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (fun n : ℕ => (U ℝ ((n : ℤ) - 1)).eval (1 - lam / (2 * (n : ℝ) ^ 2)) / n) atTop
      (𝓝 (Real.sinc (Real.sqrt lam))) := by
  rcases eq_or_lt_of_le hlam with hzero | hpos
  · -- `λ = 0`: the argument is `1`, where `U_{n-1}(1) = n`.
    subst hzero
    have hconst : ∀ᶠ n : ℕ in atTop,
        (U ℝ ((n : ℤ) - 1)).eval (1 - (0 : ℝ) / (2 * (n : ℝ) ^ 2)) / n = 1 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [zero_div, sub_zero]
      rw [U_eval_one]
      push_cast
      field_simp
      ring
    rw [Real.sqrt_zero, Real.sinc_zero]
    exact Tendsto.congr' (hconst.mono fun n h => h.symm) tendsto_const_nhds
  · set L := Real.sqrt lam with hL
    have hL0 : 0 < L := Real.sqrt_pos.mpr hpos
    have hLsq : L ^ 2 = lam := Real.sq_sqrt hlam
    -- the angle and its two exact trigonometric values
    set t : ℕ → ℝ := fun n => L / (2 * (n : ℝ)) with ht
    have hangle := tendsto_two_mul_arcsin lam
    have hnum : Tendsto (fun n : ℕ => Real.sin ((n : ℝ) * (2 * arcsin (t n)))) atTop
        (𝓝 (Real.sin L)) := (Real.continuous_sin.tendsto L).comp hangle
    have hroot : Tendsto (fun n : ℕ => Real.sqrt (1 - (t n) ^ 2)) atTop (𝓝 1) := by
      have ht0 : Tendsto t atTop (𝓝 0) := by
        have h2 : Tendsto (fun n : ℕ => L / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_div_atTop_nhds_zero_nat L
        have h3 : Tendsto (fun n : ℕ => L / (n : ℝ) / 2) atTop (𝓝 0) := by
          simpa using h2.div_const 2
        refine h3.congr fun n => ?_
        rw [ht, div_div, mul_comm]
      have hsq : Tendsto (fun n : ℕ => 1 - (t n) ^ 2) atTop (𝓝 1) := by
        have hp := ht0.pow 2
        simpa using (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop) (α := ℕ)).sub hp
      have hc : Tendsto Real.sqrt (𝓝 (1 : ℝ)) (𝓝 (Real.sqrt 1)) := Real.continuous_sqrt.tendsto 1
      rw [Real.sqrt_one] at hc
      exact hc.comp hsq
    have hden : Tendsto (fun n : ℕ => L * Real.sqrt (1 - (t n) ^ 2)) atTop (𝓝 L) := by
      simpa using hroot.const_mul L
    have hlim : Tendsto (fun n : ℕ =>
        Real.sin ((n : ℝ) * (2 * arcsin (t n))) / (L * Real.sqrt (1 - (t n) ^ 2))) atTop
        (𝓝 (Real.sin L / L)) := hnum.div hden hL0.ne'
    rw [Real.sinc_of_ne_zero hL0.ne']
    refine Tendsto.congr' ?_ hlim
    filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (2 * L)))] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnpos
    have hLn : 2 * L ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil (2 * L)) (by exact_mod_cast le_trans (le_max_right 1 _) hn)
    have htn0 : 0 < t n := by rw [ht]; positivity
    have htn1 : t n < 1 := by
      rw [ht]
      rw [div_lt_one (by positivity)]
      linarith
    -- the argument really is a cosine
    have h4 : (t n) ^ 2 = lam / (4 * (n : ℝ) ^ 2) := by
      rw [ht, div_pow, hLsq]
      congr 1
      ring
    have hts : 2 * (t n) ^ 2 = lam / (2 * (n : ℝ) ^ 2) := by
      rw [h4]
      field_simp
      ring
    have hcos : Real.cos (2 * arcsin (t n)) = 1 - lam / (2 * (n : ℝ) ^ 2) := by
      rw [cos_two_arcsin (by linarith) htn1.le, hts]
    have hsinpos : 0 < Real.sqrt (1 - (t n) ^ 2) := by
      refine Real.sqrt_pos.mpr ?_
      nlinarith
    have hsin : Real.sin (2 * arcsin (t n)) = 2 * t n * Real.sqrt (1 - (t n) ^ 2) :=
      sin_two_arcsin (by linarith) htn1.le
    have hsinne : Real.sin (2 * arcsin (t n)) ≠ 0 := by
      rw [hsin]
      positivity
    have hU := Polynomial.Chebyshev.U_real_cos (2 * arcsin (t n)) ((n : ℤ) - 1)
    have hcast : ((((n : ℤ) - 1 : ℤ) : ℝ) + 1) * (2 * arcsin (t n))
        = (n : ℝ) * (2 * arcsin (t n)) := by
      push_cast
      ring
    rw [hcast] at hU
    have hval : (U ℝ ((n : ℤ) - 1)).eval (Real.cos (2 * arcsin (t n)))
        = Real.sin ((n : ℝ) * (2 * arcsin (t n))) / Real.sin (2 * arcsin (t n)) :=
      eq_div_of_mul_eq hsinne hU
    rw [← hcos, hval, hsin, ht]
    field_simp

end NewtonBoundary
