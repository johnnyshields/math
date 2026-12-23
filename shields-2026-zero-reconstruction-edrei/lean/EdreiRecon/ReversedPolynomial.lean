import EdreiRecon.LagrangeInversion
import EdreiRecon.Reflection
import EdreiRecon.XiTransform
import EdreiRecon.WeakLimit
import Mathlib.Algebra.Polynomial.Reverse

/-!
# The reversed-polynomial identity and the exact power sums

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §3.1 «Reversed-polynomial identity»
(`subsec:scalar-reversed`, `lem:reversed`) and §3.2 «Exact power sums» (`subsec:scalar-powers`,
`thm:power-sums`).

The symbol enters as `h = 1 - f` of order one, written `h = X · hQ` with `hQ` a unit and
`d₁ = hQ(0)`; `χ = X · chiQ` is its compositional inverse, `chiQ · chiQinv = 1`, and `e` is the
inverse of `d₁`.  **Nothing is a quotient.**  The paper's `w^{n+1}/χ(w)^{n+1}` is `chiQinv^{n+1}`,
its `d₁χ(w)/w` is `C d₁ * chiQ`, its `wχ'(w)/χ(w)` is `χ' * chiQinv`, and its `(t/(1-f(t)))^ℓ` is
`hQinv^ℓ`, so every object below is an honest power series and no division by `X` appears.

* `redB_eq_sum` is the first display of the proof of `lem:reversed`, `B_n(p) = ∑_{ℓ=1}^n p^ℓ
  [t^n] h(t)^ℓ`, in the reduced form `B_n/p = ∑_{ℓ<n} p^ℓ [t^n]h^{ℓ+1}` that `Reflection.redB`
  supplies without dividing.
* `normQPoly` is `Q_n = B_n/(p d₁^n)` of `eq:Qn` as a polynomial in the spectral parameter;
  `normQPoly_eq_normQ` identifies it with `Reflection.normQ` over the parameter ring `A[p]` at
  `p = X`, and `pencilCoeff_eq_normQPoly` is `eq:Qn` itself, `B_n(p) = p d₁^n Q_n(p)`, which is
  what ties the reversed polynomial to the pencil of `eq:intro-pencil`.  `revPoly` is the
  reversed polynomial `R_n(w) = w^{n-1}Q_n(1/w)` of `eq:Rn`, formed
  with `Polynomial.reflect`, and `coeff_revPoly` is `[w^j] R_n = d₁^{-n}[t^n]h^{n-j}` for
  `0 ≤ j ≤ n`, both sides vanishing at `j = n`.
* `coeff_pow_eq_coeff_revSeries` is the Lagrange--Bürmann step, `[t^n]h^{n-j} = [w^j](χ'
  chiQinv^{n+1})`; it is one application of `LagrangeInversion.coeff_subst_mul_inv_pow_mul_
  derivative` with `F = h^{n-j}` at index `n`.  Together with `coeff_revPoly` this is
  **`lem:reversed`**, `coeff_revPoly_eq_coeff_revSeries`: `R_n` and `e^n χ' chiQinv^{n+1}` agree
  in every degree `j ≤ n`, which is what `eq:reversed-formula`'s `+ O(w^{n+1})` abbreviates.
* `coeff_logOf_revPoly` is **`eq:log-reversed`**, `log R_n = -n log(d₁χ/w) + log(wχ'/χ)` through
  degree `n`.  The transfer of a congruence across a logarithm is `coeff_logOf_congr`, proved by
  differentiating: `(log F)'F = F'` forces `X^N ∣ (log F)' - (log G)'` when `X^{N+1} ∣ F - G`.
* `exact_power_sums` is **`eq:exact-powers`**, `∑_j ρ_{n,j}^ℓ = n m_ℓ + γ_ℓ` for `1 ≤ ℓ ≤ n`,
  with `m_ℓ = scalarMoment` and `γ_ℓ = scalarCorrection` of `eq:moments` and `eq:corrections`;
  `scalarMoment_eq_moments` is `eq:moments` itself, `ℓ[w^ℓ]log(d₁χ/w) = [t^ℓ](t/(1-f(t)))^ℓ`,
  taken from `LagrangeInversion.nsmul_coeff_logOf_chi` rather than reproved; its right-hand side
  is `XiTransform.moments`, which is the join between this module and `EdreiRecon.XiTransform`.
* `exists_tendsto_empirical_of_reversed` is **`thm:power-sums`' convergence half**: the empirical
  measures of the zeros converge weakly to a probability measure on `[0,1]` with moments `m_ℓ`.
  It consumes `WeakLimit.exists_tendsto_empirical_of_tendsto_powerSum` through
  `exists_tendsto_empirical_of_eventually_exact_powers`, which weakens the power-sum hypothesis
  of `WeakLimit.exists_tendsto_empirical_of_exact_powers` to hold only eventually — `eq:exact-
  powers` is available at `ℓ ≤ n` only, and the limit is along `atTop`.  That every zero lies in
  `[0,1]` is the hypothesis `hroot`, visible in the type.  The paper quotes it from Brändén and
  Leite; this development does not.  `SturmPencil` proves it from the T-system, and
  `PowerSumsUnconditional.exists_tendsto_empirical_of_symbol` constructs both `ρ` and `hfac`
  from the Sturm data, so at a symbol satisfying the minor-positivity hypotheses `hroot` is
  discharged rather than assumed.
* The Newton step `ℓ [w^ℓ] log ∏_j(1 - ρ_j w) = -∑_j ρ_j^ℓ`
  (`nsmul_coeff_logOf_prod_one_sub`) is proved from `logOf_mul` and
  `logOf(1 - ρX) = -∑_ℓ ρ^ℓ X^ℓ/ℓ`, not from Newton's identities, which are not needed.
* `exact_power_sums_nonvacuous` exhibits `h(t) = t` as a witness meeting every hypothesis, so
  the bundle is not a disguised contradiction.

`logOf_mul`, `logOf_pow`, `logOf_unitInv`, `logOf_prod` and `logOf_one` are the multiplicative
laws of `PowerSeries.logOf`, which the pinned Mathlib does not carry; each is proved by
`derivative.ext` against `derivative_logOf_mul`.

`Algebra ℚ A` is what `PowerSeries.log` costs, and `IsAddTorsionFree A` is what dividing by `ℓ`
costs; both hold for every `ℚ`-algebra and in particular for `ℝ`, over which the weak limit is
taken.

Sorry-free.
-/

namespace EdreiRecon

open PowerSeries

section Cancel

variable {A : Type*} [CommRing A] {U D : A⟦X⟧}

/-- A series with constant term one is cancellable. -/
theorem eq_zero_of_mul_unit (hU : constantCoeff U = 1) (h : D * U = 0) : D = 0 :=
  calc D = D * (U * unitInv U) := by rw [mul_unitInv hU, mul_one]
    _ = D * U * unitInv U := by ring
    _ = 0 := by rw [h, zero_mul]

theorem eq_of_mul_unit {D' : A⟦X⟧} (hU : constantCoeff U = 1) (h : D * U = D' * U) : D = D' :=
  sub_eq_zero.mp (eq_zero_of_mul_unit hU (by linear_combination h))

end Cancel

section Log

variable {A : Type*} [CommRing A] [Algebra ℚ A] [IsAddTorsionFree A] {F G : A⟦X⟧}

theorem logOf_one : logOf (1 : A⟦X⟧) = 0 := by
  refine derivative.ext ?_ ?_
  · have h := derivative_logOf_mul (F := (1 : A⟦X⟧)) (by simp)
    rw [mul_one, derivative_one] at h
    rw [h, map_zero]
  · rw [constantCoeff_logOf (by simp), map_zero]

theorem logOf_mul (hF : constantCoeff F = 1) (hG : constantCoeff G = 1) :
    logOf (F * G) = logOf F + logOf G := by
  have hFG : constantCoeff (F * G) = 1 := by rw [map_mul, hF, hG, one_mul]
  refine derivative.ext ?_ ?_
  · refine eq_of_mul_unit hFG ?_
    have h1 := derivative_logOf_mul hF
    have h2 := derivative_logOf_mul hG
    have h3 := derivative_logOf_mul hFG
    rw [Derivation.leibniz] at h3
    simp only [smul_eq_mul] at h3
    rw [map_add, add_mul]
    linear_combination h3 - G * h1 - F * h2
  · rw [constantCoeff_logOf hFG, map_add, constantCoeff_logOf hF, constantCoeff_logOf hG,
      add_zero]

theorem logOf_pow (hF : constantCoeff F = 1) (n : ℕ) : logOf (F ^ n) = n • logOf F := by
  induction n with
  | zero => rw [pow_zero, zero_smul, logOf_one]
  | succ n ih =>
    have hn : constantCoeff (F ^ n) = 1 := by rw [map_pow, hF, one_pow]
    rw [pow_succ, logOf_mul hn hF, ih, succ_nsmul]

theorem logOf_unitInv (hF : constantCoeff F = 1) : logOf (unitInv F) = -logOf F := by
  have h := logOf_mul hF (constantCoeff_unitInv F)
  rw [mul_unitInv hF, logOf_one] at h
  linear_combination -h

theorem logOf_prod {ι : Type*} (s : Finset ι) (F : ι → A⟦X⟧)
    (hF : ∀ i, constantCoeff (F i) = 1) :
    logOf (∏ i ∈ s, F i) = ∑ i ∈ s, logOf (F i) := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, logOf_one]
  | cons i s hi ih =>
    have hprod : constantCoeff (∏ j ∈ s, F j) = 1 := by
      rw [map_prod]
      exact Finset.prod_eq_one fun j _ => hF j
    rw [Finset.prod_cons, Finset.sum_cons, logOf_mul (hF i) hprod, ih]

/-- Congruence through degree `N` is preserved by the formal logarithm.  This is the paper's
"both sides have constant term one, so formal logarithms preserve the congruence". -/
theorem coeff_logOf_congr (hF : constantCoeff F = 1) (hG : constantCoeff G = 1) {N : ℕ}
    (hc : ∀ j ≤ N, coeff j F = coeff j G) {j : ℕ} (hj : j ≤ N) :
    coeff j (logOf F) = coeff j (logOf G) := by
  obtain ⟨T, hT⟩ : (X : A⟦X⟧) ^ (N + 1) ∣ (F - G) := by
    rw [X_pow_dvd_iff]
    intro m hm
    rw [map_sub, hc m (by omega), sub_self]
  set D : A⟦X⟧ := d⁄dX (logOf F) - d⁄dX (logOf G) with hDdef
  have hderiv : d⁄dX F - d⁄dX G = X ^ N * (((N : A⟦X⟧) + 1) * T + X * d⁄dX T) := by
    have h : d⁄dX (F - G) = d⁄dX (X ^ (N + 1) * T) := by rw [hT]
    rw [map_sub, Derivation.leibniz, derivative_pow, derivative_X] at h
    simp only [smul_eq_mul, Nat.add_sub_cancel] at h
    rw [h]
    push_cast
    ring
  have hDF : D * F
      = X ^ N * ((((N : A⟦X⟧) + 1) * T + X * d⁄dX T) - X * (d⁄dX (logOf G) * T)) := by
    have h1 := derivative_logOf_mul hF
    have h2 := derivative_logOf_mul hG
    have hFG : F = G + X ^ (N + 1) * T := by linear_combination hT
    rw [hDdef, sub_mul, h1]
    nth_rewrite 2 [hFG]
    rw [mul_add, ← mul_assoc, h2]
    linear_combination hderiv
  have hdvd : (X : A⟦X⟧) ^ N ∣ D := by
    refine ⟨((((N : A⟦X⟧) + 1) * T + X * d⁄dX T) - X * (d⁄dX (logOf G) * T)) * unitInv F, ?_⟩
    calc D = D * (F * unitInv F) := by rw [mul_unitInv hF, mul_one]
      _ = D * F * unitInv F := by ring
      _ = _ := by rw [hDF, mul_assoc]
  obtain _ | i := j
  · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_logOf hF, constantCoeff_logOf hG]
  · have hz : coeff i D = 0 := (X_pow_dvd_iff.mp hdvd) i (by omega)
    rw [hDdef, map_sub, coeff_derivative, coeff_derivative, sub_eq_zero] at hz
    refine IsAddTorsionFree.nsmul_right_injective (n := i + 1) (by omega) ?_
    simp only [nsmul_eq_mul]
    push_cast
    linear_combination hz

end Log

/-! ### The Newton step: the logarithm of a factored polynomial -/

section Newton

variable {A : Type*} [CommRing A] [Algebra ℚ A] [IsAddTorsionFree A]

omit [Algebra ℚ A] [IsAddTorsionFree A] in
@[simp] theorem constantCoeff_one_sub_C_mul_X (ρ : A) :
    constantCoeff (1 - C ρ * X : A⟦X⟧) = 1 := by simp

omit [IsAddTorsionFree A] in
/-- `log(1 - ρ w) = -∑_{ℓ ≥ 1} ρ^ℓ w^ℓ/ℓ`, with the denominator cleared. -/
theorem nsmul_coeff_logOf_one_sub (ρ : A) {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    (ℓ : A) * coeff ℓ (logOf (1 - C ρ * X : A⟦X⟧)) = -ρ ^ ℓ := by
  have hsub : (1 - C ρ * X : A⟦X⟧) - 1 = (-ρ) • X := by
    rw [smul_eq_C_mul, map_neg]
    ring
  have hlog : logOf (1 - C ρ * X : A⟦X⟧) = rescale (-ρ) (log A) := by
    rw [logOf_eq, hsub, rescale_eq_subst]
  have hcast : (ℓ : A) * algebraMap ℚ A ((-1 : ℚ) ^ (ℓ + 1) / ℓ) = (-1 : A) ^ (ℓ + 1) := by
    have hℓQ : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ
    have : (ℓ : A) = algebraMap ℚ A (ℓ : ℚ) := by simp
    rw [this, ← map_mul]
    rw [show (ℓ : ℚ) * ((-1 : ℚ) ^ (ℓ + 1) / ℓ) = (-1 : ℚ) ^ (ℓ + 1) by field_simp]
    push_cast
    simp
  have hsign : ((-ρ : A)) ^ ℓ * (-1 : A) ^ (ℓ + 1) = -ρ ^ ℓ := by
    have h1 : ((-1 : A)) ^ ℓ * (-1 : A) ^ (ℓ + 1) = -1 := by
      rw [← pow_add, show ℓ + (ℓ + 1) = 2 * ℓ + 1 by ring, pow_succ, pow_mul]
      norm_num
    rw [neg_pow]
    linear_combination ρ ^ ℓ * h1
  rw [hlog, coeff_rescale, coeff_log, ite_eq_right hℓ]
  linear_combination ((-ρ : A)) ^ ℓ * hcast + hsign

/-- **The Newton step.**  For `R(w) = ∏_j (1 - ρ_j w)`, `ℓ [w^ℓ] log R = -∑_j ρ_j^ℓ`.  Proved
from `logOf_mul` and the single-factor expansion, not from Newton's identities. -/
theorem nsmul_coeff_logOf_prod_one_sub {ι : Type*} [Fintype ι] (ρ : ι → A) {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    (ℓ : A) * coeff ℓ (logOf (∏ i, (1 - C (ρ i) * X : A⟦X⟧))) = -∑ i, ρ i ^ ℓ := by
  rw [logOf_prod Finset.univ _ (fun i => constantCoeff_one_sub_C_mul_X (ρ i)), map_sum,
    Finset.mul_sum]
  simp_rw [nsmul_coeff_logOf_one_sub _ hℓ]
  simp

end Newton

/-! ### `B_n(p) = ∑_{ℓ=1}^n p^ℓ [t^n] h(t)^ℓ` -/

section PencilExpansion

variable {R : Type*} [CommRing R] {h : R⟦X⟧}

/-- The geometric expansion of the reduced pencil, truncated after `N` terms with an exact
remainder. -/
theorem redPencil_geom (hh : constantCoeff h = 0) (p : R) (N : ℕ) :
    h * reciprocalPencil h p
      = (∑ ℓ ∈ Finset.range N, C p ^ ℓ * h ^ (ℓ + 1))
        + C p ^ N * h ^ N * (h * reciprocalPencil h p) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    nth_rewrite 1 [ih]
    have hF := pencil_eq_one_add hh p
    linear_combination (C p ^ N * h ^ (N + 1)) * hF

/-- **The first display in the proof of `lem:reversed`**, in its reduced form:
`B_n(p)/p = ∑_{ℓ<n} p^ℓ [t^n] h^{ℓ+1}`, equivalently `B_n(p) = ∑_{ℓ=1}^{n} p^ℓ [t^n] h(t)^ℓ`. -/
theorem redB_eq_sum (hh : constantCoeff h = 0) (p : R) (n : ℕ) :
    redB h p n = ∑ ℓ ∈ Finset.range n, p ^ ℓ * coeff n (h ^ (ℓ + 1)) := by
  obtain ⟨g, hg⟩ : (X : R⟦X⟧) ∣ h := X_dvd_iff.mpr hh
  have htail : coeff n (C p ^ n * h ^ n * (h * reciprocalPencil h p)) = 0 := by
    have hrw : (C p ^ n * h ^ n * (h * reciprocalPencil h p) : R⟦X⟧)
        = X ^ (n + 1) * (C p ^ n * g ^ (n + 1) * reciprocalPencil h p) := by
      rw [hg]; ring
    rw [hrw, coeff_X_pow_mul', ite_eq_right (by omega)]
  rw [redB, redPencil_geom hh p n, map_add, htail, add_zero, map_sum]
  exact Finset.sum_congr rfl fun ℓ _ => by rw [← map_pow, coeff_C_mul]

end PencilExpansion

/-! ### The reversed polynomial -/

section Reversed

variable {A : Type*} [CommRing A] {h : A⟦X⟧} {e : A}

/-- `Q_n(p) = B_n(p)/(p d₁^n)` of `eq:Qn`, as a polynomial in the spectral parameter; `e`
stands for `d₁⁻¹`. -/
noncomputable def normQPoly (h : A⟦X⟧) (e : A) (n : ℕ) : Polynomial A :=
  ∑ i ∈ Finset.range n, Polynomial.monomial i (e ^ n * coeff n (h ^ (i + 1)))

/-- The reversed polynomial `R_n(w) = w^{n-1} Q_n(1/w)` of `eq:Rn`. -/
noncomputable def revPoly (h : A⟦X⟧) (e : A) (n : ℕ) : Polynomial A :=
  Polynomial.reflect (n - 1) (normQPoly h e n)

theorem coeff_normQPoly (n i : ℕ) :
    (normQPoly h e n).coeff i = if i < n then e ^ n * coeff n (h ^ (i + 1)) else 0 := by
  rw [normQPoly, Polynomial.finsetSum_coeff]
  by_cases hi : i < n
  · rw [ite_eq_left hi, Finset.sum_eq_single i]
    · rw [Polynomial.coeff_monomial, ite_eq_left rfl]
    · intro b _ hb
      rw [Polynomial.coeff_monomial, ite_eq_right hb]
    · intro hmem
      exact absurd (Finset.mem_range.mpr hi) hmem
  · rw [ite_eq_right hi]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [Polynomial.coeff_monomial, ite_eq_right]
    rintro rfl
    exact hi (Finset.mem_range.mp hb)

/-- `Q_n` really is `B_n/(p d₁^n)`: the polynomial `normQPoly` agrees with `Reflection.normQ`
formed over the parameter ring `A[p]` at `p = X`, with normalizer the unit `d₁`. -/
theorem normQPoly_eq_normQ (hh : constantCoeff h = 0) (u : Aˣ) (n : ℕ)
    (he : e = ((u⁻¹ : Aˣ) : A)) :
    (normQPoly h e n : Polynomial A)
      = normQ (constSeries h) (Units.map (Polynomial.C : A →+* Polynomial A).toMonoidHom u)
          Polynomial.X n := by
  have hc : constantCoeff (constSeries h) = 0 := by simp [hh]
  have hinv : (((Units.map (Polynomial.C : A →+* Polynomial A).toMonoidHom u)⁻¹ :
      (Polynomial A)ˣ) : Polynomial A) = Polynomial.C ((u⁻¹ : Aˣ) : A) := by
    simp
  rw [normQ, hinv, redB_eq_sum hc Polynomial.X n, Finset.mul_sum, normQPoly, he]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpow : coeff n ((constSeries h) ^ (i + 1)) = Polynomial.C (coeff n (h ^ (i + 1))) := by
    rw [constSeries, ← map_pow, coeff_map]
  rw [hpow, ← Polynomial.C_pow, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul]
  ring

/-- **`eq:Qn`** as an identity of polynomials in the spectral parameter:
`B_n(p) = p d₁^n Q_n(p)` for `n ≥ 1`, with `Q_n` the `normQPoly` above.  This is what ties the
reversed polynomial to the pencil of `eq:intro-pencil`. -/
theorem pencilCoeff_eq_normQPoly (hh : constantCoeff h = 0) (u : Aˣ) {n : ℕ} (hn : n ≠ 0)
    (he : e = ((u⁻¹ : Aˣ) : A)) :
    pencilCoeff (constSeries h) Polynomial.X n
      = Polynomial.X * (Polynomial.C ((u : A) ^ n) * normQPoly h e n) := by
  have hc : constantCoeff (constSeries h) = 0 := by simp [hh]
  rw [normQPoly_eq_normQ hh u n he,
    pencilCoeff_eq_normQ hc (Units.map (Polynomial.C : A →+* Polynomial A).toMonoidHom u)
      Polynomial.X hn,
    show ((Units.map (Polynomial.C : A →+* Polynomial A).toMonoidHom u : (Polynomial A)ˣ) :
      Polynomial A) = Polynomial.C (u : A) from rfl, Polynomial.C_pow]

/-- **`lem:reversed`, coefficient form, first half.**  `[w^j] R_n = d₁^{-n} [t^n] h^{n-j}` for
`0 ≤ j ≤ n`, both sides vanishing at `j = n`. -/
theorem coeff_revPoly {n : ℕ} (hn : n ≠ 0) {j : ℕ} (hj : j ≤ n) :
    (revPoly h e n).coeff j = e ^ n * coeff n (h ^ (n - j)) := by
  rw [revPoly, Polynomial.coeff_reflect]
  rcases Nat.lt_or_ge j n with hjn | hjn
  · rw [Polynomial.revAt_le (by omega), coeff_normQPoly, ite_eq_left (by omega),
      show n - 1 - j + 1 = n - j by omega]
  · have hjeq : j = n := by omega
    subst hjeq
    rw [Polynomial.revAt_eq_self_of_lt (by omega), coeff_normQPoly, ite_eq_right (by omega),
      Nat.sub_self, pow_zero, coeff_one, ite_eq_right hn, mul_zero]

end Reversed

/-! ### `lem:reversed` -/

section Inversion

variable {A : Type*} [CommRing A] [IsAddTorsionFree A] {hQ chiQ chiQinv : A⟦X⟧} {d₁ e : A}

omit [IsAddTorsionFree A] in
/-- `χ(w) = w/d₁ + O(w²)`: the linear coefficient of the compositional inverse inverts `d₁`.
`XiTransform.constantCoeff_chiQ_mul` is the same fact in the form `chiQ(0) d₁ = 1`. -/
theorem constantCoeff_chiQ (hchi2 : (X * hQ).subst (X * chiQ) = X)
    (hd₁ : constantCoeff hQ = d₁) (he : d₁ * e = 1) : constantCoeff chiQ = e := by
  have h := constantCoeff_chiQ_mul hchi2 hd₁
  calc constantCoeff chiQ = constantCoeff chiQ * (d₁ * e) := by rw [he, mul_one]
    _ = (constantCoeff chiQ * d₁) * e := by ring
    _ = e := by rw [h, one_mul]

omit [IsAddTorsionFree A] in
theorem constantCoeff_chiQinv (hcv : chiQ * chiQinv = 1)
    (hchi2 : (X * hQ).subst (X * chiQ) = X) (hd₁ : constantCoeff hQ = d₁) (he : d₁ * e = 1) :
    constantCoeff chiQinv = d₁ := by
  have h := congrArg constantCoeff hcv
  rw [map_mul, map_one, constantCoeff_chiQ hchi2 hd₁ he] at h
  calc constantCoeff chiQinv = (d₁ * e) * constantCoeff chiQinv := by rw [he, one_mul]
    _ = d₁ * (e * constantCoeff chiQinv) := by ring
    _ = d₁ := by rw [h, mul_one]

/-- **`lem:reversed`, the Lagrange step** (`eq:reversed-formula`).  With `h = X hQ` of order
one, `χ = X chiQ` its compositional inverse and `chiQ · chiQinv = 1`,

    [t^n] h(t)^{n-j} = [w^j] (χ'(w) · chiQinv(w)^{n+1})     (0 ≤ j ≤ n).

Pole-free: the paper's `w^{n+1} χ'(w)/χ(w)^{n+1}` is `χ' · chiQinv^{n+1}`, since
`χ(w)^{n+1} = w^{n+1} chiQ(w)^{n+1}`. -/
theorem coeff_pow_eq_coeff_revSeries (hcv : chiQ * chiQinv = 1)
    (hchi2 : (X * hQ).subst (X * chiQ) = X) {n j : ℕ} (hj : j ≤ n) :
    coeff n ((X * hQ : A⟦X⟧) ^ (n - j))
      = coeff j (d⁄dX (X * chiQ) * chiQinv ^ (n + 1)) := by
  have hs : HasSubst (X * chiQ : A⟦X⟧) := hasSubst_X_mul chiQ
  have hcov := coeff_subst_mul_inv_pow_mul_derivative (u := chiQ) (v := chiQinv) hcv
    ((X * hQ : A⟦X⟧) ^ (n - j)) n
  rw [subst_pow hs, hchi2,
    show ((X : A⟦X⟧) ^ (n - j) * chiQinv ^ (n + 1) * d⁄dX (X * chiQ))
      = X ^ (n - j) * (d⁄dX (X * chiQ) * chiQinv ^ (n + 1)) by ring,
    coeff_X_pow_mul', ite_eq_left (by omega), show n - (n - j) = j by omega] at hcov
  exact hcov.symm

/-- The right-hand side of `eq:reversed-formula`, written without poles:
`e^n χ'(w) chiQ(w)^{-(n+1)}` for `e = d₁⁻¹`. -/
noncomputable def revSeries (chiQ chiQinv : A⟦X⟧) (e : A) (n : ℕ) : A⟦X⟧ :=
  C (e ^ n) * (d⁄dX (X * chiQ) * chiQinv ^ (n + 1))

omit [IsAddTorsionFree A] in
theorem constantCoeff_revSeries (hcv : chiQ * chiQinv = 1)
    (hchi2 : (X * hQ).subst (X * chiQ) = X) (hd₁ : constantCoeff hQ = d₁) (he : d₁ * e = 1)
    (n : ℕ) : constantCoeff (revSeries chiQ chiQinv e n) = 1 := by
  have hcc : constantCoeff (d⁄dX (X * chiQ)) = constantCoeff chiQ := by
    rw [derivative_X_mul, map_add]
    simp
  rw [revSeries, map_mul, constantCoeff_C, map_mul, map_pow, hcc,
    constantCoeff_chiQ hchi2 hd₁ he, constantCoeff_chiQinv hcv hchi2 hd₁ he]
  calc e ^ n * (e * d₁ ^ (n + 1)) = (d₁ * e) ^ (n + 1) := by ring
    _ = 1 := by rw [he, one_pow]

/-- **`lem:reversed`** (`eq:reversed-formula`), in the coefficient form the paper's
`+ O(w^{n+1})` abbreviates: the reversed polynomial and `e^n χ' chiQ^{-(n+1)}` agree in every
degree `j ≤ n`. -/
theorem coeff_revPoly_eq_coeff_revSeries (hcv : chiQ * chiQinv = 1)
    (hchi2 : (X * hQ).subst (X * chiQ) = X) {n : ℕ} (hn : n ≠ 0) {j : ℕ} (hj : j ≤ n) :
    (revPoly (X * hQ) e n).coeff j = coeff j (revSeries chiQ chiQinv e n) := by
  rw [coeff_revPoly hn hj, coeff_pow_eq_coeff_revSeries hcv hchi2 hj, revSeries, coeff_C_mul]

end Inversion

/-! ### `eq:log-reversed` and the exact power sums -/

section PowerSums

variable {A : Type*} [CommRing A] [Algebra ℚ A] [IsAddTorsionFree A]
  {hQ hQinv chiQ chiQinv : A⟦X⟧} {d₁ e : A}

omit [Algebra ℚ A] [IsAddTorsionFree A] in
/-- `w χ'(w)/χ(w) = χ'(w) chiQinv(w)` has constant term one. -/
theorem constantCoeff_deriv_mul_chiQinv (hcv : chiQ * chiQinv = 1)
    (hchi2 : (X * hQ).subst (X * chiQ) = X) (hd₁ : constantCoeff hQ = d₁) (he : d₁ * e = 1) :
    constantCoeff (d⁄dX (X * chiQ) * chiQinv) = 1 := by
  have hcc : constantCoeff (d⁄dX (X * chiQ)) = constantCoeff chiQ := by
    rw [derivative_X_mul, map_add]
    simp
  rw [map_mul, hcc, constantCoeff_chiQ hchi2 hd₁ he,
    constantCoeff_chiQinv hcv hchi2 hd₁ he, mul_comm]
  exact he

/-- **`eq:log-reversed`**, pole-free.  The paper's
`log R_n = -n log(d₁χ(w)/w) + log(wχ'(w)/χ(w))` holds exactly for the right-hand side of
`eq:reversed-formula`; the `O(w^{n+1})` enters only when it is transferred to `R_n` itself,
which is `coeff_logOf_revPoly` below. -/
theorem logOf_revSeries (hcv : chiQ * chiQinv = 1) (hchi2 : (X * hQ).subst (X * chiQ) = X)
    (hd₁ : constantCoeff hQ = d₁) (he : d₁ * e = 1) (n : ℕ) :
    logOf (revSeries chiQ chiQinv e n)
      = -(n • logOf (C d₁ * chiQ)) + logOf (d⁄dX (X * chiQ) * chiQinv) := by
  have hA : constantCoeff (C d₁ * chiQ : A⟦X⟧) = 1 := constantCoeff_C_mul_chiQ hchi2 hd₁
  have hB : constantCoeff (d⁄dX (X * chiQ) * chiQinv) = 1 :=
    constantCoeff_deriv_mul_chiQinv hcv hchi2 hd₁ he
  have hE : (C e * chiQinv : A⟦X⟧) = unitInv (C d₁ * chiQ) := by
    refine eq_unitInv hA ?_
    calc (C d₁ * chiQ : A⟦X⟧) * (C e * chiQinv) = C (d₁ * e) * (chiQ * chiQinv) := by
          rw [map_mul]; ring
      _ = 1 := by rw [he, hcv, map_one, one_mul]
  have hEc : constantCoeff (C e * chiQinv : A⟦X⟧) = 1 := by
    rw [hE, constantCoeff_unitInv]
  have hsplit : revSeries chiQ chiQinv e n
      = (C e * chiQinv) ^ n * (d⁄dX (X * chiQ) * chiQinv) := by
    rw [revSeries, mul_pow, ← map_pow]
    ring
  rw [hsplit, logOf_mul (by rw [map_pow, hEc, one_pow]) hB, logOf_pow hEc, hE,
    logOf_unitInv hA, smul_neg]

/-- `m_ℓ = ℓ [w^ℓ] log(d₁ χ(w)/w)`, the first form of `eq:moments`. -/
noncomputable def scalarMoment (d₁ : A) (chiQ : A⟦X⟧) (ℓ : ℕ) : A :=
  momentOf (logOf (C d₁ * chiQ)) ℓ

/-- `γ_ℓ = -ℓ [w^ℓ] log(w χ'(w)/χ(w))` of `eq:corrections`. -/
noncomputable def scalarCorrection (chiQ chiQinv : A⟦X⟧) (ℓ : ℕ) : A :=
  -momentOf (logOf (d⁄dX (X * chiQ) * chiQinv)) ℓ

/-- **`eq:moments`.**  The two forms of the moment agree: `ℓ[w^ℓ]log(d₁χ(w)/w)` is
`[t^ℓ](t/(1-f(t)))^ℓ`, which is `XiTransform.moments hQinv ℓ` — the formal quotient `t/h(t)`
being the power series `hQinv`.  This is `LagrangeInversion.nsmul_coeff_logOf_chi` restated,
and it is the join between this module and `EdreiRecon.XiTransform`. -/
theorem scalarMoment_eq_moments (huv : hQ * hQinv = 1)
    (hchi1 : (X * chiQ).subst (X * hQ) = X) (hchi2 : (X * hQ).subst (X * chiQ) = X)
    (hd₁ : constantCoeff hQ = d₁) {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    scalarMoment d₁ chiQ ℓ = moments hQinv ℓ := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  have h := nsmul_coeff_logOf_chi huv hchi1 hchi2 d₁ hd₁ m
  rw [scalarMoment, momentOf, moments, ← h, nsmul_eq_mul]

omit [Algebra ℚ A] in
/-- `R_n` has constant term one, which is what lets the paper take logarithms. -/
theorem constantCoeff_revPoly (hcv : chiQ * chiQinv = 1)
    (hchi2 : (X * hQ).subst (X * chiQ) = X) (hd₁ : constantCoeff hQ = d₁) (he : d₁ * e = 1)
    {n : ℕ} (hn : n ≠ 0) :
    constantCoeff ((revPoly (X * hQ) e n : Polynomial A) : A⟦X⟧) = 1 := by
  have h := coeff_revPoly_eq_coeff_revSeries (chiQinv := chiQinv) (e := e) hcv hchi2 hn
    (j := 0) (Nat.zero_le n)
  rw [← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, h,
    coeff_zero_eq_constantCoeff_apply]
  exact constantCoeff_revSeries hcv hchi2 hd₁ he n

/-- **`eq:log-reversed`.**  Through degree `n`,

    log R_n(w) = -n log(d₁ χ(w)/w) + log(w χ'(w)/χ(w)),

with both logarithms taken of series with constant term one: `d₁χ(w)/w` is `d₁ chiQ` and
`wχ'(w)/χ(w)` is `χ' chiQinv`, so no pole appears. -/
theorem coeff_logOf_revPoly (hcv : chiQ * chiQinv = 1)
    (hchi2 : (X * hQ).subst (X * chiQ) = X) (hd₁ : constantCoeff hQ = d₁) (he : d₁ * e = 1)
    {n : ℕ} (hn : n ≠ 0) {ℓ : ℕ} (hℓ : ℓ ≤ n) :
    coeff ℓ (logOf ((revPoly (X * hQ) e n : Polynomial A) : A⟦X⟧))
      = coeff ℓ (-(n • logOf (C d₁ * chiQ)) + logOf (d⁄dX (X * chiQ) * chiQinv)) := by
  rw [coeff_logOf_congr (constantCoeff_revPoly hcv hchi2 hd₁ he hn)
      (constantCoeff_revSeries hcv hchi2 hd₁ he n)
      (fun j hj => by rw [Polynomial.coeff_coe, coeff_revPoly_eq_coeff_revSeries hcv hchi2 hn hj])
      hℓ,
    logOf_revSeries hcv hchi2 hd₁ he n]

/-- **`thm:power-sums`, the exact power sums `eq:exact-powers`.**  If the reversed polynomial
of `eq:Rn` factors as `∏_{j}(1 - ρ_j w)` — which is real-rootedness, quoted from Brändén and
Leite — then for `1 ≤ ℓ ≤ n`

    ∑_{j=1}^{n-1} ρ_{n,j}^ℓ = n m_ℓ + γ_ℓ.

The restriction `ℓ ≤ n` is the paper's `O(w^{n+1})`. -/
theorem exact_power_sums (hcv : chiQ * chiQinv = 1) (hchi2 : (X * hQ).subst (X * chiQ) = X)
    (hd₁ : constantCoeff hQ = d₁) (he : d₁ * e = 1) {n : ℕ} (hn : n ≠ 0) (ρ : Fin (n - 1) → A)
    (hfac : ((revPoly (X * hQ) e n : Polynomial A) : A⟦X⟧) = ∏ i, (1 - C (ρ i) * X))
    {ℓ : ℕ} (hℓ0 : ℓ ≠ 0) (hℓn : ℓ ≤ n) :
    ∑ i, ρ i ^ ℓ = n * scalarMoment d₁ chiQ ℓ + scalarCorrection chiQ chiQinv ℓ := by
  have hlog : coeff ℓ (logOf (∏ i, (1 - C (ρ i) * X : A⟦X⟧)))
      = coeff ℓ (-((n : ℕ) • logOf (C d₁ * chiQ)) + logOf (d⁄dX (X * chiQ) * chiQinv)) := by
    rw [← hfac]
    exact coeff_logOf_revPoly hcv hchi2 hd₁ he hn hℓn
  have hleft := nsmul_coeff_logOf_prod_one_sub ρ hℓ0
  rw [hlog, map_add, map_neg, map_nsmul, nsmul_eq_mul, mul_add, mul_neg] at hleft
  rw [scalarMoment, scalarCorrection, momentOf, momentOf]
  linear_combination hleft

end PowerSums

/-! ### Satisfiability of the hypothesis bundle -/

section Nonvacuous

variable {A : Type*} [CommRing A]

/-- For `h(t) = t` the reversed polynomial is `R_n = 1`: `F_p = 1/(1-pt)` has `B_n = p^n`, so
`Q_n(p) = p^{n-1}` and all `n-1` zeros sit at the origin. -/
theorem revPoly_X {n : ℕ} (hn : n ≠ 0) : revPoly (X * (1 : A⟦X⟧)) 1 n = 1 := by
  have hq : ∀ i, (normQPoly (X * (1 : A⟦X⟧)) 1 n).coeff i = if i = n - 1 then (1 : A) else 0 := by
    intro i
    rw [coeff_normQPoly, mul_one, one_pow, one_mul, coeff_X_pow]
    by_cases hi : i < n
    · rw [ite_eq_left hi]
      by_cases hi2 : i = n - 1
      · rw [ite_eq_left (by omega), ite_eq_left hi2]
      · rw [ite_eq_right (by omega), ite_eq_right hi2]
    · rw [ite_eq_right hi, ite_eq_right (by omega)]
  ext j
  rw [revPoly, Polynomial.coeff_reflect, Polynomial.coeff_one]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [Polynomial.revAt_le (Nat.zero_le _), Nat.sub_zero, hq, ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right (by omega)]
    rcases Nat.lt_or_ge (n - 1) j with hlt | hle
    · rw [Polynomial.revAt_eq_self_of_lt hlt, hq, ite_eq_right (by omega)]
    · rw [Polynomial.revAt_le hle, hq, ite_eq_right (by omega)]

/-- The hypothesis bundle of `exact_power_sums` is satisfiable, so it is not a disguised
contradiction that would discharge everything downstream: `h(t) = t` meets every hypothesis,
with all zeros at the origin and both `m_ℓ` and `γ_ℓ` vanishing, so `eq:exact-powers` reads
`0 = 0`. -/
theorem exact_power_sums_nonvacuous :
    ∃ (hQ chiQ chiQinv : ℚ⟦X⟧) (d₁ e : ℚ),
      chiQ * chiQinv = 1 ∧ (X * hQ).subst (X * chiQ) = X ∧ constantCoeff hQ = d₁ ∧
        d₁ * e = 1 ∧
        (∀ n : ℕ, n ≠ 0 → ((revPoly (X * hQ) e n : Polynomial ℚ) : ℚ⟦X⟧)
          = ∏ _i : Fin (n - 1), (1 - C (0 : ℚ) * X)) ∧
        (∀ ℓ, scalarMoment d₁ chiQ ℓ = 0) ∧ ∀ ℓ, scalarCorrection chiQ chiQinv ℓ = 0 := by
  refine ⟨1, 1, 1, 1, 1, by ring, ?_, by simp, by ring, fun n hn => ?_, fun ℓ => ?_, fun ℓ => ?_⟩
  · rw [mul_one]
    exact subst_X (HasSubst.of_constantCoeff_zero' (by simp))
  · rw [revPoly_X hn]
    simp
  · rw [scalarMoment, map_one, one_mul, logOf_one, momentOf]
    simp
  · rw [scalarCorrection, mul_one, mul_one, derivative_X, logOf_one, momentOf]
    simp

end Nonvacuous

/-! ### The weak limit of the empirical zero measures -/

section WeakLimitWiring

open MeasureTheory Filter Topology

/-- The eventual form of `tendsto_normalized_powerSum_of_exact_powers`.  `eq:exact-powers` holds
for `ℓ ≤ n` only, which is enough: the limit is taken along `atTop`, and for each fixed `ℓ` the
identity holds at every large degree. -/
theorem tendsto_normalized_powerSum_of_eventually_exact_powers
    {M : ℕ → ℕ} {ρ : ∀ n, Fin (M n) → ℝ} {mom γ : ℕ → ℝ}
    (hM : Tendsto M atTop atTop) (hM0 : ∀ n, M n ≠ 0) {ℓ : ℕ}
    (hpow : ∀ᶠ n in atTop, ∑ j, ρ n j ^ ℓ = ((M n : ℝ) + 1) * mom ℓ + γ ℓ) :
    Tendsto (fun n => (M n : ℝ)⁻¹ * ∑ j, ρ n j ^ ℓ) atTop (𝓝 (mom ℓ)) := by
  have hinv : Tendsto (fun n => (M n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hM)
  have hbase : Tendsto (fun n => mom ℓ + (M n : ℝ)⁻¹ * (mom ℓ + γ ℓ)) atTop (𝓝 (mom ℓ)) := by
    simpa using tendsto_const_nhds.add (hinv.mul_const (mom ℓ + γ ℓ))
  refine hbase.congr' ?_
  filter_upwards [hpow] with n hn
  have hne : (M n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hM0 n)
  rw [hn]
  field_simp
  ring

/-- `exists_tendsto_empirical_of_exact_powers` with the power-sum identity required only
eventually. -/
theorem exists_tendsto_empirical_of_eventually_exact_powers {M : ℕ → ℕ} {ρ : ∀ n, Fin (M n) → ℝ}
    {mom γ : ℕ → ℝ} {μs : ℕ → ProbabilityMeasure ℝ}
    (hM : Tendsto M atTop atTop) (hM0 : ∀ n, M n ≠ 0)
    (hemp : ∀ n, (μs n : Measure ℝ) = empirical (ρ n))
    (hroot : ∀ n j, ρ n j ∈ Set.Icc (0 : ℝ) 1)
    (hpow : ∀ ℓ, 1 ≤ ℓ → ∀ᶠ n in atTop, ∑ j, ρ n j ^ ℓ = ((M n : ℝ) + 1) * mom ℓ + γ ℓ) :
    ∃ μ : ProbabilityMeasure ℝ, (μ : Measure ℝ) (Set.Icc 0 1)ᶜ = 0 ∧
      Tendsto μs atTop (𝓝 μ) ∧ ∀ ℓ, 1 ≤ ℓ → ∫ p, p ^ ℓ ∂(μ : Measure ℝ) = mom ℓ := by
  have hcompl : ∀ n, (μs n : Measure ℝ) (Set.Icc 0 1)ᶜ = 0 := fun n => by
    rw [hemp n]; exact empirical_compl_eq_zero measurableSet_Icc (hroot n)
  have hzero : Tendsto (fun n => (M n : ℝ)⁻¹ * ∑ _j : Fin (M n), ρ n _j ^ 0) atTop (𝓝 1) := by
    have h : ∀ n, (M n : ℝ)⁻¹ * ∑ _j : Fin (M n), ρ n _j ^ 0 = 1 := fun n => by
      have hn : (M n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hM0 n)
      simp [inv_mul_cancel₀ hn]
    simpa only [h] using tendsto_const_nhds
  obtain ⟨μ, hμ, hlim⟩ := exists_tendsto_empirical_of_tendsto_powerSum hemp hroot fun ℓ => by
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · exact ⟨1, hzero⟩
    · exact ⟨mom ℓ, tendsto_normalized_powerSum_of_eventually_exact_powers hM hM0 (hpow ℓ hℓ)⟩
  refine ⟨μ, hμ, hlim, fun ℓ hℓ => ?_⟩
  have hmom : Tendsto (fun n => ∫ p, p ^ ℓ ∂(μs n : Measure ℝ)) atTop
      (𝓝 (∫ p, p ^ ℓ ∂(μ : Measure ℝ))) :=
    tendsto_integral_of_tendsto zero_le_one hcompl hμ hlim (by fun_prop)
  have hexact : Tendsto (fun n => ∫ p, p ^ ℓ ∂(μs n : Measure ℝ)) atTop (𝓝 (mom ℓ)) := by
    simp_rw [hemp, integral_pow_empirical]
    exact tendsto_normalized_powerSum_of_eventually_exact_powers hM hM0 (hpow ℓ hℓ)
  exact tendsto_nhds_unique hmom hexact

/-- **`thm:power-sums`, convergence half.**  The empirical measures of the zeros of the `Q_n`
converge weakly to a probability measure `μ_f` on `[0,1]` whose `ℓ`-th moment is `m_ℓ`.

The family is indexed by `k`, at the paper's degree `k + 2`, so that `Q_{k+2}` carries `k + 1`
zeros and the degree tends to infinity.  `hroot` — every zero lies in `[0,1]` — and `hfac`,
`eq:Rn`'s factorization of the reversed polynomial over those zeros, are carried here as
explicit hypotheses so that they are visible in the type.  Both are supplied, not assumed, by
`PowerSumsUnconditional.exists_tendsto_empirical_of_symbol`: `SturmPencil` derives the root
localization from the T-system, and the factorization follows from monicity and the root count.
The paper quotes `hroot` from Brändén and Leite; this development does not. -/
theorem exists_tendsto_empirical_of_reversed {hQ chiQ chiQinv : ℝ⟦X⟧} {d₁ e : ℝ}
    (hcv : chiQ * chiQinv = 1) (hchi2 : (X * hQ).subst (X * chiQ) = X)
    (hd₁ : constantCoeff hQ = d₁) (he : d₁ * e = 1)
    (ρ : ∀ k : ℕ, Fin (k + 2 - 1) → ℝ)
    (hfac : ∀ k : ℕ, ((revPoly (X * hQ) e (k + 2) : Polynomial ℝ) : ℝ⟦X⟧)
      = ∏ i, (1 - C (ρ k i) * X))
    (hroot : ∀ k i, ρ k i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (μs : ℕ → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ),
      (∀ k, (μs k : Measure ℝ) = empirical (ρ k)) ∧
        (μ : Measure ℝ) (Set.Icc 0 1)ᶜ = 0 ∧
        Tendsto μs atTop (𝓝 μ) ∧
        ∀ ℓ, 1 ≤ ℓ → ∫ p, p ^ ℓ ∂(μ : Measure ℝ) = scalarMoment d₁ chiQ ℓ := by
  have hprob : ∀ k : ℕ, IsProbabilityMeasure (empirical (ρ k)) := fun k =>
    isProbabilityMeasure_empirical (by omega) _
  have hM : Tendsto (fun k : ℕ => k + 2 - 1) atTop atTop := by
    simpa only [show (fun k : ℕ => k + 2 - 1) = fun k => k + 1 from funext fun k => by omega]
      using tendsto_add_atTop_nat 1
  have hpow : ∀ ℓ, 1 ≤ ℓ → ∀ᶠ k in atTop, ∑ j, ρ k j ^ ℓ
      = (((k + 2 - 1 : ℕ) : ℝ) + 1) * scalarMoment d₁ chiQ ℓ
        + scalarCorrection chiQ chiQinv ℓ := by
    intro ℓ hℓ
    refine Filter.eventually_atTop.mpr ⟨ℓ, fun k hk => ?_⟩
    rw [exact_power_sums hcv hchi2 hd₁ he (n := k + 2) (by omega) (ρ k) (hfac k)
      (by omega) (by omega)]
    push_cast
    ring
  obtain ⟨μ, hμ, hlim, hmom⟩ :=
    exists_tendsto_empirical_of_eventually_exact_powers
      (M := fun k => k + 2 - 1) (ρ := ρ) (mom := scalarMoment d₁ chiQ)
      (γ := scalarCorrection chiQ chiQinv) (μs := fun k => ⟨_, hprob k⟩)
      hM (fun k => by omega) (fun _ => rfl) hroot hpow
  exact ⟨fun k => ⟨_, hprob k⟩, μ, fun _ => rfl, hμ, hlim, hmom⟩

end WeakLimitWiring

end EdreiRecon
