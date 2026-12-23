import Shields.Analysis.Complex.MorseLemma
import Shields.Analysis.Complex.CircleIntegralLevel
import NewtonBoundary.Profile
import NewtonBoundary.RepeatedFactor
import NewtonBoundary.LaguerrePolya
import NewtonBoundary.RoucheAnalytic

/-!
# The coalescence profile for a general configuration

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, §3 «Finite Newton-face classification of
local profiles» (`sec:profiles`), `def:coalescence-profile` (`eq:Es`) and the reachable clauses of
`thm:coalescence`.

The analytic Morse lemma used at a two-fold collision — `exists_quadratic_factor`,
`exists_morse_square`, `exists_morse_inverse` — is `Shields.Analysis.Complex.MorseLemma`, shared
across the papers in this repository, and is re-exported below.

What is proved here:

* **`def:coalescence-profile`** — `Ecal` is `eq:Es` for a configuration `s : Fin m → ℂ` over the
  circle `|z| = R`, with `EnclosesZeros` the hypothesis "`Γ` encloses all zeros of `P_s + u`".
  `Ecal_indep_of_radius` is `lem:appNF-collision` for a general configuration: two admissible
  radii give the same value, collisions included, by Cauchy--Goursat on the annulus.
  `Ecal_eq_residue_sum` evaluates it at distinct roots through `Residue`'s Lagrange
  partial-fraction lemma, and `Ecal_two_centred` checks the definition against `Residue.Ecal2`,
  the independently developed `m = 2` case.
* **Complete coalescence** — `Ecal_zero_config`: at `s = 0` the profile is the Mittag-Leffler
  series `mlSeries m` of `eq:repeated-exterior`, hence `Phi_of_zero_config`, the last clause
  `Φ_0 = Φ_m` of `thm:coalescence`.  The evaluation is the exact geometric remainder of
  `1/(z^m+u)` integrated term by term against `two_pi_I_inv_circleIntegral_exp_div_pow`, Cauchy's
  formula at a pole of order `n+1`, with the tail bounded by `(‖u‖/R^m)^Q`.
* **The two-fold collision** — `exists_morse_coalescence` puts the Morse coordinate at a double
  root of `P_s`, so `morse_pair_roots` makes the two colliding zeros of `P_s + u` exactly `ψ(w)`
  and `ψ(−w)` at `u = −κw²` rather than `τ ± √(−u/κ) + O(u)`, and `morse_pair_ne` keeps them
  distinct off `w = 0`.  `morse_residue_pair_removable` is the payoff: each residue in
  `Ecal_eq_residue_sum` blows up like `1/w` as the pair collides, and their sum agrees off
  `w = 0` with a function analytic at `w = 0`.
* **`ℰ_s(0) > 0`** — `Ecal_zero_pos_of_real`, for every `m` and every real configuration with
  distinct nodes.  The paper's route is Hermite--Genocchi, which Mathlib does not have; here
  `D_S(t) = Σ_a e^{at}/∏_{b≠a}(a−b)` is shown to satisfy `D_{S ∪ {c}}' = c·D_{S ∪ {c}} + D_S`
  with `D_S(0) = 0` for `#S ≥ 2`, and positivity follows by induction on `#S` from
  `(e^{-ct} D_{S ∪ {c}})' = e^{-ct} D_S > 0`.  `Ecal_zero_eq_ddExp` identifies `ℰ_s(0)` with the
  divided difference at `t = 1`.
* **The Laguerre--Pólya clause with its zero location, conditionally** —
  `isLaguerrePolyaLimit_of_realRooted_approximants` gives membership in the class from
  real-rootedness of the approximants, and
  `isLaguerrePolyaLimit_and_zeros_pos_of_posRooted_approximants` gives membership *together with*
  positivity of every zero of the limit, from positivity of the approximants' roots and
  `Φ_s(0) ≠ 0`.

## Scope

`thm:coalescence` is **not** proved.  Missing:

* **`eq:coalescence-asymptotic` itself.**  The asymptotic
  `B_N^{(N)}(p_N(λ)) = N^{m-1}x_*^{-N}K^{-1}[ℰ_s(λ/K) + O(N^{-1})]` needs the coefficient
  asymptotics of `prop:app-Newton-expansion` — the contour deformation onto the scaled
  neighborhood and the uniform `O(N^{-1})` control of `eq:coalescence-remainder`.  Nothing here
  touches `B_N^{(N)}`, `f_N`, or the substitution `t = x_*(1 - z/N)`.
* **Real-rootedness and the location of the approximants' roots.**  `thm:first-staircase` of
  `Shields2026Classification` — the zeros of `B_N^{(N)}` lie in `(0,1)` — is quoted as the
  hypotheses `hreal` and `hpos`, never asserted.  Consequently the clause "`Φ_s` is
  Laguerre--Pólya and its zeros are positive" is conditional here, not proved, in both halves.
  What is proved is the implication from the quoted hypothesis, positivity included.
* **`ℰ_s(0) > 0` at repeated real nodes.**  `Ecal_zero_pos_of_real` assumes the nodes distinct;
  the confluent case (Schoenberg--Edrei multisets carrying multiplicity, which the paper's proof
  permits) is covered only at complete coalescence, where `Ecal_zero_config` gives
  `1/(m-1)! > 0`.
* **`cor:two-factor-crossover`** is `Coalescence` and `Residue`, not this module.

Sorry-free.
-/

namespace NewtonBoundary

open scoped Real BigOperators Nat
open Complex Metric Set Filter Topology Polynomial

/-! ## The profile `eq:Es` -/

/-- `P_s(z) = ∏_ν (z − s_ν)` of `def:coalescence-profile`. -/
noncomputable def coalPoly {m : ℕ} (s : Fin m → ℂ) (z : ℂ) : ℂ := ∏ ν, (z - s ν)

/-- The coalescence profile `eq:Es`,
`ℰ_s(u) = (2πi)⁻¹ ∮_{|z|=R} e^z / (P_s(z) + u) dz`. -/
noncomputable def Ecal {m : ℕ} (s : Fin m → ℂ) (u : ℂ) (R : ℝ) : ℂ :=
  (2 * π * I : ℂ)⁻¹ * ∮ z in C(0, R), Complex.exp z / (coalPoly s z + u)

/-- The hypothesis "`Γ` encloses all zeros of `P_s + u`" of `def:coalescence-profile`, for the
circle `Γ = C(0, R)`. -/
def EnclosesZeros {m : ℕ} (s : Fin m → ℂ) (u : ℂ) (R : ℝ) : Prop :=
  0 < R ∧ ∀ z : ℂ, coalPoly s z + u = 0 → ‖z‖ < R

theorem eval_nodal_eq_coalPoly {m : ℕ} (v : Fin m → ℂ) (z : ℂ) :
    (Lagrange.nodal Finset.univ v).eval z = coalPoly v z := by
  rw [Lagrange.eval_nodal]; rfl

theorem coalPoly_eq_eval_nodal {m : ℕ} (v : Fin m → ℂ) :
    coalPoly v = fun z => (Lagrange.nodal Finset.univ v).eval z :=
  funext fun z => (eval_nodal_eq_coalPoly v z).symm

theorem differentiable_coalPoly {m : ℕ} (s : Fin m → ℂ) : Differentiable ℂ (coalPoly s) := by
  rw [coalPoly_eq_eval_nodal]; exact (Lagrange.nodal Finset.univ s).differentiable

theorem continuous_coalPoly {m : ℕ} (s : Fin m → ℂ) : Continuous (coalPoly s) :=
  (differentiable_coalPoly s).continuous

namespace EnclosesZeros

variable {m : ℕ} {s : Fin m → ℂ} {u : ℂ} {R : ℝ}

theorem pos (h : EnclosesZeros s u R) : 0 < R := h.1

/-- Off the open disc the denominator of `eq:Es` does not vanish. -/
theorem denom_ne_zero (h : EnclosesZeros s u R) {z : ℂ} (hz : R ≤ ‖z‖) :
    coalPoly s z + u ≠ 0 := fun hzero => absurd (h.2 z hzero) (not_lt.mpr hz)

theorem continuousOn_integrand (h : EnclosesZeros s u R) {A : Set ℂ}
    (hA : ∀ z ∈ A, R ≤ ‖z‖) :
    ContinuousOn (fun z : ℂ => Complex.exp z / (coalPoly s z + u)) A :=
  Complex.continuous_exp.continuousOn.div
    (((continuous_coalPoly s).add continuous_const).continuousOn)
    fun z hz => h.denom_ne_zero (hA z hz)

theorem circleIntegrable (h : EnclosesZeros s u R) :
    CircleIntegrable (fun z : ℂ => Complex.exp z / (coalPoly s z + u)) 0 R :=
  ContinuousOn.circleIntegrable h.pos.le
    (h.continuousOn_integrand fun z hz => by
      rw [mem_sphere, dist_zero_right] at hz; exact hz.ge)

end EnclosesZeros

/-! ### Independence of the admissible radius

`lem:appNF-collision` for a general configuration: any two circles enclosing every zero of
`P_s + u` give the same value in `eq:Es`, collisions included. -/

private theorem Ecal_indep_of_radius_aux {m : ℕ} {s : Fin m → ℂ} {u : ℂ} {R₁ R₂ : ℝ}
    (h₁ : EnclosesZeros s u R₁) (_h₂ : EnclosesZeros s u R₂) (hle : R₁ ≤ R₂) :
    Ecal s u R₁ = Ecal s u R₂ := by
  have hout : ∀ z : ℂ, z ∈ closedBall (0 : ℂ) R₂ \ ball (0 : ℂ) R₁ → R₁ ≤ ‖z‖ := by
    intro z hz
    have := hz.2
    rw [mem_ball, dist_zero_right, not_lt] at this
    exact this
  have hcong : (∮ z in C(0, R₂), Complex.exp z / (coalPoly s z + u))
      = ∮ z in C(0, R₁), Complex.exp z / (coalPoly s z + u) :=
    circleIntegral_eq_of_differentiable_on_annulus_off_countable h₁.pos hle countable_empty
      (h₁.continuousOn_integrand hout) fun z hz => by
        refine Complex.differentiable_exp.differentiableAt.div
          (((differentiable_coalPoly s).add_const u) z) ?_
        refine h₁.denom_ne_zero ?_
        have := hz.1.2
        rw [mem_closedBall, dist_zero_right, not_le] at this
        exact this.le
  rw [Ecal, Ecal, hcong]

/-- **`lem:appNF-collision` for a general configuration.**  `eq:Es` does not depend on which
admissible circle is used: two radii both enclosing every zero of `P_s + u` give the same
value. -/
theorem Ecal_indep_of_radius {m : ℕ} {s : Fin m → ℂ} {u : ℂ} {R₁ R₂ : ℝ}
    (h₁ : EnclosesZeros s u R₁) (h₂ : EnclosesZeros s u R₂) :
    Ecal s u R₁ = Ecal s u R₂ := by
  rcases le_total R₁ R₂ with hle | hle
  · exact Ecal_indep_of_radius_aux h₁ h₂ hle
  · exact (Ecal_indep_of_radius_aux h₂ h₁ hle).symm

/-! ### The residue evaluation at distinct roots

`eq:appNF-residue-sum` at `k = 1` for the shifted polynomial `P_s + u`: when its roots are
distinct, `eq:Es` is the sum of residues.  The contour evaluation is `Residue`'s, reused rather
than re-derived. -/

/-- **`eq:Es` at distinct roots.**  If `P_s + u = ∏_ν (z − v_ν)` with the `v_ν` distinct and all
inside the circle, then `ℰ_s(u) = Σ_ν e^{v_ν} / ∏_{μ≠ν}(v_ν − v_μ)`. -/
theorem Ecal_eq_residue_sum {m : ℕ} (hm : 0 < m) {s : Fin m → ℂ} {u : ℂ} {v : Fin m → ℂ}
    (hv : Function.Injective v) (hfac : ∀ z : ℂ, coalPoly s z + u = coalPoly v z)
    {R : ℝ} (hR0 : 0 < R) (hR : ∀ ν, ‖v ν‖ < R) :
    Ecal s u R = ∑ ν, Complex.exp (v ν) / ∏ μ ∈ Finset.univ.erase ν, (v ν - v μ) := by
  have hdeg : (1 : ℂ[X]).degree < ((Finset.univ : Finset (Fin m)).card : WithBot ℕ) := by
    rw [Polynomial.degree_one, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hm
  have hkey := residue_sum_of_distinct_roots (s := (Finset.univ : Finset (Fin m)))
    (v := v) hv.injOn hdeg hR0 (fun i _ => hR i)
  simp only [Polynomial.eval_one, mul_one, eval_nodal_eq_coalPoly] at hkey
  rw [Ecal, show (fun z : ℂ => Complex.exp z / (coalPoly s z + u))
      = fun z : ℂ => Complex.exp z / coalPoly v z from funext fun z => by rw [hfac z]]
  rw [hkey]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ i), Lagrange.eval_nodal]

/-! ### Consistency with the two-factor case

`Residue.Ecal2` is `eq:Es` for the centered configuration `s = (−σ, σ)`.  The general definition
specializes to it on the nose. -/

/-- `eq:Es` at `m = 2` for the centered configuration is `Residue.Ecal2`.  This is the check that
`Ecal` is the right general definition rather than a lookalike. -/
theorem Ecal_two_centred (σ u : ℂ) (R : ℝ) : Ecal ![-σ, σ] u R = Ecal2 σ u R := by
  simp [Ecal, Ecal2, coalPoly, Fin.prod_univ_two, sub_neg_eq_add]

/-! ## Complete coalescence

At `s = 0` the polynomial is `z^m` and `eq:Es` becomes the transverse-face integral of
`eq:repeated-exterior`.  The evaluation is Cauchy's formula at a pole of order `m(q+1)`, summed
against the geometric expansion of `1/(z^m+u)`. -/

theorem circleIntegrable_exp_div_pow {R : ℝ} (hR : 0 < R) (n : ℕ) :
    CircleIntegrable (fun z : ℂ => Complex.exp z / z ^ n) 0 R := by
  refine ContinuousOn.circleIntegrable hR.le
    (Complex.continuous_exp.continuousOn.div (continuousOn_pow n) fun z hz => ?_)
  rw [mem_sphere, dist_zero_right] at hz
  exact pow_ne_zero n (by rw [← norm_ne_zero_iff, hz]; exact hR.ne')

/-- **Cauchy's formula at a pole of order `n+1`.**  `(2πi)⁻¹ ∮ e^z z^{-(n+1)} dz = 1/n!`, the
value that turns the geometric expansion of `1/(z^m+u)` into the Mittag-Leffler series of
`eq:repeated-exterior`. -/
theorem two_pi_I_inv_circleIntegral_exp_div_pow {R : ℝ} (hR : 0 < R) (n : ℕ) :
    (2 * π * I : ℂ)⁻¹ * (∮ z in C(0, R), Complex.exp z / z ^ (n + 1)) = 1 / (n ! : ℂ) := by
  induction n with
  | zero =>
    have h := two_pi_I_inv_circleIntegral_div_sub (f := Complex.exp) (a := 0) (R := R)
      Complex.differentiable_exp.differentiableOn (by simpa using hR)
    simpa using h
  | succ n ih =>
    -- `d/dz (e^z z^{-(n+1)}) = e^z z^{-(n+1)} − (n+1) e^z z^{-(n+2)}` integrates to zero
    have hd : ∀ z : ℂ, z ≠ 0 → HasDerivAt (fun w : ℂ => Complex.exp w / w ^ (n + 1))
        (Complex.exp z / z ^ (n + 1) - ((n : ℂ) + 1) * (Complex.exp z / z ^ (n + 2))) z := by
      intro z hz
      have h := (Complex.hasDerivAt_exp z).div (hasDerivAt_pow (n + 1) z) (pow_ne_zero _ hz)
      refine h.congr_deriv ?_
      push_cast
      field_simp
      ring
    have hsphere : ∀ z ∈ sphere (0 : ℂ) R, z ≠ 0 := by
      intro z hz
      rw [mem_sphere, dist_zero_right] at hz
      rw [← norm_ne_zero_iff, hz]; exact hR.ne'
    have hzero : (∮ z in C(0, R), (Complex.exp z / z ^ (n + 1)
        - ((n : ℂ) + 1) * (Complex.exp z / z ^ (n + 2)))) = 0 :=
      circleIntegral.integral_eq_zero_of_hasDerivWithinAt hR.le fun z hz =>
        (hd z (hsphere z hz)).hasDerivWithinAt
    have hint1 := circleIntegrable_exp_div_pow hR (n + 1)
    have hint2 : CircleIntegrable
        (fun z : ℂ => ((n : ℂ) + 1) * (Complex.exp z / z ^ (n + 2))) 0 R :=
      (circleIntegrable_exp_div_pow hR (n + 2)).const_fun_smul
    rw [circleIntegral.integral_sub hint1 hint2, circleIntegral.integral_const_mul,
      sub_eq_zero] at hzero
    rw [hzero] at ih
    have hne : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    have hnf : ((n ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hfac : (((n + 1)! : ℕ) : ℂ) = ((n : ℂ) + 1) * ((n ! : ℕ) : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [show n + 1 + 1 = n + 2 from rfl, hfac, eq_div_iff (mul_ne_zero hne hnf)]
    calc (2 * π * I : ℂ)⁻¹ * (∮ z in C(0, R), Complex.exp z / z ^ (n + 2))
          * (((n : ℂ) + 1) * ((n ! : ℕ) : ℂ))
        = ((2 * π * I : ℂ)⁻¹ * (((n : ℂ) + 1) *
            (∮ z in C(0, R), Complex.exp z / z ^ (n + 2)))) * ((n ! : ℕ) : ℂ) := by ring
      _ = (1 / ((n ! : ℕ) : ℂ)) * ((n ! : ℕ) : ℂ) := by rw [ih]
      _ = 1 := by field_simp

theorem coalPoly_zero_config {m : ℕ} (z : ℂ) : coalPoly (fun _ : Fin m => (0 : ℂ)) z = z ^ m := by
  simp [coalPoly]

/-- The exact geometric remainder behind the expansion of `1/(P + u)`: no limit is taken, the
identity holds for every `Q`. -/
private theorem geom_remainder {a u : ℂ} (ha : a ≠ 0) (hau : a + u ≠ 0) (Q : ℕ) :
    1 / (a + u) = (∑ q ∈ Finset.range Q, (-u) ^ q / a ^ (q + 1))
      + (-u) ^ Q / (a ^ Q * (a + u)) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Finset.sum_range_succ, ih]
    have haQ : a ^ Q ≠ 0 := pow_ne_zero _ ha
    field_simp
    ring

section CompleteCoalescence

variable {m : ℕ} {u : ℂ} {R : ℝ}

private theorem sphere_ne_zero (hR : 0 < R) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) R) : z ≠ 0 := by
  rw [mem_sphere, dist_zero_right] at hz
  rw [← norm_ne_zero_iff, hz]; exact hR.ne'

private theorem norm_zpow_add_ge {z : ℂ} (hz : z ∈ sphere (0 : ℂ) R) :
    R ^ m - ‖u‖ ≤ ‖z ^ m + u‖ := by
  rw [mem_sphere, dist_zero_right] at hz
  have h : ‖z ^ m‖ = R ^ m := by rw [norm_pow, hz]
  have := norm_sub_norm_le (z ^ m) (-u)
  rw [sub_neg_eq_add, norm_neg, h] at this
  exact this

private theorem denom_ne_zero_of_norm_lt (hu : ‖u‖ < R ^ m) {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) R) : z ^ m + u ≠ 0 := by
  intro h
  have := norm_zpow_add_ge (m := m) (u := u) hz
  rw [h, norm_zero] at this
  linarith

/-- The exact geometric split of the integrand of `eq:Es` at `s = 0`, valid pointwise off the
poles for every truncation order `Q`. -/
private theorem exp_div_geom_split {Q : ℕ} {z : ℂ} (hz : z ≠ 0) (hden : z ^ m + u ≠ 0) :
    Complex.exp z / (z ^ m + u)
      = (∑ q ∈ Finset.range Q, (-u) ^ q * (Complex.exp z / z ^ (m * q + m)))
        + (-u) ^ Q * Complex.exp z / (z ^ (m * Q) * (z ^ m + u)) := by
  have hzm : z ^ m ≠ 0 := pow_ne_zero _ hz
  have hpow : ∀ q : ℕ, z ^ (m * q + m) = (z ^ m) ^ (q + 1) := fun q => by
    rw [← pow_mul, Nat.mul_succ]
  rw [show Complex.exp z / (z ^ m + u) = Complex.exp z * (1 / (z ^ m + u)) by ring,
    geom_remainder hzm hden Q, mul_add, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun q _ => by rw [hpow q]; ring
  · rw [pow_mul]; ring

/-- The partial sums of the Mittag-Leffler series approximate `eq:Es` at `s = 0` with a
geometrically small error.  The estimate is the exact remainder of `geom_remainder`, integrated. -/
private theorem norm_Ecal_zero_config_sub_partial (hm : 0 < m) (hR : 0 < R) (hu : ‖u‖ < R ^ m)
    (Q : ℕ) :
    ‖Ecal (fun _ : Fin m => (0 : ℂ)) u R
        - ∑ q ∈ Finset.range Q, (-u) ^ q / (((m * q + m - 1)! : ℕ) : ℂ)‖
      ≤ R * (Real.exp R / (R ^ m - ‖u‖)) * (‖u‖ / R ^ m) ^ Q := by
  have hRm : (0 : ℝ) < R ^ m := lt_of_le_of_lt (norm_nonneg u) hu
  have hpos : (0 : ℝ) < R ^ m - ‖u‖ := by linarith
  -- the pointwise geometric split on the contour
  have hpt : EqOn (fun z : ℂ => Complex.exp z / (coalPoly (fun _ : Fin m => (0 : ℂ)) z + u))
      (fun z : ℂ => (∑ q ∈ Finset.range Q, (-u) ^ q * (Complex.exp z / z ^ (m * q + m)))
        + (-u) ^ Q * Complex.exp z / (z ^ (m * Q) * (z ^ m + u))) (sphere (0 : ℂ) R) := by
    intro z hz
    have hz0 : z ≠ 0 := sphere_ne_zero hR hz
    have hden : z ^ m + u ≠ 0 := denom_ne_zero_of_norm_lt hu hz
    change Complex.exp z / (coalPoly (fun _ : Fin m => (0 : ℂ)) z + u) = _
    rw [coalPoly_zero_config]
    exact exp_div_geom_split hz0 hden
  -- integrability of the three pieces
  have hint_g : ∀ q ∈ Finset.range Q,
      CircleIntegrable (fun z : ℂ => (-u) ^ q * (Complex.exp z / z ^ (m * q + m))) 0 R :=
    fun q _ => (circleIntegrable_exp_div_pow hR (m * q + m)).const_fun_smul
  have hint_r : CircleIntegrable
      (fun z : ℂ => (-u) ^ Q * Complex.exp z / (z ^ (m * Q) * (z ^ m + u))) 0 R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => ?_
    exact mul_ne_zero (pow_ne_zero _ (sphere_ne_zero hR hz)) (denom_ne_zero_of_norm_lt hu hz)
  have hint_sum : CircleIntegrable
      (fun z : ℂ => ∑ q ∈ Finset.range Q, (-u) ^ q * (Complex.exp z / z ^ (m * q + m))) 0 R :=
    CircleIntegrable.fun_sum _ hint_g
  -- integrate the split
  have hsplit : Ecal (fun _ : Fin m => (0 : ℂ)) u R
      = (∑ q ∈ Finset.range Q, (-u) ^ q / (((m * q + m - 1)! : ℕ) : ℂ))
        + (2 * π * I : ℂ)⁻¹ *
            ∮ z in C(0, R), (-u) ^ Q * Complex.exp z / (z ^ (m * Q) * (z ^ m + u)) := by
    rw [Ecal, circleIntegral.integral_congr hR.le hpt,
      circleIntegral.integral_add hint_sum hint_r, mul_add,
      circleIntegral.integral_fun_sum hint_g, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun q _ => ?_) rfl
    have hq : (m * q + m - 1) + 1 = m * q + m := by omega
    have hcauchy := two_pi_I_inv_circleIntegral_exp_div_pow (R := R) hR (m * q + m - 1)
    rw [hq] at hcauchy
    rw [circleIntegral.integral_const_mul, ← mul_assoc, mul_comm ((2 * π * I : ℂ)⁻¹),
      mul_assoc, hcauchy]
    ring
  -- the remainder estimate
  have hbound : ∀ z ∈ sphere (0 : ℂ) R,
      ‖(-u) ^ Q * Complex.exp z / (z ^ (m * Q) * (z ^ m + u))‖
        ≤ Real.exp R / (R ^ m - ‖u‖) * (‖u‖ / R ^ m) ^ Q := by
    intro z hz
    have hzn : ‖z‖ = R := by rw [mem_sphere, dist_zero_right] at hz; exact hz
    have hexp : ‖Complex.exp z‖ ≤ Real.exp R := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans hzn.le)
    have hlow : R ^ m - ‖u‖ ≤ ‖z ^ m + u‖ := norm_zpow_add_ge hz
    have hnum : ‖(-u) ^ Q * Complex.exp z‖ ≤ ‖u‖ ^ Q * Real.exp R := by
      rw [norm_mul, norm_pow, norm_neg]
      exact mul_le_mul_of_nonneg_left hexp (by positivity)
    have hdenn : (R ^ m) ^ Q * (R ^ m - ‖u‖) ≤ ‖z ^ (m * Q) * (z ^ m + u)‖ := by
      rw [norm_mul, norm_pow, hzn, pow_mul]
      exact mul_le_mul_of_nonneg_left hlow (by positivity)
    have hkey : ‖(-u) ^ Q * Complex.exp z / (z ^ (m * Q) * (z ^ m + u))‖
        ≤ (‖u‖ ^ Q * Real.exp R) / ((R ^ m) ^ Q * (R ^ m - ‖u‖)) := by
      rw [norm_div]
      exact div_le_div₀ (by positivity) hnum (by positivity) hdenn
    refine hkey.trans (le_of_eq ?_)
    rw [div_pow]
    field_simp
  have hnorm : ‖(2 * π * I : ℂ)⁻¹ *
      ∮ z in C(0, R), (-u) ^ Q * Complex.exp z / (z ^ (m * Q) * (z ^ m + u))‖
      ≤ R * (Real.exp R / (R ^ m - ‖u‖) * (‖u‖ / R ^ m) ^ Q) := by
    have := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
      (f := fun z : ℂ => (-u) ^ Q * Complex.exp z / (z ^ (m * Q) * (z ^ m + u)))
      (c := (0 : ℂ)) hR.le hbound
    simpa only [smul_eq_mul] using this
  rw [hsplit, add_sub_cancel_left]
  refine hnorm.trans (le_of_eq (by ring))

/-- **`thm:coalescence` at complete coalescence.**  For the all-zero configuration `P_s = z^m`,
`eq:Es` is the Mittag-Leffler series of `eq:repeated-exterior`. -/
theorem Ecal_zero_config (hm : 0 < m) (hR : 0 < R) (hu : ‖u‖ < R ^ m) :
    Ecal (fun _ : Fin m => (0 : ℂ)) u R = mlSeries m u := by
  have hRm : (0 : ℝ) < R ^ m := lt_of_le_of_lt (norm_nonneg u) hu
  have hratio : ‖u‖ / R ^ m < 1 := (div_lt_one hRm).mpr hu
  have hgeom : Tendsto (fun Q : ℕ => R * (Real.exp R / (R ^ m - ‖u‖)) * (‖u‖ / R ^ m) ^ Q)
      atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio
    simpa using this.const_mul (R * (Real.exp R / (R ^ m - ‖u‖)))
  have hdiff : Tendsto (fun Q : ℕ => Ecal (fun _ : Fin m => (0 : ℂ)) u R
      - ∑ q ∈ Finset.range Q, (-u) ^ q / (((m * q + m - 1)! : ℕ) : ℂ)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun Q => norm_Ecal_zero_config_sub_partial hm hR hu Q) hgeom
  have hpartial : Tendsto (fun Q : ℕ =>
      ∑ q ∈ Finset.range Q, (-u) ^ q / (((m * q + m - 1)! : ℕ) : ℂ)) atTop
      (𝓝 (Ecal (fun _ : Fin m => (0 : ℂ)) u R)) := by
    have h : Tendsto (fun Q : ℕ => Ecal (fun _ : Fin m => (0 : ℂ)) u R
        - (Ecal (fun _ : Fin m => (0 : ℂ)) u R
          - ∑ q ∈ Finset.range Q, (-u) ^ q / (((m * q + m - 1)! : ℕ) : ℂ))) atTop
        (𝓝 (Ecal (fun _ : Fin m => (0 : ℂ)) u R - 0)) := tendsto_const_nhds.sub hdiff
    simpa using h
  have hml : Tendsto (fun Q : ℕ =>
      ∑ q ∈ Finset.range Q, (-u) ^ q / (((m * q + m - 1)! : ℕ) : ℂ)) atTop (𝓝 (mlSeries m u)) :=
    (summable_phiSeries hm u).hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique hpartial hml

/-- **The last clause of `thm:coalescence`: `Φ_0 = Φ_m`.**  Normalizing `eq:Es` at `u = 0` for the
completely coalesced configuration gives the transverse-face profile `Φ_m` of `eq:Phi-m`. -/
theorem Phi_of_zero_config (hm : 0 < m) (hR : 0 < R) (hu : ‖u‖ < R ^ m) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    Ecal (fun _ : Fin m => (0 : ℂ)) u R / Ecal (fun _ : Fin m => (0 : ℂ)) 0 R₀ = Phi m u := by
  have h0 : Ecal (fun _ : Fin m => (0 : ℂ)) 0 R₀ = mlSeries m 0 :=
    Ecal_zero_config hm hR₀ (by simpa using pow_pos hR₀ m)
  rw [Ecal_zero_config hm hR hu, h0, mlSeries_zero, Phi_eq_mlSeries, div_div_eq_mul_div, div_one,
    mul_comm]

end CompleteCoalescence

/-! ## Holomorphy of the profile in the level

`thm:coalescence` treats `ℰ_s(λ)` as an entire function of the profile variable, and the
appendix asks the same of `𝒥_k`: the profile integral must be holomorphic in the parameter.
For `eq:Es` that is a statement about a **resolvent**, since the level enters only through
`1/(P_s(z) + u)`, and `Shields.Analysis.Complex.CircleIntegralLevel` proves it with no
differentiation under the integral sign — the difference quotient of a resolvent is itself a
contour integral, and the contour is compact.

Only continuity of `P_s` on the contour is used, so nothing here asks the roots to be distinct;
the statement holds across a collision, which is exactly where following the roots individually
fails. -/

/-- The level derivative of `eq:Es`: differentiating `ℰ_s` in `u` replaces the resolvent by its
square, with the sign the chain rule contributes through `u ↦ -u`. -/
theorem hasDerivAt_Ecal_level {m : ℕ} {s : Fin m → ℂ} {u₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hne : ∀ z ∈ sphere (0 : ℂ) R, coalPoly s z + u₀ ≠ 0) :
    HasDerivAt (fun u => Ecal s u R)
      (-((2 * π * I : ℂ)⁻¹ * ∮ z in C((0 : ℂ), R), Complex.exp z * ((coalPoly s z + u₀) ^ 2)⁻¹))
      u₀ := by
  have hne' : ∀ z ∈ sphere (0 : ℂ) R, coalPoly s z - (-u₀) ≠ 0 := by
    intro z hz
    simpa [sub_neg_eq_add] using hne z hz
  have hbase := Shields.hasDerivAt_circleIntegral_inv_sub hR (coalPoly s) Complex.exp
    ((differentiable_coalPoly s).continuous.continuousOn) Complex.continuous_exp.continuousOn hne'
  have hneg : HasDerivAt (fun u : ℂ => -u) (-1) u₀ := by
    simpa using (hasDerivAt_id u₀).const_mul (-1 : ℂ)
  have hcomp := hbase.comp u₀ hneg
  simp only [Function.comp_def] at hcomp
  have hval : (∮ t in C((0 : ℂ), R), Complex.exp t * ((coalPoly s t - -u₀) ^ 2)⁻¹)
      = ∮ t in C((0 : ℂ), R), Complex.exp t * ((coalPoly s t + u₀) ^ 2)⁻¹ := by
    refine circleIntegral.integral_congr hR.le fun z _ => ?_
    rw [sub_neg_eq_add]
  rw [hval] at hcomp
  have heq : (fun u : ℂ => Ecal s u R)
      = fun u : ℂ => (2 * π * I : ℂ)⁻¹ *
          ∮ t in C((0 : ℂ), R), Complex.exp t * (coalPoly s t - -u)⁻¹ := by
    funext u
    rw [Ecal]
    refine congrArg _ (circleIntegral.integral_congr hR.le fun z _ => ?_)
    rw [div_eq_mul_inv, sub_neg_eq_add]
  rw [heq]
  have hfin := hcomp.const_mul ((2 * π * I : ℂ)⁻¹)
  exact hfin.congr_deriv (by ring)

/-- **`def:coalescence-profile` is holomorphic in the level.**  `ℰ_s(·)` is complex
differentiable at every level whose shifted polynomial has no zero on the contour — in
particular at every level the contour encloses, by `EnclosesZeros`. -/
theorem differentiableAt_Ecal_level {m : ℕ} {s : Fin m → ℂ} {u₀ : ℂ} {R : ℝ}
    (h : EnclosesZeros s u₀ R) : DifferentiableAt ℂ (fun u => Ecal s u R) u₀ := by
  refine (hasDerivAt_Ecal_level h.1 fun z hz => ?_).differentiableAt
  intro hzero
  have := h.2 z hzero
  rw [mem_sphere_zero_iff_norm] at hz
  rw [hz] at this
  exact lt_irrefl R this

/-! ## The analytic Morse lemma at a quadratic critical point

The normal form lives in `Shields.Analysis.Complex.MorseLemma`, shared across the papers in this
repository and written in the form a Mathlib pull request would take.  It is re-exported here so
that every reference below resolves unqualified.  There the level value is called `c`; `m` is the
configuration size in this module. -/

section Morse

variable {f : ℂ → ℂ} {τ c : ℂ}

export Shields (exists_quadratic_factor exists_morse_square exists_morse_inverse)

-- [NEW] `exists_linear_factor` of `Confluence.lean` needs `deriv F 0 ≠ 0`, which pins the order
-- at exactly one.  Removability only needs order at least one, and `dslope` supplies the factor
-- with no hypothesis beyond `F 0 = 0` — and on all of `ℂ`, not just near `0`.
/-- **Order-at-least-one factorization.**  An analytic `F` with `F 0 = 0` factors as
`F w = w · G w` with `G` analytic at `0`. -/
theorem exists_linear_factor_of_eq_zero {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (h0 : F 0 = 0) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ ∀ w : ℂ, F w = w * G w := by
  obtain ⟨p, hp⟩ := hF
  refine ⟨dslope F 0, ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩, fun w => ?_⟩
  have h := sub_smul_dslope F 0 w
  rw [sub_zero, h0, sub_zero, smul_eq_mul] at h
  exact h.symm

end Morse

/-! ## A two-fold collision of the configuration

At a double root `τ` of `P_s` the Morse coordinate makes the two colliding roots of `P_s + u`
*exactly* `ψ(w)` and `ψ(−w)` at `u = −κw²`, rather than `τ ± √(−u/κ) + O(u)`.  The residue
formula of `Ecal_eq_residue_sum` has vanishing denominators as the pair collides; the pair's
joint contribution extends analytically across `w = 0`, which is the local form of the
removability that `lem:appNF-collision` proves globally. -/

section Collision

variable {m : ℕ} {s : Fin m → ℂ} {ψ : ℂ → ℂ} {κ : ℂ}

theorem analyticAt_coalPoly (s : Fin m → ℂ) (z : ℂ) : AnalyticAt ℂ (coalPoly s) z :=
  ((differentiable_coalPoly s).differentiableOn.analyticOnNhd isOpen_univ) z (mem_univ z)

private theorem tendsto_neg_nhds_zero : Tendsto (fun w : ℂ => -w) (𝓝 0) (𝓝 0) := by
  simpa using (continuous_neg.tendsto (0 : ℂ))

/-- **The Morse coordinate at a two-fold collision.**  At a double root `τ` of `P_s` there is an
analytic `ψ` with `ψ 0 = τ`, `ψ' 0 = 1`, injective near `0`, and `P_s(ψ w) = κ w²` exactly. -/
theorem exists_morse_coalescence (s : Fin m → ℂ) {τ : ℂ} (h0 : coalPoly s τ = 0)
    (h1 : deriv (coalPoly s) τ = 0) (h2 : iteratedDeriv 2 (coalPoly s) τ ≠ 0) :
    ∃ (ψ : ℂ → ℂ) (κ : ℂ), κ = iteratedDeriv 2 (coalPoly s) τ / 2 ∧ κ ≠ 0 ∧
      AnalyticAt ℂ ψ 0 ∧ ψ 0 = τ ∧ deriv ψ 0 = 1 ∧
      (∀ᶠ w in 𝓝 (0 : ℂ), coalPoly s (ψ w) = κ * w ^ 2) ∧
      ∃ t ∈ 𝓝 (0 : ℂ), Set.InjOn ψ t := by
  obtain ⟨ψ, κ, hκv, hκ, hψ, hψ0, hψd, hev, hinj⟩ :=
    exists_morse_inverse (analyticAt_coalPoly s τ) h0 h1 h2
  exact ⟨ψ, κ, hκv, hκ, hψ, hψ0, hψd,
    by filter_upwards [hev] with w hw; simpa using hw, hinj⟩

/-- **The colliding pair.**  At `u = −κw²` both `ψ(w)` and `ψ(−w)` are zeros of `P_s + u`. -/
theorem morse_pair_roots (hev : ∀ᶠ w in 𝓝 (0 : ℂ), coalPoly s (ψ w) = κ * w ^ 2) :
    ∀ᶠ w in 𝓝 (0 : ℂ), coalPoly s (ψ w) + -(κ * w ^ 2) = 0
      ∧ coalPoly s (ψ (-w)) + -(κ * w ^ 2) = 0 := by
  filter_upwards [hev, tendsto_neg_nhds_zero.eventually hev] with w h1 h2
  exact ⟨by rw [h1]; ring, by rw [h2]; ring⟩

/-- Away from `w = 0` the pair is genuinely two points: `ψ` is injective near `0` and `w ≠ -w`. -/
theorem morse_pair_ne {t : Set ℂ} (ht : t ∈ 𝓝 (0 : ℂ)) (hinj : Set.InjOn ψ t) :
    ∀ᶠ w in 𝓝 (0 : ℂ), w ≠ 0 → ψ w ≠ ψ (-w) := by
  filter_upwards [ht, tendsto_neg_nhds_zero ht] with w hw hnw hw0 heq
  exact hw0 (by linear_combination (hinj hw hnw heq) / 2)

/-- Differentiating `P_s(ψ w) = κw²`: the residue denominator at `ψ(w)` is `2κw/ψ'(w)`, so it
vanishes exactly at the collision. -/
theorem morse_deriv_pair (hψ : AnalyticAt ℂ ψ 0)
    (hev : ∀ᶠ w in 𝓝 (0 : ℂ), coalPoly s (ψ w) = κ * w ^ 2) :
    ∀ᶠ w in 𝓝 (0 : ℂ), deriv (coalPoly s) (ψ w) * deriv ψ w = 2 * κ * w := by
  have heq : (fun w => coalPoly s (ψ w)) =ᶠ[𝓝 (0 : ℂ)] fun w => κ * w ^ 2 := hev
  filter_upwards [heq.eventuallyEq_nhds, hψ.eventually_analyticAt] with w hw hψw
  have hchain : HasDerivAt (fun w => coalPoly s (ψ w))
      (deriv (coalPoly s) (ψ w) * deriv ψ w) w :=
    ((differentiable_coalPoly s (ψ w)).hasDerivAt).comp w hψw.differentiableAt.hasDerivAt
  have hquad : HasDerivAt (fun w : ℂ => κ * w ^ 2) (2 * κ * w) w :=
    ((hasDerivAt_pow 2 w).const_mul κ).congr_deriv (by push_cast; ring)
  rw [← hchain.deriv, hw.deriv_eq, hquad.deriv]

/-- **Removability at the discriminant.**  The joint residue contribution of the colliding pair,
`e^{ζ_+}/P_s'(ζ_+) + e^{ζ_-}/P_s'(ζ_-)` at `ζ_± = ψ(±w)`, agrees off `w = 0` with a function
analytic at `w = 0`.  Each summand blows up like `1/w`; their sum does not. -/
theorem morse_residue_pair_removable (hκ : κ ≠ 0) (hψ : AnalyticAt ℂ ψ 0)
    (hev : ∀ᶠ w in 𝓝 (0 : ℂ), coalPoly s (ψ w) = κ * w ^ 2) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ ∀ᶠ w in 𝓝 (0 : ℂ), w ≠ 0 →
      Complex.exp (ψ w) / deriv (coalPoly s) (ψ w)
        + Complex.exp (ψ (-w)) / deriv (coalPoly s) (ψ (-w)) = G w := by
  have hAan : AnalyticAt ℂ (fun w : ℂ => deriv ψ w * Complex.exp (ψ w)) 0 :=
    hψ.deriv.mul hψ.cexp'
  have hAan' : AnalyticAt ℂ (fun w : ℂ => deriv ψ w * Complex.exp (ψ w))
      ((fun w : ℂ => -w) 0) := by simpa using hAan
  have hnegan : AnalyticAt ℂ (fun w : ℂ => -w) 0 := analyticAt_id.neg
  have hAneg : AnalyticAt ℂ (fun w : ℂ => deriv ψ (-w) * Complex.exp (ψ (-w))) 0 :=
    hAan'.comp hnegan
  have hBan : AnalyticAt ℂ (fun w : ℂ => deriv ψ w * Complex.exp (ψ w)
      - deriv ψ (-w) * Complex.exp (ψ (-w))) 0 := hAan.sub hAneg
  have hB0 : (fun w : ℂ => deriv ψ w * Complex.exp (ψ w)
      - deriv ψ (-w) * Complex.exp (ψ (-w))) 0 = 0 := by simp
  obtain ⟨G₀, hG₀an, hG₀⟩ := exists_linear_factor_of_eq_zero hBan hB0
  refine ⟨fun w => G₀ w / (2 * κ), hG₀an.div_const, ?_⟩
  have hd := morse_deriv_pair (s := s) hψ hev
  filter_upwards [hd, tendsto_neg_nhds_zero.eventually hd] with w h1 h2 hw0
  have hκw : (2 : ℂ) * κ * w ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero hκ) hw0
  have hprod1 : deriv (coalPoly s) (ψ w) * deriv ψ w ≠ 0 := by rw [h1]; exact hκw
  have hprod2 : deriv (coalPoly s) (ψ (-w)) * deriv ψ (-w) ≠ 0 := by
    rw [h2]; simpa using hκw
  have hP1 := left_ne_zero_of_mul hprod1
  have hP2 := left_ne_zero_of_mul hprod2
  have e1 : Complex.exp (ψ w) / deriv (coalPoly s) (ψ w)
      = deriv ψ w * Complex.exp (ψ w) / (2 * κ * w) := by
    rw [div_eq_div_iff hP1 hκw]
    linear_combination (-(Complex.exp (ψ w))) * h1
  have e2 : Complex.exp (ψ (-w)) / deriv (coalPoly s) (ψ (-w))
      = -(deriv ψ (-w) * Complex.exp (ψ (-w))) / (2 * κ * w) := by
    rw [div_eq_div_iff hP2 hκw]
    linear_combination (Complex.exp (ψ (-w))) * h2
  have hBw : deriv ψ w * Complex.exp (ψ w) - deriv ψ (-w) * Complex.exp (ψ (-w))
      = w * G₀ w := hG₀ w
  rw [e1, e2, ← add_div,
    show deriv ψ w * Complex.exp (ψ w) + -(deriv ψ (-w) * Complex.exp (ψ (-w)))
      = w * G₀ w from by rw [← hBw]; ring,
    div_eq_div_iff hκw (mul_ne_zero two_ne_zero hκ)]
  ring

end Collision

/-! ## Positivity of the normalizing value `ℰ_s(0)`

The paper: `ℰ_s(0)` is the `(m-1)`-st divided difference of `exp` at `s_1,…,s_m`, hence positive.
Mathlib has no Hermite--Genocchi integral, so positivity is proved from a first-order linear
recursion instead.  Writing

    `D_S(t) = Σ_{a ∈ S} e^{at} / ∏_{b ∈ S \ {a}} (a − b)`,

so that `D_S(1)` is the divided difference, one has `D_{S ∪ {c}}' = c·D_{S ∪ {c}} + D_S` and
`D_S(0) = 0` as soon as `S` has at least two elements.  Hence `(e^{-ct} D_{S ∪ {c}})' =
e^{-ct} D_S > 0` on `(0, ∞)` by induction, and the value at `t = 0` is `0`. -/

section Positivity

/-- `D_S(t) = Σ_{a ∈ S} e^{at} / ∏_{b ∈ S \ {a}}(a − b)`.  At `t = 1` this is the divided
difference of `exp` at the nodes of `S`, which is the normalizing value `ℰ_s(0)` of `eq:Es`. -/
noncomputable def ddExp (S : Finset ℝ) (t : ℝ) : ℝ :=
  ∑ a ∈ S, Real.exp (a * t) / ∏ b ∈ S.erase a, (a - b)

theorem ddExp_singleton (c t : ℝ) : ddExp {c} t = Real.exp (c * t) := by
  simp [ddExp]

/-- The divided difference of the constant `1` vanishes past one node: `D_S(0) = 0` once `S` has
two or more elements.  This is `Σ_i w_i = 0` for the Lagrange nodal weights, read off the
top coefficient of `Σ_i ℓ_i = 1`. -/
theorem ddExp_zero_of_two_le {S : Finset ℝ} (hS : 2 ≤ S.card) : ddExp S 0 = 0 := by
  have hinj : Set.InjOn (id : ℝ → ℝ) S := Function.injective_id.injOn
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hsum := Lagrange.sum_basis hinj hne
  have hcoeff := congrArg (fun p : ℝ[X] => p.coeff (S.card - 1)) hsum
  simp only [Polynomial.finsetSum_coeff] at hcoeff
  have hterm : ∀ a ∈ S, (Lagrange.basis S id a).coeff (S.card - 1)
      = (∏ b ∈ S.erase a, (a - b))⁻¹ := by
    intro a ha
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div ha, ← Lagrange.nodal_erase_eq_nodal_div ha,
      Polynomial.coeff_C_mul]
    have hdeg : (Lagrange.nodal (S.erase a) (id : ℝ → ℝ)).natDegree = S.card - 1 := by
      rw [Lagrange.natDegree_nodal, Finset.card_erase_of_mem ha]
    rw [← hdeg, (Lagrange.nodal_monic (s := S.erase a) (v := (id : ℝ → ℝ))).coeff_natDegree,
      mul_one, Lagrange.nodalWeight, Finset.prod_inv_distrib]
    rfl
  rw [Finset.sum_congr rfl hterm] at hcoeff
  have hone : (1 : ℝ[X]).coeff (S.card - 1) = 0 := by
    rw [Polynomial.coeff_one, ite_eq_right (by omega)]
  rw [hone] at hcoeff
  simpa [ddExp] using hcoeff

/-- Term-by-term differentiation of `D_S`. -/
theorem hasDerivAt_ddExp (S : Finset ℝ) (t : ℝ) :
    HasDerivAt (ddExp S) (∑ a ∈ S, a * Real.exp (a * t) / ∏ b ∈ S.erase a, (a - b)) t := by
  change HasDerivAt (fun y : ℝ => ∑ a ∈ S, Real.exp (a * y) / ∏ b ∈ S.erase a, (a - b)) _ t
  refine HasDerivAt.fun_sum fun a _ => ?_
  have hlin : HasDerivAt (fun t : ℝ => a * t) a t :=
    ((hasDerivAt_id t).const_mul a).congr_deriv (by ring)
  exact (hlin.exp.div_const _).congr_deriv (by ring)

/-- **The recursion.**  Adjoining a node `c` gives `D_{S ∪ {c}}' = c·D_{S ∪ {c}} + D_S`. -/
theorem hasDerivAt_ddExp_insert {S : Finset ℝ} {c : ℝ} (hc : c ∉ S) (t : ℝ) :
    HasDerivAt (ddExp (insert c S)) (c * ddExp (insert c S) t + ddExp S t) t := by
  refine (hasDerivAt_ddExp (insert c S) t).congr_deriv ?_
  have hkey : ∑ a ∈ insert c S, (a - c) * Real.exp (a * t) / ∏ b ∈ (insert c S).erase a, (a - b)
      = ddExp S t := by
    rw [Finset.sum_insert hc]
    have hc0 : (c - c) * Real.exp (c * t) / ∏ b ∈ (insert c S).erase c, (c - b) = 0 := by
      simp
    rw [hc0, zero_add]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hac : a ≠ c := fun h => hc (h ▸ ha)
    have herase : (insert c S).erase a = insert c (S.erase a) :=
      Finset.erase_insert_of_ne hac.symm
    have hcn : c ∉ S.erase a := fun h => hc (Finset.mem_of_mem_erase h)
    rw [herase, Finset.prod_insert hcn]
    have hac' : a - c ≠ 0 := sub_ne_zero.mpr hac
    field_simp
  calc ∑ a ∈ insert c S, a * Real.exp (a * t) / ∏ b ∈ (insert c S).erase a, (a - b)
      = c * ddExp (insert c S) t
        + ∑ a ∈ insert c S, (a - c) * Real.exp (a * t) / ∏ b ∈ (insert c S).erase a, (a - b) := by
        rw [ddExp, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        field_simp
        ring
    _ = c * ddExp (insert c S) t + ddExp S t := by rw [hkey]

/-- **`ℰ_s(0) > 0` for real nodes.**  The divided difference of `exp` at any finite set of real
nodes is positive at every positive `t`, hence at `t = 1`. -/
theorem ddExp_pos : ∀ S : Finset ℝ, S.Nonempty → ∀ t : ℝ, 0 < t → 0 < ddExp S t := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro h; exact absurd rfl h.ne_empty
  | insert c S hc ih =>
    intro _ t ht
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · rw [show insert c (∅ : Finset ℝ) = {c} from rfl, ddExp_singleton]
      exact Real.exp_pos _
    -- `f t = e^{-ct} D_{S ∪ {c}}(t)` has positive derivative and vanishes at `0`
    have hcard : 2 ≤ (insert c S).card := by
      rw [Finset.card_insert_of_notMem hc]
      have := Finset.card_pos.mpr hSne
      omega
    have hf : ∀ x : ℝ, HasDerivAt (fun y : ℝ => Real.exp (-(c * y)) * ddExp (insert c S) y)
        (Real.exp (-(c * x)) * ddExp S x) x := by
      intro x
      have hlin : HasDerivAt (fun y : ℝ => -(c * y)) (-c) x :=
        (((hasDerivAt_id x).const_mul c).neg).congr_deriv (by ring)
      exact (hlin.exp.mul (hasDerivAt_ddExp_insert hc x)).congr_deriv (by ring)
    have hmono : StrictMonoOn (fun y : ℝ => Real.exp (-(c * y)) * ddExp (insert c S) y)
        (Set.Ici (0 : ℝ)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0)
        (fun x _ => (hf x).continuousAt.continuousWithinAt) fun x hx => ?_
      rw [interior_Ici] at hx
      rw [(hf x).deriv]
      exact mul_pos (Real.exp_pos _) (ih hSne x hx)
    have hlt : (0 : ℝ) < Real.exp (-(c * t)) * ddExp (insert c S) t := by
      have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht.le) ht
      simpa [ddExp_zero_of_two_le hcard] using h
    nlinarith [Real.exp_pos (-(c * t)), hlt]

/-- The divided difference over an injectively indexed configuration. -/
theorem ddExp_image_eq {m : ℕ} {σ : Fin m → ℝ} (hσ : Function.Injective σ) (t : ℝ) :
    ddExp (Finset.image σ Finset.univ) t
      = ∑ ν : Fin m, Real.exp (σ ν * t) / ∏ μ ∈ Finset.univ.erase ν, (σ ν - σ μ) := by
  rw [ddExp, Finset.sum_image fun x _ y _ h => hσ h]
  refine Finset.sum_congr rfl fun ν _ => ?_
  congr 1
  rw [← Finset.image_erase hσ, Finset.prod_image fun x _ y _ h => hσ h]

/-- `ℰ_s(0)` for a real configuration with distinct nodes is the `(m-1)`-st divided difference of
`exp` at `s_1,…,s_m`, as `thm:coalescence` asserts. -/
theorem Ecal_zero_eq_ddExp {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ} (hσ : Function.Injective σ)
    {R : ℝ} (hR0 : 0 < R) (hR : ∀ ν, |σ ν| < R) :
    Ecal (fun ν => (σ ν : ℂ)) 0 R = ((ddExp (Finset.image σ Finset.univ) 1 : ℝ) : ℂ) := by
  have hv : Function.Injective fun ν => (σ ν : ℂ) := by
    intro a b h
    exact hσ (Complex.ofReal_injective h)
  have hnorm : ∀ ν, ‖(σ ν : ℂ)‖ < R := by
    intro ν; rw [Complex.norm_real]; exact hR ν
  rw [Ecal_eq_residue_sum hm hv (fun z => add_zero _) hR0 hnorm, ddExp_image_eq hσ]
  push_cast
  exact Finset.sum_congr rfl fun ν _ => by rw [mul_one]

/-- **The positivity clause of `thm:coalescence`.**  For a real configuration with distinct nodes,
`ℰ_s(0)` is a positive real, so the normalization in `eq:Es` is legitimate. -/
theorem Ecal_zero_pos_of_real {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ} (hσ : Function.Injective σ)
    {R : ℝ} (hR0 : 0 < R) (hR : ∀ ν, |σ ν| < R) :
    ∃ E : ℝ, 0 < E ∧ Ecal (fun ν => (σ ν : ℂ)) 0 R = (E : ℂ) := by
  refine ⟨ddExp (Finset.image σ Finset.univ) 1, ddExp_pos _ ?_ 1 one_pos,
    Ecal_zero_eq_ddExp hm hσ hR0 hR⟩
  exact ⟨σ ⟨0, hm⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

end Positivity

/-! ## The Laguerre--Pólya clause, conditionally

`thm:coalescence` asserts that for real `s` the profile `Φ_s` is Laguerre--Pólya and its zeros are
positive.  The paper deduces the first half from `cor:appNF-LP` together with real-rootedness of
the normalized approximants `B_N^{(N)}(p_N(·))`, and the second from the sharper statement that
their zeros lie in `(0,1)`, so that `eq:coalescence-polynomialized` has positive zeros; both are
`thm:first-staircase` of `Shields2026Classification` for strict two-sided non-Möbius `f_N`.
**Neither is proved here.**  They enter below as the typed hypotheses `hreal` and `hpos`, quoted
from the companion; what is proved is the implication from them. -/

section LaguerrePolya

/-- A real multiple of a real-rooted polynomial is real-rooted, the zero multiple included. -/
theorem isRealRooted_C_mul {r : ℝ} {p : Polynomial ℂ} (hp : IsRealRooted p) :
    IsRealRooted (Polynomial.C (r : ℂ) * p) := by
  refine isRealRooted_iff_forall_im.mpr fun z hz => ?_
  rcases eq_or_ne (r : ℂ) 0 with hr | hr
  · rw [hr, map_zero, zero_mul, Polynomial.roots_zero] at hz
    exact absurd hz (Multiset.notMem_zero z)
  · exact hp.2 z (by rwa [Polynomial.roots_C_mul _ hr] at hz)

/-- A real multiple of a real-coefficient polynomial has real coefficients. -/
theorem hasRealCoeffs_C_mul {r : ℝ} {p : Polynomial ℂ} (hp : HasRealCoeffs p) :
    HasRealCoeffs (Polynomial.C (r : ℂ) * p) := by
  intro i
  simp [Polynomial.coeff_C_mul, Complex.mul_im, hp i]

/-- **The Laguerre--Pólya clause of `thm:coalescence`, stated conditionally.**  If the
approximants `B_N` are real-rooted with real coefficients and their real normalizations converge
locally uniformly to `Φ`, then `Φ` is Laguerre--Pólya.  The real-rootedness is the companion's
`thm:first-staircase`, supplied here as a hypothesis. -/
theorem isLaguerrePolyaLimit_of_realRooted_approximants {Φ : ℂ → ℂ} {B : ℕ → Polynomial ℂ}
    {c : ℕ → ℝ} (hreal : ∀ N, IsRealRooted (B N)) (hcoeff : ∀ N, HasRealCoeffs (B N))
    (hconv : TendstoLocallyUniformly (fun N z => (c N : ℂ) * (B N).eval z) Φ atTop) :
    IsLaguerrePolyaLimit Φ :=
  ⟨fun N => Polynomial.C ((c N : ℝ) : ℂ) * B N, fun N => isRealRooted_C_mul (hreal N),
    fun N => hasRealCoeffs_C_mul (hcoeff N), by simpa using hconv⟩

/-- **`cor:appNF-LP` in the form `thm:coalescence` invokes it.**  A locally uniform limit of
Laguerre--Pólya profiles is Laguerre--Pólya, so the coalescence profile inherits the class from
the approximating profiles.  This is `LaguerrePolya`'s closure result, named at the point of
use. -/
theorem isLaguerrePolyaLimit_of_profile_limit {Φ : ℕ → ℂ → ℂ} {F : ℂ → ℂ}
    (hΦ : ∀ n, IsLaguerrePolyaLimit (Φ n)) (hconv : TendstoLocallyUniformly Φ F atTop) :
    IsLaguerrePolyaLimit F :=
  IsLaguerrePolyaLimit.of_tendstoLocallyUniformly hΦ hconv

/-! ### The zeros of the profile are positive

`thm:coalescence` locates the zeros as well as classifying the function: the zeros of
`B_N^{(N)}` lie in `(0,1)`, so those of `eq:coalescence-polynomialized` are the positive numbers
`N^m(1/p − 1)`.  The transfer to the limit needs neither Rouché nor Hurwitz.  A polynomial whose
roots are all positive has modulus **decreasing** along the nonpositive real axis, factor by
factor, and the inequality survives the locally uniform limit; a zero of the limit at a
nonpositive real point therefore forces the limit to vanish at `0`, which `Φ_s(0) = 1` forbids. -/

/-- **Positive-rootedness of a complex polynomial**: every root is real and `> 0`.  The zero
polynomial qualifies vacuously, which is what makes `isPosRooted_C_mul` unconditional. -/
def IsPosRooted (p : Polynomial ℂ) : Prop := ∀ z ∈ p.roots, z.im = 0 ∧ 0 < z.re

/-- Positive roots are in particular real. -/
theorem IsPosRooted.isRealRooted {p : Polynomial ℂ} (hp : IsPosRooted p) : IsRealRooted p :=
  isRealRooted_iff_forall_im.mpr fun z hz => (hp z hz).1

/-- A real multiple of a positive-rooted polynomial is positive-rooted, the zero multiple
included. -/
theorem isPosRooted_C_mul {r : ℝ} {p : Polynomial ℂ} (hp : IsPosRooted p) :
    IsPosRooted (Polynomial.C (r : ℂ) * p) := by
  intro z hz
  rcases eq_or_ne (r : ℂ) 0 with hr | hr
  · rw [hr, map_zero, zero_mul, Polynomial.roots_zero] at hz
    exact absurd hz (Multiset.notMem_zero z)
  · exact hp z (by rwa [Polynomial.roots_C_mul _ hr] at hz)

private theorem norm_sub_le_of_pos_root {a : ℂ} (ha : a.im = 0) (ha' : 0 < a.re) {x x' : ℝ}
    (hxx : x ≤ x') (hx' : x' ≤ 0) : ‖(x' : ℂ) - a‖ ≤ ‖(x : ℂ) - a‖ := by
  have hsq : ‖(x' : ℂ) - a‖ ^ 2 ≤ ‖(x : ℂ) - a‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, ha]
    nlinarith [mul_nonneg (sub_nonneg.mpr hxx) (le_of_lt ha')]
  nlinarith [norm_nonneg ((x' : ℂ) - a), norm_nonneg ((x : ℂ) - a)]

private theorem prod_norm_le_of_pos_root {x x' : ℝ} (hxx : x ≤ x') (hx' : x' ≤ 0) (M : Multiset ℂ) :
    (∀ a ∈ M, a.im = 0 ∧ 0 < a.re) →
      ‖(M.map fun a => (x' : ℂ) - a).prod‖ ≤ ‖(M.map fun a => (x : ℂ) - a).prod‖ := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
      intro hM
      obtain ⟨ha, ha'⟩ := hM a (Multiset.mem_cons_self a M)
      simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact mul_le_mul (norm_sub_le_of_pos_root ha ha' hxx hx')
        (ih fun b hb => hM b (Multiset.mem_cons_of_mem hb)) (norm_nonneg _) (norm_nonneg _)

/-- **A polynomial with positive roots decays along the nonpositive axis.**  For `x ≤ x' ≤ 0`
every factor satisfies `|x' − a| ≤ |x − a|`, because `a > 0` puts both differences on the same
side of zero.  This is the inequality the location of the limit's zeros is read off from, and it
survives the limit. -/
theorem norm_eval_le_of_isPosRooted {p : Polynomial ℂ} (hp : IsPosRooted p) {x x' : ℝ}
    (hxx : x ≤ x') (hx' : x' ≤ 0) : ‖p.eval (x' : ℂ)‖ ≤ ‖p.eval (x : ℂ)‖ := by
  obtain ⟨hcard, -⟩ := hp.isRealRooted
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C hcard]
  conv_rhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C hcard]
  simp only [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_sub,
    eval_X, norm_mul]
  exact mul_le_mul_of_nonneg_left (prod_norm_le_of_pos_root hxx hx' _ hp) (norm_nonneg _)

/-- The decay along the nonpositive axis passes to a locally uniform limit of positive-rooted
polynomials. -/
theorem norm_le_of_posRooted_approximants {p : ℕ → Polynomial ℂ} {f : ℂ → ℂ}
    (hp : ∀ n, IsPosRooted (p n))
    (hconv : TendstoLocallyUniformly (fun n z => (p n).eval z) f atTop) {x x' : ℝ}
    (hxx : x ≤ x') (hx' : x' ≤ 0) : ‖f (x' : ℂ)‖ ≤ ‖f (x : ℂ)‖ := by
  have hpt : ∀ w : ℂ, Tendsto (fun n => ‖(p n).eval w‖) atTop (𝓝 ‖f w‖) := fun w =>
    ((tendstoLocallyUniformlyOn_univ.mpr hconv).tendsto_at (Set.mem_univ w)).norm
  exact le_of_tendsto_of_tendsto' (hpt _) (hpt _) fun n =>
    norm_eval_le_of_isPosRooted (hp n) hxx hx'

/-- **The Laguerre--Pólya clause of `thm:coalescence`, with the location of the zeros, stated
conditionally.**  If the approximants `B_N` have real coefficients and all their roots positive,
their real normalizations converge locally uniformly to `Φ`, and `Φ` does not vanish at `0`, then
`Φ` is Laguerre--Pólya *and every zero of `Φ` is a positive real*.

The positive-rootedness is `thm:first-staircase` of `Shields2026Classification` composed with
`eq:coalescence-polynomialized`, supplied here as a hypothesis; the nonvanishing at `0` is
`Φ_s(0) = 1`, the normalization of `def:coalescence-profile`. -/
theorem isLaguerrePolyaLimit_and_zeros_pos_of_posRooted_approximants {Φ : ℂ → ℂ}
    {B : ℕ → Polynomial ℂ} {c : ℕ → ℝ} (hpos : ∀ N, IsPosRooted (B N))
    (hcoeff : ∀ N, HasRealCoeffs (B N))
    (hconv : TendstoLocallyUniformly (fun N z => (c N : ℂ) * (B N).eval z) Φ atTop)
    (hzero : Φ 0 ≠ 0) :
    IsLaguerrePolyaLimit Φ ∧ ∀ z : ℂ, Φ z = 0 → z.im = 0 ∧ 0 < z.re := by
  have hLP : IsLaguerrePolyaLimit Φ :=
    isLaguerrePolyaLimit_of_realRooted_approximants (fun N => (hpos N).isRealRooted) hcoeff hconv
  refine ⟨hLP, fun z hz => ?_⟩
  have him : z.im = 0 := hLP.im_eq_zero_of_eq_zero ⟨0, hzero⟩ hz
  refine ⟨him, ?_⟩
  rcases lt_or_ge 0 z.re with hpos | hre
  · exact hpos
  exfalso
  have hconv' : TendstoLocallyUniformly
      (fun N z => (Polynomial.C ((c N : ℝ) : ℂ) * B N).eval z) Φ atTop := by simpa using hconv
  have hmono : ‖Φ ((0 : ℝ) : ℂ)‖ ≤ ‖Φ ((z.re : ℝ) : ℂ)‖ :=
    norm_le_of_posRooted_approximants (fun N => isPosRooted_C_mul (hpos N)) hconv' hre le_rfl
  have hzre : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simp [him])
  rw [hzre, hz, Complex.ofReal_zero, norm_zero] at hmono
  exact hzero (norm_le_zero_iff.mp hmono)

end LaguerrePolya

end NewtonBoundary
