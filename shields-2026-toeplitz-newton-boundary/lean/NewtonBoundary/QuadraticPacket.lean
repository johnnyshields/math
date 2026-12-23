import NewtonBoundary.Defect
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Common

/-!
# The quadratic normal form at the Möbius stratum

Formalizes the elementary core of `shields-2026-toeplitz-newton-boundary.tex`, §4
«M\"obius collapse and the point-to-band opening» (`sec:mobius-opening`),
`lem:mobius-quadratic-packet` (`eq:mobius-residual-first-order`, `eq:mobius-H-quadratic`,
`eq:mobius-cos`, `eq:mobius-root-phase-estimate`).

Proved here:

* `abs_prod_one_sub_mul_sub_linear_le`,
  `abs_prod_one_add_mul_sub_linear_le`, `abs_exp_mul_prod_sub_linear_le` —
  `eq:mobius-residual-first-order` as a finite-product estimate.  For a nonnegative family
  with `S = ∑ aᵢ` and `|t| S ≤ 1/2`,
  `|∏(1 - aᵢt) - (1 - St)| ≤ S²t²`, and with an extra factor `exp(-γt)` and `T = γ + S`
  the same holds with constant `2`.  The bound is stated against `S²`, which is the
  quantity the paper's chain delivers: `∑_{i≥2} αᵢ² ≤ E_A²` is Mathlib's
  `Finset.sum_sq_le_sq_sum_of_nonneg`, and the
  reverse comparison of `S²` against `∑ aᵢ²` is false — for `n` equal parts the ratio is
  `(n-1)/2`.
* `mobius_linear_coeff`, `mobius_pencil_quadratic`, `mobius_pencil_quadratic_error`,
  `mobius_pencil_quadratic_of_symbol` — `eq:mobius-H-quadratic`.  The linear coefficient is
  exact, `(1-p)(β₁ + E_C) - p(α₁ + E_A) = p₀ - p` on the slice `eq:normalized-slice`; the
  identity for the linearized residual factors propagates through the pencil with the two
  residual errors weighted by the factors they sit behind; and composing that with
  `eq:mobius-residual-first-order` gives the estimate for the symbol of `eq:Hp` itself,
  `A(t) = (1 - α₁t)e^{-γt}∏_{i≥2}(1 - αᵢt)` and `C(t) = (1 + β₁t)∏_{j≥2}(1 + βⱼt)`, with
  every constant the one proved there.
* `mobius_quadratic_coeff_sub_radius_sq` — the second exact identity: at `p = p₀ + 2ry` the
  quadratic coefficient exceeds `r²` of `eq:mobius-p0-r` by `2ry(α₁E_A - β₁E_C)`.
* `mobius_radius_sq_le`, `mobius_quadratic_error_bound` — that excess is `O(E^{3/2})` with
  the explicit constant `3`, through `r² ≤ E`.
* `model_critical_iff`, `model_nondegenerate`, `model_norm_boundary` — the model
  `1 - 2ys + s²`: its critical system has exactly the solutions `(1,1)` and `(-1,-1)`, its
  second `s`-derivative is the nonzero constant `2`, and its modulus is at least `1` on
  `‖s‖ = 2` for every `x ∈ [-1,1]`.  That last bound is sharp, attained at `x = -1`.
* `model_critical_separation`, `model_critical_localization_pos`,
  `model_critical_localization_neg` — the two halves of `eq:mobius-edge-expansion` that need
  no implicit-function theorem.  Away from `±1` the critical system is bounded below,
  `|1 - 2ys + s²| + 2|s - y| ≥ ρ²/M` at distance `ρ` from both solutions with `‖s‖ ≤ M`; and
  a near-solution known a priori to lie within `1/2` of `±1` satisfies `‖s ∓ 1‖ ≤ (5/3)η`
  and `‖y ∓ 1‖ ≤ (13/6)η` when both equations hold to `η`.  The rate is first order in `η`,
  which is where the exponent in `τ_± = ±r^{-1}(1 + O(E^{1/2}))` comes from once
  `η = O(E^{1/2})` is supplied by `eq:mobius-raw-normal-form`.
* `two_div_pi_mul_min_le_sin`, `abs_cos_sub_cos_ge`, `sqrt_two_mul_one_sub_abs_cos_le_min`,
  `phase_estimate`, `phase_estimate_of_cos_bound` — the cosine inequality of
  `eq:mobius-root-phase-estimate` with the paper's constant `2/π²`, the companion
  `min(v, π-v) ≥ √(2(1 - |cos v|))`, and the transfer of a bound on `𝔠` to one on the
  phase, with constant `π²√2/4`.
* `abs_sub_le_of_deriv_sub_one_le_right`, `abs_sub_le_of_deriv_sub_one_le_left`,
  `abs_sub_le_of_deriv_sub_one_le` — the integration step of `eq:mobius-cos`: a derivative
  bound `|𝔠' - 1| ≤ ε` on `[-1,1]` together with `𝔠(±1) = ±1` gives
  `|𝔠(x) - x| ≤ ε(1 - |x|)`.

**Scope.** Only the elementary core is here.  Two analytic ingredients of
`lem:mobius-quadratic-packet` are absent, and two that were once recorded here have since been
proved elsewhere in this development: the Rouché count on `‖s‖ = 2` for the actual pencil
`eq:Hp` is `Symbol.zeroCount_pencilAt_eq_two` and `Symbol.zeroCount_edreiH_eq_two`, and the two
undifferentiated clauses of `eq:mobius-symmetric-bounds` are
`SymmetricBounds.norm_esymm_one_sub_le` and `SymmetricBounds.norm_esymm_two_sub_le`.  Both
consume `model_norm_boundary` from here.

The existence half of `eq:mobius-edge-expansion`: that a solution of
`H_p = ∂_tH_p = 0` exists near each of `(s,y) = (±1,±1)`.  The separation and the rate are
proved above, so this is the implicit-function step alone.  Mathlib carries a quantitative
substrate for it — `ApproximatesLinearOn` and
`ApproximatesLinearOn.surjOn_closedBall_of_nonlinearRightInverse` state the hypothesis and
the image radius with every constant explicit — so what remains is assembling that chain
against a formalized `H_p`, not a missing theorem.  The packaged inverse-function statements
are not a route to it: they return a neighborhood and discard the constants.

The two *differentiated* clauses of `eq:mobius-symmetric-bounds`, `e₁' = 2 + O(E^{1/2})` and
`e₂' = O(E^{1/2})`, which need differentiation under the contour integral.

The identification of the switching set with `[p_-, p_+]` is proved in the paper from
`lem:pick-rigidity`, `lem:circular-rigidity` and `lem:radial-rank` together with continuity of
the ordered zero moduli, and no longer from the classification companion's theorem.  Its closing
deduction is proved here — `eq_Ioo_of_frontier_subset_pair`, the last section — so what is
missing is exactly its four inputs: none of the three rigidity lemmas is formalized in this
development, and neither is the continuity of the ordered moduli of the zeros of `H_p` in `p`.
All four are formalized in the classification companion's tree (`EdreiClass.Rigidity`,
`EdreiClass.RootCount.circular_rigidity`, `EdreiClass.RadialRank`, `EdreiClass.Switching`'s
`orderStat`), which is a separate Lake package; reaching them from here means extracting them to
the shared library, not proving anything new.

The estimates of `eq:mobius-cos` and `eq:mobius-root-phase-estimate` are proved here as
implications from hypotheses on `𝔠` and `𝔠'`, not for the `𝔠` of the lemma, whose
construction depends on the absent ingredients.

Sorry-free.
-/

namespace NewtonBoundary

open scoped Real

/-! ### `eq:mobius-residual-first-order`: the residual factors at first order

The paper expands `log \tilde A(t) = -E_A t + O(∑_{i≥2} αᵢ²|t|²)` and then bounds
`∑_{i≥2} αᵢ² ≤ E_A²`.  The second step is Mathlib's `Finset.sum_sq_le_sq_sum_of_nonneg`, but the
product is estimated directly rather than through the logarithm. -/

/-- The finite-product form of `eq:mobius-residual-first-order`, in implication form for the
induction on the index set. -/
private theorem abs_prod_one_sub_mul_sub_linear_le_aux {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (t : ℝ) :
    (∀ i ∈ s, 0 ≤ a i) → |t| * (∑ i ∈ s, a i) ≤ 1 / 2 →
      |(∏ i ∈ s, (1 - a i * t)) - (1 - (∑ i ∈ s, a i) * t)| ≤ (∑ i ∈ s, a i) ^ 2 * t ^ 2 := by
  induction s using Finset.cons_induction_on with
  | empty => intro _ _; simp
  | cons j s hj ih =>
    intro ha hSt
    have hb : 0 ≤ a j := ha j (Finset.mem_cons_self j s)
    have ha' : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha i (Finset.mem_cons_of_mem hi)
    have hS0 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg ha'
    rw [Finset.sum_cons] at hSt ⊢
    rw [Finset.prod_cons]
    set S : ℝ := ∑ i ∈ s, a i with hSdef
    set P : ℝ := ∏ i ∈ s, (1 - a i * t) with hPdef
    have hu : (0 : ℝ) ≤ |t| := abs_nonneg t
    have hSt' : |t| * S ≤ 1 / 2 := by nlinarith
    have hIH : |P - (1 - S * t)| ≤ S ^ 2 * t ^ 2 := ih ha' hSt'
    have habt : |a j * t| = a j * |t| := by rw [abs_mul, abs_of_nonneg hb]
    have hfac : |1 - a j * t| ≤ 1 + a j * |t| := by
      have h1 : a j * t ≤ a j * |t| := by
        have := le_abs_self (a j * t); rwa [habt] at this
      have h2 : -(a j * |t|) ≤ a j * t := by
        have := neg_abs_le (a j * t); rwa [habt] at this
      rw [abs_le]; constructor <;> linarith
    have hid : (1 - a j * t) * P - (1 - (a j + S) * t)
        = (1 - a j * t) * (P - (1 - S * t)) + a j * S * t ^ 2 := by ring
    rw [hid]
    have h1 : |(1 - a j * t) * (P - (1 - S * t))| ≤ (1 + a j * |t|) * (S ^ 2 * t ^ 2) := by
      rw [abs_mul]
      exact mul_le_mul hfac hIH (abs_nonneg _) (by positivity)
    have h2 : |a j * S * t ^ 2| = a j * S * t ^ 2 := abs_of_nonneg (by positivity)
    have hstep : |(1 - a j * t) * (P - (1 - S * t)) + a j * S * t ^ 2|
        ≤ (1 + a j * |t|) * (S ^ 2 * t ^ 2) + a j * S * t ^ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [h2]; linarith
    refine hstep.trans ?_
    have hkey : |t| * S ^ 2 ≤ S / 2 := by nlinarith [mul_le_mul_of_nonneg_right hSt' hS0]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg t) hb)
      (by linarith : (0 : ℝ) ≤ a j + S - |t| * S ^ 2)]

/-- `eq:mobius-residual-first-order` for the numerator factor `∏_{i≥2}(1 - αᵢt)`, without the
exponential factor: on `|t| ∑ aᵢ ≤ 1/2` the product agrees with its linearization to within
`(∑ aᵢ)²t²`.  Combined with `Finset.sum_sq_le_sq_sum_of_nonneg` this is the paper's
`\tilde A(t) = 1 - E_At + O(E)`, the error being `O(E_A²t²) = O(E²·E^{-1})` at
`|t| = O(E^{-1/2})`. -/
theorem abs_prod_one_sub_mul_sub_linear_le {ι : Type*} {s : Finset ι} {a : ι → ℝ} {t : ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hSt : |t| * (∑ i ∈ s, a i) ≤ 1 / 2) :
    |(∏ i ∈ s, (1 - a i * t)) - (1 - (∑ i ∈ s, a i) * t)| ≤ (∑ i ∈ s, a i) ^ 2 * t ^ 2 :=
  abs_prod_one_sub_mul_sub_linear_le_aux s a t ha hSt

/-- `eq:mobius-residual-first-order` for the denominator factor `∏_{j≥2}(1 + βⱼt)`, which is
the numerator statement at `-t`.  This is `\tilde C(t) = 1 + E_Ct + O(E)`. -/
theorem abs_prod_one_add_mul_sub_linear_le {ι : Type*} {s : Finset ι} {a : ι → ℝ} {t : ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hSt : |t| * (∑ i ∈ s, a i) ≤ 1 / 2) :
    |(∏ i ∈ s, (1 + a i * t)) - (1 + (∑ i ∈ s, a i) * t)| ≤ (∑ i ∈ s, a i) ^ 2 * t ^ 2 := by
  have h := abs_prod_one_sub_mul_sub_linear_le (a := a) (t := -t) ha (by rwa [abs_neg])
  simpa [sub_neg_eq_add, neg_neg] using h

/-- `eq:mobius-residual-first-order` for the full numerator residual
`\tilde A(t) = e^{-γt}∏_{i≥2}(1 - αᵢt)`, with total residual mass `T = γ + ∑ aᵢ`.  The
constant is `2`; the three contributions are the product estimate, `|e^x - 1 - x| ≤ x²`
applied to the exponential factor, and the cross term `γ(∑ aᵢ)t²`. -/
theorem abs_exp_mul_prod_sub_linear_le {ι : Type*} {s : Finset ι} {a : ι → ℝ} {t γ : ℝ}
    (hγ : 0 ≤ γ) (ha : ∀ i ∈ s, 0 ≤ a i) (hT : |t| * (γ + ∑ i ∈ s, a i) ≤ 1 / 2) :
    |Real.exp (-(γ * t)) * (∏ i ∈ s, (1 - a i * t)) - (1 - (γ + ∑ i ∈ s, a i) * t)|
      ≤ 2 * (γ + ∑ i ∈ s, a i) ^ 2 * t ^ 2 := by
  have hu : (0 : ℝ) ≤ |t| := abs_nonneg t
  have hS0 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg ha
  set S : ℝ := ∑ i ∈ s, a i with hSdef
  set P : ℝ := ∏ i ∈ s, (1 - a i * t) with hPdef
  have hSt : |t| * S ≤ 1 / 2 := by nlinarith
  have hγt : |t| * γ ≤ 1 / 2 := by nlinarith
  -- the exponential factor against its linearization
  have hxabs : |-(γ * t)| ≤ 1 := by
    rw [abs_neg, abs_mul, abs_of_nonneg hγ]
    nlinarith
  have hexp := Real.abs_exp_sub_one_sub_id_le hxabs
  have hexp' : |Real.exp (-(γ * t)) - (1 - γ * t)| ≤ γ ^ 2 * t ^ 2 := by
    have h : Real.exp (-(γ * t)) - (1 - γ * t) = Real.exp (-(γ * t)) - 1 - -(γ * t) := by ring
    rw [h]
    refine hexp.trans (le_of_eq (by ring))
  -- the exponential factor is bounded by `7/4` on the range
  have hγtabs : |γ * t| ≤ 1 / 2 := by rw [abs_mul, abs_of_nonneg hγ]; nlinarith
  have hGle : Real.exp (-(γ * t)) ≤ 7 / 4 := by
    have h1 : Real.exp (-(γ * t)) - 1 - -(γ * t) ≤ (-(γ * t)) ^ 2 :=
      (le_abs_self _).trans hexp
    have h2 : -(γ * t) ≤ 1 / 2 := (neg_le_abs (γ * t)).trans hγtabs
    have h3 : -(1 / 2 : ℝ) ≤ -(γ * t) := by
      have := (le_abs_self (γ * t)).trans hγtabs
      linarith
    nlinarith
  have hGnn : (0 : ℝ) ≤ Real.exp (-(γ * t)) := (Real.exp_pos _).le
  -- the product against its linearization
  have hP := abs_prod_one_sub_mul_sub_linear_le (a := a) (t := t) ha hSt
  -- `|1 - St| ≤ 3/2`
  have hq : |1 - S * t| ≤ 3 / 2 := by
    have h1 : S * t ≤ S * |t| := by
      have := le_abs_self (S * t); rwa [abs_mul, abs_of_nonneg hS0] at this
    have h2 : -(S * |t|) ≤ S * t := by
      have := neg_abs_le (S * t); rwa [abs_mul, abs_of_nonneg hS0] at this
    rw [abs_le]; constructor <;> nlinarith
  -- the three-term decomposition
  have hid : Real.exp (-(γ * t)) * P - (1 - (γ + S) * t)
      = Real.exp (-(γ * t)) * (P - (1 - S * t))
        + (1 - S * t) * (Real.exp (-(γ * t)) - (1 - γ * t)) + γ * S * t ^ 2 := by ring
  rw [hid]
  have b1 : |Real.exp (-(γ * t)) * (P - (1 - S * t))| ≤ 7 / 4 * (S ^ 2 * t ^ 2) := by
    rw [abs_mul, abs_of_nonneg hGnn]
    exact mul_le_mul hGle hP (abs_nonneg _) (by norm_num)
  have b2 : |(1 - S * t) * (Real.exp (-(γ * t)) - (1 - γ * t))| ≤ 3 / 2 * (γ ^ 2 * t ^ 2) := by
    rw [abs_mul]
    exact mul_le_mul hq hexp' (abs_nonneg _) (by norm_num)
  have b3 : |γ * S * t ^ 2| = γ * S * t ^ 2 := abs_of_nonneg (by positivity)
  calc |Real.exp (-(γ * t)) * (P - (1 - S * t))
          + (1 - S * t) * (Real.exp (-(γ * t)) - (1 - γ * t)) + γ * S * t ^ 2|
      ≤ |Real.exp (-(γ * t)) * (P - (1 - S * t))
          + (1 - S * t) * (Real.exp (-(γ * t)) - (1 - γ * t))| + |γ * S * t ^ 2| :=
          abs_add_le _ _
    _ ≤ (|Real.exp (-(γ * t)) * (P - (1 - S * t))|
          + |(1 - S * t) * (Real.exp (-(γ * t)) - (1 - γ * t))|) + |γ * S * t ^ 2| := by
          gcongr
          exact abs_add_le _ _
    _ ≤ 2 * (γ + S) ^ 2 * t ^ 2 := by
          rw [b3]
          nlinarith [mul_nonneg (mul_nonneg hγ hγ) (sq_nonneg t),
            mul_nonneg (mul_nonneg hγ hS0) (sq_nonneg t)]

/-! ### `eq:mobius-H-quadratic`: the quadratic normal form

The pencil of `eq:Hp` is `H_p = (1-p)C + pA` with `A = (1 - α₁t)\tilde A` and
`C = (1 + β₁t)\tilde C`.  Substituting the first-order residual factors of
`eq:mobius-residual-first-order` leaves an exact quadratic in `t`, whose linear coefficient
is exactly `p₀ - p` and whose quadratic coefficient is `r²` up to `2ry(α₁E_A - β₁E_C)`. -/

/-- The exactness the paper flags after `eq:mobius-H-quadratic`: on the slice
`eq:normalized-slice` the linear coefficient of the pencil is `p₀ - p` with `p₀` of
`eq:mobius-p0-r`, with no error term. -/
theorem mobius_linear_coeff {α₁ β₁ EA EC p : ℝ} (hs : α₁ + β₁ + EA + EC = 1) :
    (1 - p) * (β₁ + EC) - p * (α₁ + EA) = β₁ + EC - p := by
  linear_combination (-p) * hs

/-- `eq:mobius-H-quadratic` with the residual factors replaced by their linearizations
`\tilde A(t) = 1 - E_At` and `\tilde C(t) = 1 + E_Ct` of `eq:mobius-residual-first-order`:
the pencil is then exactly `1 + (p₀ - p)t + ((1-p)β₁E_C + pα₁E_A)t²`. -/
theorem mobius_pencil_quadratic {α₁ β₁ EA EC p t : ℝ} (hs : α₁ + β₁ + EA + EC = 1) :
    (1 - p) * ((1 + β₁ * t) * (1 + EC * t)) + p * ((1 - α₁ * t) * (1 - EA * t))
      = 1 + (β₁ + EC - p) * t + ((1 - p) * β₁ * EC + p * α₁ * EA) * t ^ 2 := by
  linear_combination (-(p * t)) * hs

/-- Propagation of the residual estimates through the pencil: replacing `\tilde A` and
`\tilde C` by their linearizations perturbs `H_p` by the two residual errors, weighted by the
factors they sit behind.  This is the step from `mobius_pencil_quadratic`, which is an
identity for the linearized factors, to `eq:mobius-H-quadratic` for the pencil itself. -/
theorem mobius_pencil_quadratic_error {α₁ β₁ EA EC p t At Ct dA dC : ℝ}
    (hs : α₁ + β₁ + EA + EC = 1) (hA : |At - (1 - EA * t)| ≤ dA)
    (hC : |Ct - (1 + EC * t)| ≤ dC) :
    |((1 - p) * ((1 + β₁ * t) * Ct) + p * ((1 - α₁ * t) * At))
        - (1 + (β₁ + EC - p) * t + ((1 - p) * β₁ * EC + p * α₁ * EA) * t ^ 2)|
      ≤ |1 - p| * |1 + β₁ * t| * dC + |p| * |1 - α₁ * t| * dA := by
  have hrw : ((1 - p) * ((1 + β₁ * t) * Ct) + p * ((1 - α₁ * t) * At))
        - (1 + (β₁ + EC - p) * t + ((1 - p) * β₁ * EC + p * α₁ * EA) * t ^ 2)
      = (1 - p) * (1 + β₁ * t) * (Ct - (1 + EC * t))
        + p * (1 - α₁ * t) * (At - (1 - EA * t)) := by
    rw [← mobius_pencil_quadratic (p := p) (t := t) hs]
    ring
  rw [hrw]
  calc |(1 - p) * (1 + β₁ * t) * (Ct - (1 + EC * t))
          + p * (1 - α₁ * t) * (At - (1 - EA * t))|
      ≤ |(1 - p) * (1 + β₁ * t) * (Ct - (1 + EC * t))|
          + |p * (1 - α₁ * t) * (At - (1 - EA * t))| := abs_add_le _ _
    _ = |1 - p| * |1 + β₁ * t| * |Ct - (1 + EC * t)|
          + |p| * |1 - α₁ * t| * |At - (1 - EA * t)| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul]
    _ ≤ |1 - p| * |1 + β₁ * t| * dC + |p| * |1 - α₁ * t| * dA := by gcongr

/-- `eq:mobius-H-quadratic` for the symbol of `eq:Hp` itself: with
`A(t) = (1 - α₁t)e^{-γt}∏_{i≥2}(1 - αᵢt)` and `C(t) = (1 + β₁t)∏_{j≥2}(1 + βⱼt)` on the slice
`eq:normalized-slice`, the pencil `H_p = (1-p)C + pA` agrees with
`1 + (p₀ - p)t + ((1-p)β₁E_C + pα₁E_A)t²` to within an explicit `O(E²t²)`, where
`E_A = γ + ∑_{i≥2}αᵢ` and `E_C = ∑_{j≥2}βⱼ`.  Composing
`mobius_pencil_quadratic_error` with the two estimates of
`eq:mobius-residual-first-order`, so every constant is the one proved there. -/
theorem mobius_pencil_quadratic_of_symbol {ιa ιc : Type*} {sa : Finset ιa} {sc : Finset ιc}
    {a : ιa → ℝ} {c : ιc → ℝ} {α₁ β₁ γ p t : ℝ} (hγ : 0 ≤ γ) (ha : ∀ i ∈ sa, 0 ≤ a i)
    (hc : ∀ j ∈ sc, 0 ≤ c j) (hbA : |t| * (γ + ∑ i ∈ sa, a i) ≤ 1 / 2)
    (hbC : |t| * (∑ j ∈ sc, c j) ≤ 1 / 2)
    (hs : α₁ + β₁ + (γ + ∑ i ∈ sa, a i) + (∑ j ∈ sc, c j) = 1) :
    |((1 - p) * ((1 + β₁ * t) * ∏ j ∈ sc, (1 + c j * t))
          + p * ((1 - α₁ * t) * (Real.exp (-(γ * t)) * ∏ i ∈ sa, (1 - a i * t))))
        - (1 + (β₁ + (∑ j ∈ sc, c j) - p) * t
            + ((1 - p) * β₁ * (∑ j ∈ sc, c j) + p * α₁ * (γ + ∑ i ∈ sa, a i)) * t ^ 2)|
      ≤ |1 - p| * |1 + β₁ * t| * ((∑ j ∈ sc, c j) ^ 2 * t ^ 2)
          + |p| * |1 - α₁ * t| * (2 * (γ + ∑ i ∈ sa, a i) ^ 2 * t ^ 2) :=
  mobius_pencil_quadratic_error hs (abs_exp_mul_prod_sub_linear_le hγ ha hbA)
    (abs_prod_one_add_mul_sub_linear_le hc hbC)

/-- The second exact identity of the proof: at `p = p₀ + 2ry` the quadratic coefficient of
`eq:mobius-H-quadratic` differs from `r²` of `eq:mobius-p0-r` by `2ry(α₁E_A - β₁E_C)`. -/
theorem mobius_quadratic_coeff_sub_radius_sq {α₁ β₁ E EA EC r y : ℝ} (hE : E = EA + EC)
    (hs : α₁ + β₁ = 1 - E) :
    ((1 - (β₁ + EC + 2 * r * y)) * β₁ * EC + (β₁ + EC + 2 * r * y) * α₁ * EA)
        - (α₁ * β₁ * E + (1 - E) * EA * EC)
      = 2 * r * y * (α₁ * EA - β₁ * EC) := by
  have h := mobius_radius_sq hE hs
  have h1 : 1 - (β₁ + EC) = α₁ + EA := by rw [hE] at hs; linarith
  linear_combination h + (β₁ * EC) * h1

/-- `r² ≤ E`: on the slice `eq:normalized-slice`, `α₁β₁ ≤ (1-E)²/4 ≤ 1/4` and
`E_AE_C ≤ E²/4 ≤ E/4`, so the packet radius of `eq:mobius-p0-r` satisfies `r² ≤ E/2 ≤ E`. -/
theorem mobius_radius_sq_le {α₁ β₁ E EA EC : ℝ} (hE : E = EA + EC) (hs : α₁ + β₁ = 1 - E)
    (hα : 0 ≤ α₁) (hβ : 0 ≤ β₁) (hEA : 0 ≤ EA) (hEC : 0 ≤ EC) :
    α₁ * β₁ * E + (1 - E) * EA * EC ≤ E := by
  have hE0 : 0 ≤ E := by rw [hE]; linarith
  have hE1 : E ≤ 1 := by linarith
  have hsq : (1 - E) ^ 2 ≤ 1 := by nlinarith
  have hab : α₁ * β₁ ≤ 1 / 4 := by nlinarith [sq_nonneg (α₁ - β₁)]
  have hac : EA * EC ≤ E ^ 2 / 4 := by rw [hE]; nlinarith [sq_nonneg (EA - EC)]
  have hE2 : E ^ 2 ≤ E := by nlinarith
  have t1 : α₁ * β₁ * E ≤ E / 4 := by
    nlinarith [mul_nonneg hE0 (by linarith : (0 : ℝ) ≤ 1 / 4 - α₁ * β₁)]
  have t2 : (1 - E) * EA * EC ≤ E / 4 := by
    nlinarith [mul_nonneg hEA hEC, mul_nonneg hE0 (mul_nonneg hEA hEC)]
  linarith

/-- The `O(E^{3/2})` bound of the proof, with the explicit constant `3`: on the slice
`eq:normalized-slice` and for `|y| ≤ 3/2`, the excess `2ry(α₁E_A - β₁E_C)` of
`mobius_quadratic_coeff_sub_radius_sq` is at most `3E^{3/2}` in modulus.  The three factors
are `r ≤ √E` from `mobius_radius_sq_le`, `|y| ≤ 3/2`, and `|α₁E_A - β₁E_C| ≤ E`. -/
theorem mobius_quadratic_error_bound {α₁ β₁ E EA EC r y : ℝ} (hE : E = EA + EC)
    (hs : α₁ + β₁ = 1 - E) (hα : 0 ≤ α₁) (hβ : 0 ≤ β₁) (hEA : 0 ≤ EA) (hEC : 0 ≤ EC)
    (hr : 0 ≤ r) (hr2 : r ^ 2 = α₁ * β₁ * E + (1 - E) * EA * EC) (hy : |y| ≤ 3 / 2) :
    |2 * r * y * (α₁ * EA - β₁ * EC)| ≤ 3 * E * Real.sqrt E := by
  have hE0 : 0 ≤ E := by rw [hE]; linarith
  have hα1 : α₁ ≤ 1 := by linarith
  have hβ1 : β₁ ≤ 1 := by linarith
  have hEAE : EA ≤ E := by rw [hE]; linarith
  have hECE : EC ≤ E := by rw [hE]; linarith
  have hrle : r ≤ Real.sqrt E := by
    rw [← Real.sqrt_sq hr]
    exact Real.sqrt_le_sqrt (by rw [hr2]; exact mobius_radius_sq_le hE hs hα hβ hEA hEC)
  have hX : |α₁ * EA - β₁ * EC| ≤ E := by
    have h1 : α₁ * EA ≤ E := le_trans (by nlinarith) hEAE
    have h2 : β₁ * EC ≤ E := le_trans (by nlinarith) hECE
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hα hEA, mul_nonneg hβ hEC]
  have hy0 : (0 : ℝ) ≤ |y| := abs_nonneg _
  have hs0 : (0 : ℝ) ≤ Real.sqrt E := Real.sqrt_nonneg E
  have hsplit : |2 * r * y * (α₁ * EA - β₁ * EC)| = 2 * r * |y| * |α₁ * EA - β₁ * EC| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hr]
    norm_num
  rw [hsplit]
  calc 2 * r * |y| * |α₁ * EA - β₁ * EC| ≤ 2 * Real.sqrt E * (3 / 2) * E := by gcongr
    _ = 3 * E * Real.sqrt E := by ring

/-! ### The model polynomial `1 - 2ys + s²`

Its critical points, its nondegeneracy, and the lower bound on `‖s‖ = 2` that feeds the
Rouché count of the proof. -/

/-- The critical system of the model polynomial: `H = ∂_sH = 0` has exactly the two solutions
`(s,y) = (1,1)` and `(s,y) = (-1,-1)`, with no restriction on `‖s‖` needed — there are only
these two in the whole plane, hence in particular only these two in `‖s‖ ≤ M`. -/
theorem model_critical_iff {s y : ℂ} :
    (1 - 2 * y * s + s ^ 2 = 0 ∧ -(2 * y) + 2 * s = 0) ↔
      ((s = 1 ∧ y = 1) ∨ (s = -1 ∧ y = -1)) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hy : y = s := by linear_combination -h2 / 2
    subst hy
    have hfac : (y - 1) * (y + 1) = 0 := by linear_combination -h1
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl ⟨sub_eq_zero.mp h, sub_eq_zero.mp h⟩
    · exact Or.inr ⟨eq_neg_of_add_eq_zero_left h, eq_neg_of_add_eq_zero_left h⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> constructor <;> ring

/-- The `s`-derivative of the model polynomial. -/
theorem hasDerivAt_model (y s : ℂ) :
    HasDerivAt (fun s : ℂ => 1 - 2 * y * s + s ^ 2) (-(2 * y) + 2 * s) s := by
  have h0 : HasDerivAt (fun _ : ℂ => (1 : ℂ)) 0 s := hasDerivAt_const s 1
  have h1 : HasDerivAt (fun s : ℂ => 2 * y * s) (2 * y) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * y)
  have h2 := hasDerivAt_pow 2 s
  exact ((h0.fun_sub h1).fun_add h2).congr_deriv (by push_cast; ring)

/-- The `s`-derivative of `-(2y) + 2s`. -/
theorem hasDerivAt_model_deriv (y s : ℂ) :
    HasDerivAt (fun s : ℂ => -(2 * y) + 2 * s) 2 s := by
  have h0 : HasDerivAt (fun _ : ℂ => -(2 * y)) 0 s := hasDerivAt_const s _
  have h1 : HasDerivAt (fun s : ℂ => 2 * s) 2 s := by
    simpa using (hasDerivAt_id s).const_mul (2 : ℂ)
  exact (h0.fun_add h1).congr_deriv (by ring)

theorem model_deriv (y : ℂ) :
    deriv (fun s : ℂ => 1 - 2 * y * s + s ^ 2) = fun s => -(2 * y) + 2 * s :=
  funext fun s => (hasDerivAt_model y s).deriv

/-- The nondegeneracy used with the implicit-function theorem in the proof of
`lem:mobius-quadratic-packet`: the second `s`-derivative of the model is the constant `2`,
which is nonzero. -/
theorem model_nondegenerate (y s : ℂ) :
    deriv (deriv (fun s : ℂ => 1 - 2 * y * s + s ^ 2)) s = 2 ∧ (2 : ℂ) ≠ 0 := by
  refine ⟨?_, two_ne_zero⟩
  rw [model_deriv]
  exact (hasDerivAt_model_deriv y s).deriv

/-- The Rouché input of the proof: on `‖s‖ = 2` the model polynomial has modulus at least `1`
for every `x ∈ [-1,1]`.  The triangle inequality alone gives only `‖s‖² - 2|x|‖s‖ - 1 = -1`
at `|x| = 1`; the bound comes from the factorization `1 - 2xs + s² = (s-w)(s-\bar w)` with
`w = x + i√(1-x²)` of modulus one, each factor having modulus at least `‖s‖ - 1 = 1`. -/
theorem model_norm_boundary {x : ℝ} (hx : |x| ≤ 1) {s : ℂ} (hs : ‖s‖ = 2) :
    1 ≤ ‖1 - 2 * (x : ℂ) * s + s ^ 2‖ := by
  have hx1 : x ^ 2 ≤ 1 := by nlinarith [abs_nonneg x, le_abs_self x, neg_abs_le x]
  set c : ℝ := Real.sqrt (1 - x ^ 2) with hcdef
  have hc2 : c ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by linarith)
  set w : ℂ := (x : ℂ) + (c : ℂ) * Complex.I with hwdef
  set v : ℂ := (x : ℂ) - (c : ℂ) * Complex.I with hvdef
  have hc2C : (c : ℂ) ^ 2 = 1 - (x : ℂ) ^ 2 := by exact_mod_cast congrArg (Complex.ofReal) hc2
  have hfac : 1 - 2 * (x : ℂ) * s + s ^ 2 = (s - w) * (s - v) := by
    rw [hwdef, hvdef]
    linear_combination ((c : ℂ) ^ 2) * Complex.I_sq - hc2C
  have hnorm : ∀ d : ℝ, d ^ 2 = 1 - x ^ 2 → ‖(x : ℂ) + (d : ℂ) * Complex.I‖ = 1 := by
    intro d hd
    have hsq : ‖(x : ℂ) + (d : ℂ) * Complex.I‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
      linarith
    nlinarith [norm_nonneg ((x : ℂ) + (d : ℂ) * Complex.I)]
  have hw : ‖w‖ = 1 := hnorm c hc2
  have hv : ‖v‖ = 1 := by
    have h : v = (x : ℂ) + ((-c : ℝ) : ℂ) * Complex.I := by push_cast [hvdef]; ring
    rw [h]
    exact hnorm (-c) (by rw [neg_pow]; simpa using hc2)
  have b1 : 1 ≤ ‖s - w‖ := by
    have := norm_sub_norm_le s w
    rw [hs, hw] at this; linarith
  have b2 : 1 ≤ ‖s - v‖ := by
    have := norm_sub_norm_le s v
    rw [hs, hv] at this; linarith
  rw [hfac, norm_mul]
  nlinarith [norm_nonneg (s - w), norm_nonneg (s - v)]

/-- The factorization that drives the two localization statements below: the model differs
from `-(s-1)(s+1)` by `2s(s-y)`, so a point at which both the model and its `s`-derivative
are small is forced toward `s = ±1`. -/
private theorem model_prod_bound (s y : ℂ) :
    ‖s - 1‖ * ‖s + 1‖ ≤ 2 * ‖s‖ * ‖s - y‖ + ‖1 - 2 * y * s + s ^ 2‖ := by
  have hid : (s - 1) * (s + 1) = 2 * s * (s - y) - (1 - 2 * y * s + s ^ 2) := by ring
  calc ‖s - 1‖ * ‖s + 1‖ = ‖(s - 1) * (s + 1)‖ := (norm_mul _ _).symm
    _ = ‖2 * s * (s - y) - (1 - 2 * y * s + s ^ 2)‖ := by rw [hid]
    _ ≤ ‖2 * s * (s - y)‖ + ‖1 - 2 * y * s + s ^ 2‖ := norm_sub_le _ _
    _ = 2 * ‖s‖ * ‖s - y‖ + ‖1 - 2 * y * s + s ^ 2‖ := by
        rw [norm_mul, norm_mul]
        norm_num

/-- The separation asserted before `eq:mobius-edge-expansion`: `|1 - 2ys + s²| + 2|s - y|` is
bounded below outside a neighborhood of the two critical points, with the explicit constant
`ρ²/M` at distance `ρ` from both and `‖s‖ ≤ M`.  This is the "and none elsewhere" half of the
critical-point count. -/
theorem model_critical_separation {s y : ℂ} {ρ M : ℝ} (hM : 1 ≤ M) (hsM : ‖s‖ ≤ M)
    (hρ : 0 ≤ ρ) (h1 : ρ ≤ ‖s - 1‖) (h2 : ρ ≤ ‖s + 1‖) :
    ρ ^ 2 / M ≤ ‖1 - 2 * y * s + s ^ 2‖ + 2 * ‖s - y‖ := by
  have hM0 : (0 : ℝ) < M := by linarith
  have hprod := model_prod_bound s y
  have hρ2 : ρ ^ 2 ≤ ‖s - 1‖ * ‖s + 1‖ := by nlinarith
  have hcross : 2 * ‖s‖ * ‖s - y‖ ≤ M * (2 * ‖s - y‖) := by
    have hrw : 2 * ‖s‖ * ‖s - y‖ = ‖s‖ * (2 * ‖s - y‖) := by ring
    rw [hrw]
    gcongr
  rw [div_le_iff₀ hM0]
  nlinarith [norm_nonneg (1 - 2 * y * s + s ^ 2)]

/-- The rate half of `eq:mobius-edge-expansion` at the `+1` critical point: a point at which
the model and its `s`-derivative are both `O(η)`, and which is known a priori to lie within
`1/2` of `s = 1`, satisfies `s = 1 + O(η)` and `y = 1 + O(η)` — first order in `η`, not
`η^{1/2}`, because the model's critical system is nondegenerate there (`model_nondegenerate`).
Applied with the `O(E^{1/2})` of `eq:mobius-raw-normal-form` this is the exponent in
`τ_± = ±r^{-1}(1 + O(E^{1/2}))`. -/
theorem model_critical_localization_pos {s y : ℂ} {η : ℝ} (hs : ‖s - 1‖ ≤ 1 / 2)
    (hH : ‖1 - 2 * y * s + s ^ 2‖ ≤ η) (hD : ‖-(2 * y) + 2 * s‖ ≤ η) :
    ‖s - 1‖ ≤ 5 / 3 * η ∧ ‖y - 1‖ ≤ 13 / 6 * η := by
  have hdy : 2 * ‖s - y‖ ≤ η := by
    have hrw : -(2 * y) + 2 * s = 2 * (s - y) := by ring
    rw [hrw, norm_mul] at hD
    simpa using hD
  have hsn : ‖s‖ ≤ 3 / 2 := by
    have hid : s = s - 1 + 1 := by ring
    calc ‖s‖ = ‖s - 1 + 1‖ := by rw [← hid]
      _ ≤ ‖s - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 3 / 2 := by rw [norm_one]; linarith
  have hfar : (3 : ℝ) / 2 ≤ ‖s + 1‖ := by
    have hid : (2 : ℂ) = s + 1 - (s - 1) := by ring
    have h := norm_sub_le (s + 1) (s - 1)
    rw [← hid] at h
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2] at h
    linarith
  have hprod := model_prod_bound s y
  have hcross : 2 * ‖s‖ * ‖s - y‖ ≤ 3 / 2 * η := by
    have hrw : 2 * ‖s‖ * ‖s - y‖ = ‖s‖ * (2 * ‖s - y‖) := by ring
    rw [hrw]
    calc ‖s‖ * (2 * ‖s - y‖) ≤ 3 / 2 * (2 * ‖s - y‖) := by gcongr
      _ ≤ 3 / 2 * η := by gcongr
  have hlow : ‖s - 1‖ * (3 / 2) ≤ ‖s - 1‖ * ‖s + 1‖ :=
    mul_le_mul_of_nonneg_left hfar (norm_nonneg _)
  have hs1 : ‖s - 1‖ ≤ 5 / 3 * η := by linarith
  refine ⟨hs1, ?_⟩
  have hid : y - 1 = -(s - y) + (s - 1) := by ring
  calc ‖y - 1‖ = ‖-(s - y) + (s - 1)‖ := by rw [hid]
    _ ≤ ‖-(s - y)‖ + ‖s - 1‖ := norm_add_le _ _
    _ = ‖s - y‖ + ‖s - 1‖ := by rw [norm_neg]
    _ ≤ 13 / 6 * η := by linarith

/-- The rate half of `eq:mobius-edge-expansion` at the `-1` critical point, the mirror of
`model_critical_localization_pos` under `(s,y) ↦ (-s,-y)`, which fixes the model. -/
theorem model_critical_localization_neg {s y : ℂ} {η : ℝ} (hs : ‖s + 1‖ ≤ 1 / 2)
    (hH : ‖1 - 2 * y * s + s ^ 2‖ ≤ η) (hD : ‖-(2 * y) + 2 * s‖ ≤ η) :
    ‖s + 1‖ ≤ 5 / 3 * η ∧ ‖y + 1‖ ≤ 13 / 6 * η := by
  have hH' : ‖1 - 2 * (-y) * (-s) + (-s) ^ 2‖ ≤ η := by
    have hrw : 1 - 2 * (-y) * (-s) + (-s) ^ 2 = 1 - 2 * y * s + s ^ 2 := by ring
    rwa [hrw]
  have hD' : ‖-(2 * (-y)) + 2 * (-s)‖ ≤ η := by
    have hrw : -(2 * (-y)) + 2 * (-s) = -(-(2 * y) + 2 * s) := by ring
    rw [hrw, norm_neg]
    exact hD
  have hs' : ‖-s - 1‖ ≤ 1 / 2 := by
    have hrw : -s - 1 = -(s + 1) := by ring
    rwa [hrw, norm_neg]
  obtain ⟨k1, k2⟩ := model_critical_localization_pos hs' hH' hD'
  constructor
  · have hrw : -s - 1 = -(s + 1) := by ring
    rwa [hrw, norm_neg] at k1
  · have hrw : -y - 1 = -(y + 1) := by ring
    rwa [hrw, norm_neg] at k2

/-! ### `eq:mobius-root-phase-estimate`: from the cosine to the phase

The displayed inequality of the proof, with the paper's constant `2/π²`, and its companion
lower bound on `min(v, π-v)`. -/

/-- `sin w ≥ (2/π)·min(w, π-w)` on `[0,π]`: Jordan's inequality `Real.mul_le_sin` on
`[0, π/2]`, reflected through `sin(π - w) = sin w`. -/
theorem two_div_pi_mul_min_le_sin {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ π) :
    2 / π * min w (π - w) ≤ Real.sin w := by
  have hpi : 0 < π := Real.pi_pos
  rcases le_total w (π / 2) with h | h
  · refine le_trans ?_ (Real.mul_le_sin h0 h)
    have : min w (π - w) ≤ w := min_le_left _ _
    gcongr
  · have hrefl : Real.sin w = Real.sin (π - w) := (Real.sin_pi_sub w).symm
    rw [hrefl]
    refine le_trans ?_ (Real.mul_le_sin (by linarith) (by linarith))
    have : min w (π - w) ≤ π - w := min_le_right _ _
    gcongr

/-- The displayed inequality of the proof of `lem:mobius-quadratic-packet`: for `u, v ∈ [0,π]`,
`|cos u - cos v| = 2 sin((u+v)/2)|sin((u-v)/2)| ≥ (2/π²) min(v, π-v)|u-v|`, with the paper's
constant. -/
theorem abs_cos_sub_cos_ge {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ π) (hv0 : 0 ≤ v)
    (hv1 : v ≤ π) :
    2 / π ^ 2 * min v (π - v) * |u - v| ≤ |Real.cos u - Real.cos v| := by
  have hpi : 0 < π := Real.pi_pos
  have hm0 : 0 ≤ min v (π - v) := le_min hv0 (by linarith)
  have hsinnn : 0 ≤ Real.sin ((u + v) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  -- the product form of `cos u - cos v`
  have hcos : |Real.cos u - Real.cos v|
      = 2 * Real.sin ((u + v) / 2) * |Real.sin ((u - v) / 2)| := by
    rw [Real.cos_sub_cos, abs_mul, abs_mul, abs_of_nonneg hsinnn]
    norm_num
  -- the half-sum factor
  have hA : min v (π - v) / π ≤ Real.sin ((u + v) / 2) := by
    have hmin : min v (π - v) / 2 ≤ min ((u + v) / 2) (π - (u + v) / 2) := by
      rw [le_min_iff]
      exact ⟨by linarith [min_le_left v (π - v)], by linarith [min_le_right v (π - v)]⟩
    have h := two_div_pi_mul_min_le_sin (w := (u + v) / 2) (by linarith) (by linarith)
    have hstep : 2 / π * (min v (π - v) / 2)
        ≤ 2 / π * min ((u + v) / 2) (π - (u + v) / 2) :=
      mul_le_mul_of_nonneg_left hmin (by positivity)
    have heq : min v (π - v) / π = 2 / π * (min v (π - v) / 2) := by ring
    rw [heq]
    linarith
  -- the half-difference factor
  have hB : |u - v| / π ≤ |Real.sin ((u - v) / 2)| := by
    have habs : |(u - v) / 2| = |u - v| / 2 := by rw [abs_div]; norm_num
    have hle : |(u - v) / 2| ≤ π / 2 := by
      rw [habs]
      have : |u - v| ≤ π := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have h := Real.mul_abs_le_abs_sin hle
    rw [habs] at h
    have heq : |u - v| / π = 2 / π * (|u - v| / 2) := by ring
    rw [heq]
    exact h
  rw [hcos]
  calc 2 / π ^ 2 * min v (π - v) * |u - v|
      = 2 * (min v (π - v) / π) * (|u - v| / π) := by ring
    _ ≤ 2 * Real.sin ((u + v) / 2) * |Real.sin ((u - v) / 2)| := by gcongr

/-- The companion lower bound of the proof: `min(v, π-v) ≥ √(2(1 - |cos v|))` for
`v ∈ [0,π]`, from `1 - w²/2 ≤ cos w` applied to whichever of `v`, `π - v` is the smaller. -/
theorem sqrt_two_mul_one_sub_abs_cos_le_min {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ π) :
    Real.sqrt (2 * (1 - |Real.cos v|)) ≤ min v (π - v) := by
  have hpi : 0 < π := Real.pi_pos
  have hm0 : 0 ≤ min v (π - v) := le_min hv0 (by linarith)
  have key : 2 * (1 - |Real.cos v|) ≤ min v (π - v) ^ 2 := by
    rcases le_total v (π / 2) with h | h
    · have hcos : |Real.cos v| = Real.cos v :=
        abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, h⟩)
      have hmin : min v (π - v) = v := min_eq_left (by linarith)
      rw [hcos, hmin]
      nlinarith [Real.one_sub_sq_div_two_le_cos (x := v)]
    · have hcos : |Real.cos v| = -Real.cos v :=
        abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith))
      have hmin : min v (π - v) = π - v := min_eq_right (by linarith)
      have hcv : -Real.cos v = Real.cos (π - v) := by rw [Real.cos_pi_sub]
      rw [hcos, hmin, hcv]
      nlinarith [Real.one_sub_sq_div_two_le_cos (x := π - v)]
  calc Real.sqrt (2 * (1 - |Real.cos v|)) ≤ Real.sqrt (min v (π - v) ^ 2) :=
        Real.sqrt_le_sqrt key
    _ = min v (π - v) := Real.sqrt_sq hm0

/-- The transfer of `eq:mobius-root-phase-estimate`, in the division-free form: a phase `u`
whose cosine is within `d` of `x` has `√(2(1 - |x|))·|u - arccos x| ≤ (π²/2)d`.  This is the
displayed chain of the proof with `v = arccos x`. -/
theorem phase_estimate {u x : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ π) (hx : |x| ≤ 1) :
    Real.sqrt (2 * (1 - |x|)) * |u - Real.arccos x| ≤ π ^ 2 / 2 * |Real.cos u - x| := by
  have hpi : 0 < π := Real.pi_pos
  have hx1 : -1 ≤ x := neg_le_of_abs_le hx
  have hx2 : x ≤ 1 := le_of_abs_le hx
  set v : ℝ := Real.arccos x with hvdef
  have hv0 : 0 ≤ v := Real.arccos_nonneg x
  have hv1 : v ≤ π := Real.arccos_le_pi x
  have hcv : Real.cos v = x := Real.cos_arccos hx1 hx2
  have h1 := abs_cos_sub_cos_ge hu0 hu1 hv0 hv1
  rw [hcv] at h1
  have h2 : Real.sqrt (2 * (1 - |x|)) ≤ min v (π - v) := by
    have := sqrt_two_mul_one_sub_abs_cos_le_min hv0 hv1
    rwa [hcv] at this
  have h3 : 2 / π ^ 2 * Real.sqrt (2 * (1 - |x|)) * |u - v| ≤ |Real.cos u - x| := by
    refine le_trans ?_ h1
    gcongr
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ π ^ 2 / 2)
  have heq : π ^ 2 / 2 * (2 / π ^ 2 * Real.sqrt (2 * (1 - |x|)) * |u - v|)
      = Real.sqrt (2 * (1 - |x|)) * |u - v| := by
    field_simp
  rwa [heq] at h4

/-- `eq:mobius-root-phase-estimate` in the form the proof uses it: with `𝔠(x) = cos u` and the
bound `|𝔠(x) - x| ≤ K(1 - |x|)` of `eq:mobius-cos`, the phase satisfies
`|u - arccos x| ≤ (π²√2/4)·K·√(1-|x|)`.  The `√(1-|x|)` on the right is what
`1 - |x| ≤ 1 - x²` converts to the paper's `√(1-x²)`; at `|x| = 1` both sides vanish.  Note
the exponent: the input `eq:mobius-cos` carries `1 - |x|` to the first power, and it is the
division by `√(2(1-|x|))` that halves it. -/
theorem phase_estimate_of_cos_bound {u x K : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ π) (hx : |x| < 1)
    (h : |Real.cos u - x| ≤ K * (1 - |x|)) :
    |u - Real.arccos x| ≤ π ^ 2 * Real.sqrt 2 / 4 * K * Real.sqrt (1 - |x|) := by
  have hpi : 0 < π := Real.pi_pos
  have hd : 0 < Real.sqrt (1 - |x|) := Real.sqrt_pos.mpr (by linarith)
  have hd2 : Real.sqrt (1 - |x|) ^ 2 = 1 - |x| := Real.sq_sqrt (by linarith)
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hss : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsplit : Real.sqrt (2 * (1 - |x|)) = Real.sqrt 2 * Real.sqrt (1 - |x|) :=
    Real.sqrt_mul (by norm_num) _
  have hmain := phase_estimate hu0 hu1 (le_of_lt hx)
  rw [hsplit] at hmain
  have hmain' : Real.sqrt 2 * Real.sqrt (1 - |x|) * |u - Real.arccos x|
      ≤ π ^ 2 / 2 * (K * (1 - |x|)) := by
    refine hmain.trans ?_
    gcongr
  have hpos : (0 : ℝ) < Real.sqrt 2 * Real.sqrt (1 - |x|) := by positivity
  refine le_of_mul_le_mul_left (hmain'.trans (le_of_eq ?_)) hpos
  linear_combination (-(π ^ 2 * K / 4) * Real.sqrt (1 - |x|) ^ 2) * hss
    + (-(π ^ 2 * K / 2)) * hd2

/-! ### `eq:mobius-cos`: integrating the derivative bound

The paper obtains `eq:mobius-cos` from `𝔠' - 1 = O(E^{1/2})` by integrating from the nearer
endpoint.  That is the mean value theorem applied to `x ↦ 𝔠(x) - x`. -/

/-- Integration from the right endpoint: if `|f' - 1| ≤ ε` on `[-1,1]` and `f 1 = 1`, then
`|f x - x| ≤ ε(1 - x)`. -/
theorem abs_sub_le_of_deriv_sub_one_le_right {f f' : ℝ → ℝ} {ε : ℝ}
    (hf : ∀ z ∈ Set.Icc (-1 : ℝ) 1, HasDerivWithinAt f (f' z) (Set.Icc (-1 : ℝ) 1) z)
    (hb : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |f' z - 1| ≤ ε) (h1 : f 1 = 1) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) : |f x - x| ≤ ε * (1 - x) := by
  have hg : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivWithinAt (fun y => f y - y) (f' z - 1) (Set.Icc (-1 : ℝ) 1) z := by
    intro z hz
    have hid : HasDerivWithinAt (fun y : ℝ => y) (1 : ℝ) (Set.Icc (-1 : ℝ) 1) z :=
      hasDerivWithinAt_id z _
    exact (hf z hz).sub hid
  have hbound : ∀ z ∈ Set.Icc (-1 : ℝ) 1, ‖f' z - 1‖ ≤ ε := by
    intro z hz; rw [Real.norm_eq_abs]; exact hb z hz
  have h1mem : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_refl 1⟩
  have key := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hg hbound
    h1mem hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, h1] at key
  have hxle : x ≤ 1 := hx.2
  rw [show (1 : ℝ) - 1 = 0 by ring, sub_zero, abs_of_nonpos (by linarith : x - (1 : ℝ) ≤ 0)] at key
  calc |f x - x| ≤ ε * -(x - 1) := key
    _ = ε * (1 - x) := by ring

/-- Integration from the left endpoint: if `|f' - 1| ≤ ε` on `[-1,1]` and `f (-1) = -1`, then
`|f x - x| ≤ ε(1 + x)`. -/
theorem abs_sub_le_of_deriv_sub_one_le_left {f f' : ℝ → ℝ} {ε : ℝ}
    (hf : ∀ z ∈ Set.Icc (-1 : ℝ) 1, HasDerivWithinAt f (f' z) (Set.Icc (-1 : ℝ) 1) z)
    (hb : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |f' z - 1| ≤ ε) (h1 : f (-1) = -1) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) : |f x - x| ≤ ε * (1 + x) := by
  have hg : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivWithinAt (fun y => f y - y) (f' z - 1) (Set.Icc (-1 : ℝ) 1) z := by
    intro z hz
    have hid : HasDerivWithinAt (fun y : ℝ => y) (1 : ℝ) (Set.Icc (-1 : ℝ) 1) z :=
      hasDerivWithinAt_id z _
    exact (hf z hz).sub hid
  have hbound : ∀ z ∈ Set.Icc (-1 : ℝ) 1, ‖f' z - 1‖ ≤ ε := by
    intro z hz; rw [Real.norm_eq_abs]; exact hb z hz
  have h1mem : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_refl _, by norm_num⟩
  have key := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hg hbound
    h1mem hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, h1] at key
  have hxge : -1 ≤ x := hx.1
  rw [show (-1 : ℝ) - -1 = 0 by ring, sub_zero,
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ x - -1)] at key
  calc |f x - x| ≤ ε * (x - -1) := key
    _ = ε * (1 + x) := by ring

/-- `eq:mobius-cos`: integrating `|𝔠' - 1| ≤ ε` from the nearer of the two endpoints, where
`𝔠(±1) = ±1`, gives `|𝔠(x) - x| ≤ ε(1 - |x|)`.  With `ε = O(E^{1/2})` from
`eq:mobius-symmetric-bounds` this is the first estimate of `eq:mobius-cos`. -/
theorem abs_sub_le_of_deriv_sub_one_le {f f' : ℝ → ℝ} {ε : ℝ}
    (hf : ∀ z ∈ Set.Icc (-1 : ℝ) 1, HasDerivWithinAt f (f' z) (Set.Icc (-1 : ℝ) 1) z)
    (hb : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |f' z - 1| ≤ ε) (hp : f 1 = 1) (hm : f (-1) = -1)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : |f x - x| ≤ ε * (1 - |x|) := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
    exact abs_sub_le_of_deriv_sub_one_le_right hf hb hp hx
  · rw [abs_of_nonpos h, sub_neg_eq_add]
    exact abs_sub_le_of_deriv_sub_one_le_left hf hb hm hx

/-! ### `lem:mobius-quadratic-packet`: the switching set is the interval its endpoints bound

The lemma's last clause is closed by a bookkeeping step over the rigidity inputs, and it is that
step which turns them into the identification.  The paper's argument produces three facts about
`Σ₁ ∩ (0,1)`, the set of parameters at which the two modulus-smallest zeros of `H_p` tie: it is
**open**, because the ordered moduli are continuous and a tie off a double zero forces a nonreal
conjugate pair (`lem:circular-rigidity`); its **relative boundary in `(0,1)` lies in `{p_-, p_+}`**,
because a boundary point is a real double zero, hence a critical point of `f` of radial rank one
(`lem:radial-rank`), and each of the two admissible gaps carries at most one (`lem:pick-rigidity`);
and it **avoids a neighborhood of each endpoint** of `(0,1)`, because `α₁, β₁ ≥ δ` while every
residual zero or pole has modulus at least `E^{-1}`.

`eq_Ioo_of_frontier_subset_pair` is the deduction: those three facts force the set to be
`(p_-, p_+)` exactly, so the switching set is `[p_-, p_+]`.  Nothing about `H_p` enters — it is a
statement about subsets of `(0,1)`, which is why it is provable here while its three inputs are
not (see the module's **Scope**).
-/

section SwitchingInterval

open Set

/-- Through a point of a set open in `(0,1)` and avoiding a neighborhood of `0`, the set extends
leftward to a relative boundary point of `(0,1)`. -/
private theorem exists_left_endpoint {U : Set ℝ} (hU : IsOpen U) (hsub : U ⊆ Ioo 0 1) {ε : ℝ}
    (hε : 0 < ε) (hlow : ∀ y ∈ Ioo 0 ε, y ∉ U) {x : ℝ} (hx : x ∈ U) :
    ∃ a, a ∈ frontier U ∧ a ∈ Ioo 0 1 ∧ a < x ∧ Ioc a x ⊆ U := by
  have hx01 := hsub hx
  set S : Set ℝ := Iic x ∩ Uᶜ with hSdef
  have h0S : (0 : ℝ) ∈ S := ⟨hx01.1.le, fun h => absurd (hsub h).1 (lt_irrefl 0)⟩
  have hScl : IsClosed S := isClosed_Iic.inter hU.isClosed_compl
  have hbdd : BddAbove S := ⟨x, fun _ hy => hy.1⟩
  set a : ℝ := sSup S with hadef
  have haS : a ∈ S := hScl.csSup_mem ⟨0, h0S⟩ hbdd
  have hax : a ≤ x := haS.1
  have hanU : a ∉ U := haS.2
  have haltx : a < x := lt_of_le_of_ne hax fun h => hanU (h ▸ hx)
  have hIoc : Ioc a x ⊆ U := by
    intro y hy
    by_contra hyU
    exact absurd (le_csSup hbdd ⟨hy.2, hyU⟩) (not_le.mpr hy.1)
  have ha0le : (0 : ℝ) ≤ a := by rw [hadef]; exact le_csSup hbdd h0S
  have ha0 : 0 < a := by
    rcases ha0le.lt_or_eq with h | h
    · exact h
    · exfalso
      have hy0 : 0 < min x (ε / 2) := lt_min hx01.1 (by linarith)
      refine hlow (min x (ε / 2)) ⟨hy0, lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩ ?_
      exact hIoc ⟨by rw [← h]; exact hy0, min_le_left _ _⟩
  have haclos : a ∈ closure U := by
    have h1 : Icc a x ⊆ closure U := by
      rw [← closure_Ioc haltx.ne]
      exact closure_mono hIoc
    exact h1 ⟨le_rfl, hax⟩
  exact ⟨a, by rw [hU.frontier_eq]; exact ⟨haclos, hanU⟩,
    ⟨ha0, haltx.trans hx01.2⟩, haltx, hIoc⟩

/-- Through a point of a set open in `(0,1)` and avoiding a neighborhood of `1`, the set extends
rightward to a relative boundary point of `(0,1)`. -/
private theorem exists_right_endpoint {U : Set ℝ} (hU : IsOpen U) (hsub : U ⊆ Ioo 0 1) {ε : ℝ}
    (hε : 0 < ε) (hhigh : ∀ y ∈ Ioo (1 - ε) 1, y ∉ U) {x : ℝ} (hx : x ∈ U) :
    ∃ b, b ∈ frontier U ∧ b ∈ Ioo 0 1 ∧ x < b ∧ Ico x b ⊆ U := by
  have hx01 := hsub hx
  set S : Set ℝ := Ici x ∩ Uᶜ with hSdef
  have h1S : (1 : ℝ) ∈ S := ⟨hx01.2.le, fun h => absurd (hsub h).2 (lt_irrefl 1)⟩
  have hScl : IsClosed S := isClosed_Ici.inter hU.isClosed_compl
  have hbdd : BddBelow S := ⟨x, fun _ hy => hy.1⟩
  set b : ℝ := sInf S with hbdef
  have hbS : b ∈ S := hScl.csInf_mem ⟨1, h1S⟩ hbdd
  have hxb : x ≤ b := hbS.1
  have hbnU : b ∉ U := hbS.2
  have hxltb : x < b := lt_of_le_of_ne hxb fun h => hbnU (h ▸ hx)
  have hIco : Ico x b ⊆ U := by
    intro y hy
    by_contra hyU
    exact absurd (csInf_le hbdd ⟨hy.1, hyU⟩) (not_le.mpr hy.2)
  have hb1le : b ≤ 1 := by rw [hbdef]; exact csInf_le hbdd h1S
  have hb1 : b < 1 := by
    rcases hb1le.lt_or_eq with h | h
    · exact h
    · exfalso
      have hy1 : max x (1 - ε / 2) < 1 := max_lt hx01.2 (by linarith)
      refine hhigh (max x (1 - ε / 2))
        ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), hy1⟩ ?_
      exact hIco ⟨le_max_left _ _, by rw [h]; exact hy1⟩
  have hbclos : b ∈ closure U := by
    have h1 : Icc x b ⊆ closure U := by
      rw [← closure_Ico hxltb.ne]
      exact closure_mono hIco
    exact h1 ⟨hxb, le_rfl⟩
  exact ⟨b, by rw [hU.frontier_eq]; exact ⟨hbclos, hbnU⟩,
    ⟨hx01.1.trans hxltb, hb1⟩, hxltb, hIco⟩

/-- **The closing step of `lem:mobius-quadratic-packet`'s switching clause.**  A nonempty set
open in `(0,1)`, avoiding a neighborhood of each endpoint of `(0,1)`, and whose relative boundary
inside `(0,1)` is contained in `{p_-, p_+}` with `p_- < p_+`, is exactly `(p_-, p_+)`.

Both smallness hypotheses are needed: without them `(0, p_-)` and `(p_+, 1)` satisfy everything
else. -/
theorem eq_Ioo_of_frontier_subset_pair {U : Set ℝ} {pm pp ε : ℝ} (hpmpp : pm < pp)
    (hU : IsOpen U) (hsub : U ⊆ Ioo 0 1) (hne : U.Nonempty) (hε : 0 < ε)
    (hlow : ∀ y ∈ Ioo 0 ε, y ∉ U) (hhigh : ∀ y ∈ Ioo (1 - ε) 1, y ∉ U)
    (hfr : ∀ y ∈ frontier U, y ∈ Ioo 0 1 → y = pm ∨ y = pp) :
    U = Ioo pm pp := by
  have key : ∀ x ∈ U, x ∈ Ioo pm pp ∧ Ioo pm pp ⊆ U := by
    intro x hx
    obtain ⟨a, hafr, ha01, hax, hIoc⟩ := exists_left_endpoint hU hsub hε hlow hx
    obtain ⟨b, hbfr, hb01, hxb, hIco⟩ := exists_right_endpoint hU hsub hε hhigh hx
    have hab : a < b := hax.trans hxb
    have hkey : a = pm ∧ b = pp := by
      rcases hfr a hafr ha01 with ha | ha <;> rcases hfr b hbfr hb01 with hb | hb
      · exact absurd hab (by rw [ha, hb]; exact lt_irrefl pm)
      · exact ⟨ha, hb⟩
      · exact absurd hab (by rw [ha, hb]; exact asymm hpmpp)
      · exact absurd hab (by rw [ha, hb]; exact lt_irrefl pp)
    obtain ⟨ha, hb⟩ := hkey
    subst ha
    subst hb
    refine ⟨⟨hax, hxb⟩, fun y hy => ?_⟩
    rcases le_or_gt y x with h | h
    · exact hIoc ⟨hy.1, h⟩
    · exact hIco ⟨h.le, hy.2⟩
  obtain ⟨x, hx⟩ := hne
  exact Set.Subset.antisymm (fun y hy => (key y hy).1) (key x hx).2

/-- The hypotheses are jointly satisfiable, and the conclusion is what it says: `U = (1/4, 1/2)`
against `p_- = 1/4`, `p_+ = 1/2` and `ε = 1/8`. -/
example : Ioo (1 / 4 : ℝ) (1 / 2) = Ioo (1 / 4 : ℝ) (1 / 2) := by
  refine eq_Ioo_of_frontier_subset_pair (by norm_num) isOpen_Ioo
    (Ioo_subset_Ioo (by norm_num) (by norm_num)) ⟨3 / 8, by norm_num⟩ (by norm_num : (0:ℝ) < 1/8)
    (fun y hy hyU => by simp only [mem_Ioo] at hy hyU; linarith [hyU.1])
    (fun y hy hyU => by simp only [mem_Ioo] at hy hyU; linarith [hyU.2])
    (fun y hy _ => ?_)
  rw [frontier_Ioo (by norm_num : (1 / 4 : ℝ) < 1 / 2)] at hy
  simpa using hy

end SwitchingInterval

end NewtonBoundary
