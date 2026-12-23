import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Substitution
import EdreiRecon.LagrangeInversion

/-!
# The exponential transform and reconstruction from the moment sequence

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §3.3 «Explicit inverse
reconstruction» (`subsec:scalar-reconstruction`, `thm:reconstruction`,
`cor:variance-defect`) and §4.1 (`eq:direct-Pick-test`).

The transform `Ξ_μ(w) = w exp{-∫log(1-wp) dμ(p)}` of `eq:Xi-mu` is analytic in
appearance, but everything `thm:reconstruction` asks of it is an identity of formal power
series in the moment sequence `m_ℓ = ∫p^ℓ dμ(p)`.  Writing
`L(w) = -∫log(1-wp)dμ(p) = Σ_{ℓ≥1} m_ℓ w^ℓ/ℓ` and `M(w) = ∫dμ(p)/(1-wp) = Σ_{ℓ≥0} m_ℓ w^ℓ`,
this file works with `lser`, `mser` and `xi = X * exp(L)` over an arbitrary commutative
ℚ-algebra and an arbitrary sequence `m`.

What is proved:

* `X_mul_derivative_lser`: `w L'(w) = M(w) - m_0`, unconditionally;
* `X_mul_derivative_xi`: `w Ξ'(w) = M(w) Ξ(w)`, the engine of `thm:reconstruction`,
  stated multiplicatively so that no division occurs;
* `eq_of_logDeriv_eq`: two series with the same `w F'/F` and the same coefficient of `w`
  are equal — the uniqueness step the paper's proof compresses into "both have derivative
  one at the origin";
* `xi_eq_smul`, `xi_eq_smul_substInv`: `eq:Xi-chi`, `Ξ_μ = d_1 χ`;
* `substInv_xi`, `reconstruct_symbol`: `eq:reconstruct-symbol`,
  `1 - Ξ_μ^{⟨-1⟩}(u) = f(u/d_1)`, with the dilation realized as `rescale`;
* `rescale_eq_rescale_of_xi_eq` and `rescale_normalized`: the two directions of
  `eq:rigidity-equivalence`;
* `variance_defect` and `variance_defect_field`: `cor:variance-defect`,
  `m_1 = d_2/d_1²`, `m_2 = (3d_2² - 2d_1d_3)/d_1⁴`, `Var = 2(d_2² - d_1d_3)/d_1⁴`;
* `direct_pick_test`: `eq:direct-Pick-test`, `(1-w) M_μ(w) R_μ(Ξ_μ(w)) = w`, and
  `direct_pick_test_of_moments`, which discharges its hypotheses for every `m` with
  `m_0 = 1`;
* `eq_substInvOfIsUnit`, `substInvOfIsUnit_substInvOfIsUnit`,
  `substInvOfIsUnit_substInv_xi`: compositional inversion is an involution, which
  exhibits the hypothesis of `xi_eq_smul_substInv` and `reconstruct_symbol` as
  satisfiable rather than vacuous.

Those results carry a hypothesis `X · d⁄dX χ = mser m · χ`, which states the reconstruction
for a germ already known to have `m` as its logarithmic-derivative sequence.  The section
`Moments` discharges it: with `m` computed from the germ by `eq:moments`,
`m_ℓ = [t^ℓ](t/h)^ℓ`, the second form of `eq:moments` proved by Lagrange–Bürmann inversion
in `LagrangeInversion` gives `lser m = log(d₁χ(w)/w)`, hence

* `lser_moments`, `X_mul_derivative_chi`: the hypothesis, as a theorem about `h`;
* `xi_moments_eq_smul`, `reconstruct_symbol_of_moments`: `eq:Xi-chi` and
  `eq:reconstruct-symbol` with no hypothesis on `m` beyond `h = X · hQ` with `hQ` a unit.

The analytic layer, for `μ` a probability measure carried by `[0,1]`:

* `integrable_inv_one_sub_mul_ofReal`, `continuousAt_mTransform`: `M_μ(w) = ∫dμ(p)/(1-wp)`
  is defined and continuous on the open unit disc;
* `hasSum_mTransform`: its Taylor coefficients there are the Hausdorff moments of
  `eq:moments`, which is what licenses reading `mser m` as `M_μ`;
* `hasDerivAt_integral_log`, `mul_deriv_xiTransform`: differentiation under the integral
  sign for `eq:Xi-mu`, giving `w Ξ_μ'(w) = M_μ(w) Ξ_μ(w)` — the analytic counterpart of
  `X_mul_derivative_xi`;
* `xiTransform_dirac`, `mul_deriv_xiTransform_dirac`: the closed forms at `μ = δ_c`.

Not formalized on the analytic side: that `Ξ_μ` is injective near the origin, and hence
that the compositional inverse appearing in `eq:reconstruct-symbol` is an analytic
function rather than a formal series.

Sorry-free.
-/

namespace EdreiRecon

open PowerSeries

/-! ## The formal transform -/

section Formal

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- `L_μ(w) = -∫ log(1-wp) dμ(p) = Σ_{ℓ≥1} (m_ℓ/ℓ) w^ℓ`. -/
noncomputable def lser (m : ℕ → A) : A⟦X⟧ :=
  mk fun l => if l = 0 then 0 else algebraMap ℚ A ((l : ℚ)⁻¹) * m l

/-- `M_μ(w) = ∫ dμ(p)/(1-wp) = Σ_{ℓ≥0} m_ℓ w^ℓ`, the moment transform of
`eq:M-transform`. -/
def mser (m : ℕ → A) : A⟦X⟧ := mk m

/-- The exponential factor `exp(L_μ)` of `eq:Xi-mu`. -/
noncomputable def xiExp (m : ℕ → A) : A⟦X⟧ := (exp A).subst (lser m)

/-- `Ξ_μ(w) = w exp(L_μ(w))` of `eq:Xi-mu`, as a formal series in the moments. -/
noncomputable def xi (m : ℕ → A) : A⟦X⟧ := X * xiExp m

@[simp] theorem coeff_lser (m : ℕ → A) (l : ℕ) :
    coeff l (lser m) = if l = 0 then 0 else algebraMap ℚ A ((l : ℚ)⁻¹) * m l :=
  coeff_mk _ _

omit [Algebra ℚ A] in
@[simp] theorem coeff_mser (m : ℕ → A) (l : ℕ) : coeff l (mser m) = m l := coeff_mk _ _

omit [Algebra ℚ A] in
@[simp] theorem constantCoeff_mser (m : ℕ → A) : constantCoeff (mser m) = m 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_mser]

@[simp] theorem constantCoeff_lser (m : ℕ → A) : constantCoeff (lser m) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_lser, ite_eq_left rfl]

theorem hasSubst_lser (m : ℕ → A) : HasSubst (lser m) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_lser m)

@[simp] theorem constantCoeff_xiExp (m : ℕ → A) : constantCoeff (xiExp m) = 1 := by
  have hs := hasSubst_lser m
  have h0 : constantCoeff ((exp A - 1 : A⟦X⟧).subst (lser m)) = 0 :=
    constantCoeff_subst_eq_zero (constantCoeff_lser m) _ (by simp)
  rw [subst_sub hs, ← coe_substAlgHom hs, map_one, coe_substAlgHom hs] at h0
  rw [map_sub, map_one, sub_eq_zero] at h0
  exact h0

theorem isUnit_xiExp (m : ℕ → A) : IsUnit (xiExp m) :=
  isUnit_iff_constantCoeff.mpr (by simp)

@[simp] theorem constantCoeff_xi (m : ℕ → A) : constantCoeff (xi m) = 0 := by
  simp [xi]

theorem hasSubst_xi (m : ℕ → A) : HasSubst (xi m) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_xi m)

@[simp] theorem coeff_one_xi (m : ℕ → A) : coeff 1 (xi m) = 1 := by
  rw [xi, show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_xiExp]

theorem isUnit_coeff_one_xi (m : ℕ → A) : IsUnit (coeff 1 (xi m)) := by
  rw [coeff_one_xi]; exact isUnit_one

/-- Chain rule for the exponential factor: `(exp L)' = (exp L) L'`. -/
theorem derivative_xiExp (m : ℕ → A) :
    d⁄dX (xiExp m) = xiExp m * d⁄dX (lser m) := by
  rw [xiExp, derivative_subst (hasSubst_lser m), derivative_exp]

/-- In a ℚ-algebra a nonzero natural number is a unit. -/
theorem isUnit_natCast {k : ℕ} (hk : k ≠ 0) : IsUnit ((k : ℕ) : A) := by
  rw [show ((k : ℕ) : A) = algebraMap ℚ A (k : ℚ) from (map_natCast _ _).symm]
  exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hk)).map _

/-- **(1a)**  `w L_μ'(w) = M_μ(w) - m_0`.  Stated for an arbitrary sequence `m`, with no
normalization. -/
theorem X_mul_derivative_lser (m : ℕ → A) :
    X * d⁄dX (lser m) = mser m - C (m 0) := by
  ext n
  cases n with
  | zero => simp
  | succ k =>
    rw [coeff_succ_X_mul, coeff_derivative, coeff_lser, ite_eq_right (Nat.succ_ne_zero k),
      map_sub, coeff_mser, coeff_C, ite_eq_right (Nat.succ_ne_zero k), sub_zero]
    have hne : (((k + 1 : ℕ) : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hcast : algebraMap ℚ A (((k + 1 : ℕ) : ℚ)) = (k : A) + 1 := by
      rw [map_natCast]; push_cast; ring
    have hinv : algebraMap ℚ A (((k + 1 : ℕ) : ℚ)⁻¹) * ((k : A) + 1) = 1 := by
      rw [← hcast, ← map_mul, inv_mul_cancel₀ hne, map_one]
    linear_combination m (k + 1) * hinv

/-- **(1b)**  The logarithmic-derivative identity of `thm:reconstruction`:
`w Ξ_μ'(w) = M_μ(w) Ξ_μ(w)`, stated multiplicatively. -/
theorem X_mul_derivative_xi {m : ℕ → A} (hm : m 0 = 1) :
    X * d⁄dX (xi m) = mser m * xi m := by
  have hL : X * d⁄dX (lser m) = mser m - 1 := by
    rw [X_mul_derivative_lser, hm, map_one]
  have hD : d⁄dX (xi m) = X * (xiExp m * d⁄dX (lser m)) + xiExp m := by
    rw [xi, (derivative (R := A)).leibniz, derivative_xiExp, derivative_X, smul_eq_mul, smul_eq_mul,
      mul_one]
  rw [hD, xi]
  linear_combination (X * xiExp m) * hL

omit [Algebra ℚ A] in
/-- The coefficient recursion carried by `w F'(w) = M(w) F(w)`. -/
theorem coeff_natCast_mul_of_logDeriv {m : ℕ → A} {F : A⟦X⟧}
    (hF : X * d⁄dX F = mser m * F) (n : ℕ) :
    (n : A) * coeff n F = ∑ p ∈ Finset.antidiagonal n, m p.1 * coeff p.2 F := by
  have h : coeff n (X * d⁄dX F) = ∑ p ∈ Finset.antidiagonal n, m p.1 * coeff p.2 F := by
    rw [hF, coeff_mul]
    exact Finset.sum_congr rfl fun p _ => by rw [coeff_mser]
  rw [← h]
  cases n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, coeff_zero_eq_constantCoeff_apply, map_mul,
      constantCoeff_X, zero_mul]
  | succ k => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

/-- **Uniqueness.**  Two power series with the same `w F'(w)/F(w)` and the same coefficient
of `w` are equal.  This is the step `thm:reconstruction` compresses into "both have
derivative one at the origin"; the coefficient of `w` is the only free datum because the
recursion of `coeff_natCast_mul_of_logDeriv` degenerates exactly at `n = 1`. -/
theorem eq_of_logDeriv_eq {m : ℕ → A} (hm : m 0 = 1) {F G : A⟦X⟧}
    (hF : X * d⁄dX F = mser m * F) (hG : X * d⁄dX G = mser m * G)
    (h1 : coeff 1 F = coeff 1 G) : F = G := by
  have hH : X * d⁄dX (F - G) = mser m * (F - G) := by
    rw [map_sub, mul_sub, mul_sub, hF, hG]
  have key : ∀ n, coeff n (F - G) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have hrec := coeff_natCast_mul_of_logDeriv hH n
      have hsum : ∑ p ∈ Finset.antidiagonal n, m p.1 * coeff p.2 (F - G)
          = m 0 * coeff n (F - G) := by
        refine Finset.sum_eq_single (0, n) ?_ ?_
        · rintro ⟨i, j⟩ hij hne
          have hij' : i + j = n := Finset.mem_antidiagonal.mp hij
          have hj : j < n := by
            rcases Nat.lt_or_ge j n with h | h
            · exact h
            · exact absurd (by simp only [Prod.mk.injEq]; omega) hne
          rw [ih j hj, mul_zero]
        · intro h
          exact absurd (Finset.mem_antidiagonal.mpr (zero_add n)) h
      rw [hsum, hm, one_mul] at hrec
      match n with
      | 0 => simpa using hrec.symm
      | 1 => rw [map_sub, h1, sub_self]
      | (k + 2) =>
        have hu : IsUnit (((k + 1 : ℕ) : A)) := isUnit_natCast (by omega)
        refine hu.mul_left_cancel ?_
        push_cast at hrec ⊢
        linear_combination hrec
  simp only [map_sub, sub_eq_zero] at key
  exact PowerSeries.ext key

/-- **(1c), `eq:Xi-chi`.**  If `χ` satisfies the same logarithmic-derivative equation and
`d₁ χ` has coefficient one at `w`, then `Ξ_μ = d₁ χ`. -/
theorem xi_eq_smul {m : ℕ → A} (hm : m 0 = 1) {χ : A⟦X⟧} {d₁ : A}
    (hχ : X * d⁄dX χ = mser m * χ) (h1 : d₁ * coeff 1 χ = 1) :
    xi m = d₁ • χ := by
  refine eq_of_logDeriv_eq hm (X_mul_derivative_xi hm) ?_ ?_
  · rw [Derivation.map_smul, mul_smul_comm, hχ, mul_smul_comm]
  · rw [coeff_one_xi, coeff_smul, smul_eq_mul, h1]

/-- **`eq:Xi-chi`** with `χ` the compositional inverse of the germ `h`: `Ξ_μ = d₁ χ_f`,
`d₁ = [t] h`. -/
theorem xi_eq_smul_substInv {m : ℕ → A} (hm : m 0 = 1) {h : A⟦X⟧}
    (hu : IsUnit (coeff 1 h))
    (hχ : X * d⁄dX (h.substInvOfIsUnit hu) = mser m * (h.substInvOfIsUnit hu)) :
    xi m = coeff 1 h • h.substInvOfIsUnit hu := by
  refine xi_eq_smul hm hχ ?_
  rw [coeff_one_substInvOfIsUnit]
  calc coeff 1 h * ((hu.unit⁻¹ : Aˣ) : A)
      = ((hu.unit : Aˣ) : A) * ((hu.unit⁻¹ : Aˣ) : A) := by rw [hu.unit_spec]
    _ = 1 := Units.mul_inv _

/-! ## Compositional inversion and the reconstructed symbol -/

omit [Algebra ℚ A] in
/-- A right compositional inverse is *the* compositional inverse. -/
theorem eq_substInvOfIsUnit {P Q : A⟦X⟧} (hP : constantCoeff P = 0)
    (hu : IsUnit (coeff 1 P)) (hQ : HasSubst Q) (h : P.subst Q = X) :
    Q = P.substInvOfIsUnit hu := by
  have hPs : HasSubst P := HasSubst.of_constantCoeff_zero' hP
  have key := subst_comp_subst_apply hPs hQ (P.substInvOfIsUnit hu)
  rw [subst_substInvOfIsUnit_left P hP hu, subst_X hQ, h, X_subst] at key
  exact key

omit [Algebra ℚ A] in
theorem isUnit_coeff_one_substInvOfIsUnit {P : A⟦X⟧} (hu : IsUnit (coeff 1 P)) :
    IsUnit (coeff 1 (P.substInvOfIsUnit hu)) := by
  rw [coeff_one_substInvOfIsUnit]
  exact Units.isUnit _

omit [Algebra ℚ A] in
/-- Compositional inversion is an involution on germs with invertible linear term. -/
theorem substInvOfIsUnit_substInvOfIsUnit {P : A⟦X⟧} (hP : constantCoeff P = 0)
    (hu : IsUnit (coeff 1 P)) :
    (P.substInvOfIsUnit hu).substInvOfIsUnit (isUnit_coeff_one_substInvOfIsUnit hu) = P :=
  (eq_substInvOfIsUnit (P := P.substInvOfIsUnit hu) (Q := P)
    (constantCoeff_substInvOfIsUnit P hu) (isUnit_coeff_one_substInvOfIsUnit hu)
    (HasSubst.of_constantCoeff_zero' hP) (subst_substInvOfIsUnit_left P hP hu)).symm

/-- The hypothesis of `xi_eq_smul_substInv` is satisfiable for every moment sequence with
`m_0 = 1`: the germ `h = Ξ_μ^{⟨-1⟩}` has `Ξ_μ` for compositional inverse, and `Ξ_μ`
satisfies the equation by `X_mul_derivative_xi`.  So the conditional statements below are
not vacuous. -/
theorem substInvOfIsUnit_substInv_xi (m : ℕ → A) :
    ((xi m).substInvOfIsUnit (isUnit_coeff_one_xi m)).substInvOfIsUnit
        (isUnit_coeff_one_substInvOfIsUnit (isUnit_coeff_one_xi m)) = xi m :=
  substInvOfIsUnit_substInvOfIsUnit (constantCoeff_xi m) (isUnit_coeff_one_xi m)

/-- **`eq:reconstruct-symbol`, inverse form.**  `Ξ_μ^{⟨-1⟩}(u) = h(u/d₁)`: the
compositional inverse of `Ξ_μ` is the germ `h` with its argument dilated by `1/d₁`.
Dilation of the argument is `rescale`. -/
theorem substInv_xi {m : ℕ → A} (hm : m 0 = 1) {h : A⟦X⟧} (hh : constantCoeff h = 0)
    (hu : IsUnit (coeff 1 h)) {e : A} (he : e * coeff 1 h = 1)
    (hχ : X * d⁄dX (h.substInvOfIsUnit hu) = mser m * (h.substInvOfIsUnit hu)) :
    rescale e h = (xi m).substInvOfIsUnit (isUnit_coeff_one_xi m) := by
  have hhs : HasSubst h := HasSubst.of_constantCoeff_zero' hh
  have heX : HasSubst (e • X : A⟦X⟧) := HasSubst.smul_X' e
  have hre : constantCoeff (rescale e h) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply, hh]
  have hres : HasSubst (rescale e h) := HasSubst.of_constantCoeff_zero' hre
  refine eq_substInvOfIsUnit (constantCoeff_xi m) (isUnit_coeff_one_xi m) hres ?_
  rw [xi_eq_smul_substInv hm hu hχ, subst_smul hres, rescale_eq_subst,
    ← subst_comp_subst_apply hhs heX, subst_substInvOfIsUnit_left h hh hu, subst_X heX,
    smul_smul, mul_comm (coeff 1 h) e, he, one_smul]

/-- **`eq:reconstruct-symbol`.**  `f_μ(u) = 1 - Ξ_μ^{⟨-1⟩}(u) = f(u/d₁)`, where
`f = 1 - h`. -/
theorem reconstruct_symbol {m : ℕ → A} (hm : m 0 = 1) {h : A⟦X⟧} (hh : constantCoeff h = 0)
    (hu : IsUnit (coeff 1 h)) {e : A} (he : e * coeff 1 h = 1)
    (hχ : X * d⁄dX (h.substInvOfIsUnit hu) = mser m * (h.substInvOfIsUnit hu)) :
    1 - (xi m).substInvOfIsUnit (isUnit_coeff_one_xi m) = rescale e (1 - h) := by
  rw [map_sub, map_one, ← substInv_xi hm hh hu he hχ]

/-! ## Rigidity: `eq:rigidity-equivalence` -/

/-- **Injectivity.**  Two germs with the same moment sequence have the same normalized germ
`h(t/d₁)`: both `rescale`s are the compositional inverse of the common `Ξ_μ`. -/
theorem rescale_eq_rescale_of_xi_eq {m : ℕ → A} (hm : m 0 = 1)
    {h h' : A⟦X⟧} (hh : constantCoeff h = 0) (hh' : constantCoeff h' = 0)
    (hu : IsUnit (coeff 1 h)) (hu' : IsUnit (coeff 1 h'))
    {e e' : A} (he : e * coeff 1 h = 1) (he' : e' * coeff 1 h' = 1)
    (hχ : X * d⁄dX (h.substInvOfIsUnit hu) = mser m * (h.substInvOfIsUnit hu))
    (hχ' : X * d⁄dX (h'.substInvOfIsUnit hu') = mser m * (h'.substInvOfIsUnit hu')) :
    rescale e h = rescale e' h' := by
  rw [substInv_xi hm hh hu he hχ, substInv_xi hm hh' hu' he' hχ']

omit [Algebra ℚ A] in
/-- Dilation multiplies `d₁` by the dilation factor. -/
@[simp] theorem coeff_one_rescale (c : A) (h : A⟦X⟧) :
    coeff 1 (rescale c h) = c * coeff 1 h := by
  rw [coeff_rescale, pow_one]

omit [Algebra ℚ A] in
/-- **The converse.**  `rescale c` leaves the normalized germ fixed: dilating `h` by `c`
multiplies `d₁` by `c`, and the two normalizations agree. -/
theorem rescale_normalized {h : A⟦X⟧} {c d₁ e e' : A} (he : e * d₁ = 1)
    (he' : e' * (c * d₁) = 1) :
    rescale e' (rescale c h) = rescale e h := by
  have hce : c * e' = e := by
    calc c * e' = (c * e') * (d₁ * e) := by rw [mul_comm d₁ e, he, mul_one]
      _ = (e' * (c * d₁)) * e := by ring
      _ = e := by rw [he', one_mul]
  rw [rescale_rescale, hce]

/-! ## `eq:direct-Pick-test` -/

/-- `Ξ_μ` is a non-zero-divisor: it is `X` times a unit. -/
theorem xi_mul_cancel {m : ℕ → A} {F G : A⟦X⟧} (h : xi m * F = xi m * G) : F = G := by
  refine (isUnit_xiExp m).mul_left_cancel (X_mul_cancel ?_)
  rw [xi] at h
  linear_combination h

/-- **`eq:direct-Pick-test`.**  With `η` a right compositional inverse of `Ξ_μ` and `K` the
logarithmic derivative `-f_μ'/f_μ = η'/(1-η)` presented multiplicatively, the Pick germ
`R_μ = uK_μ` evaluated along `w ↦ Ξ_μ(w)` is `w/((1-w)M_μ(w))`.  Stated multiplicatively so
that no division occurs. -/
theorem direct_pick_test {m : ℕ → A} (hm : m 0 = 1) {η K : A⟦X⟧}
    (hη : η.subst (xi m) = X) (hK : K * (1 - η) = d⁄dX η) :
    (1 - X) * mser m * ((X * K).subst (xi m)) = X := by
  have hxs : HasSubst (xi m) := hasSubst_xi m
  have hchain : (d⁄dX η).subst (xi m) * d⁄dX (xi m) = 1 := by
    have hd := congrArg (d⁄dX) hη
    rwa [derivative_subst hxs, derivative_X] at hd
  have hsub : (1 - η : A⟦X⟧).subst (xi m) = 1 - X := by
    rw [subst_sub hxs, ← coe_substAlgHom hxs, map_one, coe_substAlgHom hxs, hη]
  have hKs : K.subst (xi m) * (1 - X) = (d⁄dX η).subst (xi m) := by
    rw [← hsub, ← subst_mul hxs, hK]
  have hXK : (X * K).subst (xi m) = xi m * K.subst (xi m) := by
    rw [subst_mul hxs, subst_X hxs]
  refine xi_mul_cancel (m := m) ?_
  have hstep : xi m * K.subst (xi m) * (1 - X) * (X * d⁄dX (xi m)) = X * xi m := by
    calc xi m * K.subst (xi m) * (1 - X) * (X * d⁄dX (xi m))
        = (X * xi m) * ((K.subst (xi m) * (1 - X)) * d⁄dX (xi m)) := by ring
      _ = (X * xi m) * ((d⁄dX η).subst (xi m) * d⁄dX (xi m)) := by rw [hKs]
      _ = X * xi m := by rw [hchain, mul_one]
  rw [X_mul_derivative_xi hm] at hstep
  rw [hXK]
  linear_combination hstep

/-- The hypotheses of `direct_pick_test` are satisfiable: `η` is the compositional inverse
of `Ξ_μ` and `K = η' (1-η)⁻¹`. -/
theorem direct_pick_test_of_moments {m : ℕ → A} (hm : m 0 = 1) :
    (1 - X) * mser m *
        ((X * (d⁄dX ((xi m).substInvOfIsUnit (isUnit_coeff_one_xi m)) *
          invOfUnit (1 - (xi m).substInvOfIsUnit (isUnit_coeff_one_xi m)) 1)).subst (xi m))
      = X := by
  set η := (xi m).substInvOfIsUnit (isUnit_coeff_one_xi m) with hηdef
  have hηc : constantCoeff η = 0 := by rw [hηdef]; exact constantCoeff_substInvOfIsUnit _ _
  have hcc : constantCoeff (1 - η) = ((1 : Aˣ) : A) := by
    rw [map_sub, map_one, hηc, sub_zero, Units.val_one]
  refine direct_pick_test (η := η) hm ?_ ?_
  · exact subst_substInvOfIsUnit_left (xi m) (constantCoeff_xi m) (isUnit_coeff_one_xi m)
  · have hinv : (1 - η) * invOfUnit (1 - η) 1 = 1 := mul_invOfUnit _ _ hcc
    calc d⁄dX η * invOfUnit (1 - η) 1 * (1 - η)
        = d⁄dX η * ((1 - η) * invOfUnit (1 - η) 1) := by ring
      _ = d⁄dX η := by rw [hinv, mul_one]

end Formal

/-! ## From the germ to its moments

`eq:moments` computes the moment sequence from the germ `h = 1 - f` alone, as
`m_ℓ = [t^ℓ](t/h(t))^ℓ`.  Feeding that sequence back through `lser` returns
`log(d_1χ(w)/w)`, where `χ` inverts `h` — this is the second form of `eq:moments`, proved
by Lagrange–Bürmann inversion in `LagrangeInversion`.  Consequently the hypothesis
`X · d⁄dX χ = mser m · χ` carried by the results above is a theorem about `h`, and
`eq:Xi-chi` and `eq:reconstruct-symbol` hold with no hypothesis on `m` at all. -/

section Moments

variable {A : Type*} [CommRing A] [Algebra ℚ A]
variable {hQ hQinv chiQ : A⟦X⟧} {d₁ : A}

/-- `m_ℓ = [t^ℓ](t/h(t))^ℓ` of `eq:moments`, where `h = X · hQ` and `hQinv` inverts `hQ`,
so that the formal quotient `t/h(t)` is the power series `hQinv`. -/
noncomputable def moments (hQinv : A⟦X⟧) (l : ℕ) : A := coeff l (hQinv ^ l)

omit [Algebra ℚ A] in
@[simp] theorem moments_zero (hQinv : A⟦X⟧) : moments hQinv 0 = 1 := by
  simp [moments]

omit [Algebra ℚ A] in
theorem constantCoeff_mul_eq_one (huv : hQ * hQinv = 1) (hd₁ : constantCoeff hQ = d₁) :
    d₁ * constantCoeff hQinv = 1 := by
  have h := congrArg constantCoeff huv
  rwa [map_mul, map_one, hd₁] at h

omit [Algebra ℚ A] in
theorem isUnit_coeff_one_X_mul (huv : hQ * hQinv = 1) (hd₁ : constantCoeff hQ = d₁) :
    IsUnit (coeff 1 (X * hQ : A⟦X⟧)) := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, hd₁]
  exact IsUnit.of_mul_eq_one _ (constantCoeff_mul_eq_one huv hd₁)

omit [Algebra ℚ A] in
/-- `χ'(0) = 1/d₁` for a compositional inverse `χ = X · chiQ` of `h = X · hQ`. -/
theorem constantCoeff_chiQ_mul (hchi2 : (X * hQ).subst (X * chiQ) = X)
    (hd₁ : constantCoeff hQ = d₁) : constantCoeff chiQ * d₁ = 1 := by
  have hs : HasSubst (X * chiQ : A⟦X⟧) := hasSubst_X_mul chiQ
  have h := hchi2
  rw [subst_mul hs, subst_X hs] at h
  have h' : chiQ * hQ.subst (X * chiQ) = 1 := by
    refine X_mul_cancel ?_
    rw [mul_one, ← mul_assoc]
    exact h
  have hc := congrArg constantCoeff h'
  rwa [map_mul, map_one, constantCoeff_subst_eq (by simp) hQ, hd₁] at hc

omit [Algebra ℚ A] in
theorem constantCoeff_C_mul_chiQ (hchi2 : (X * hQ).subst (X * chiQ) = X)
    (hd₁ : constantCoeff hQ = d₁) : constantCoeff (C d₁ * chiQ : A⟦X⟧) = 1 := by
  rw [map_mul, constantCoeff_C, mul_comm]
  exact constantCoeff_chiQ_mul hchi2 hd₁

/-- **`eq:moments`, second form, read back through `lser`.**  The series built from the
moments `m_ℓ = [t^ℓ](t/h)^ℓ` is exactly `log(d₁χ(w)/w)`. -/
theorem lser_moments (huv : hQ * hQinv = 1)
    (hchi1 : (X * chiQ).subst (X * hQ) = X) (hchi2 : (X * hQ).subst (X * chiQ) = X)
    (hd₁ : constantCoeff hQ = d₁) :
    lser (moments hQinv) = logOf (C d₁ * chiQ) := by
  haveI : IsAddTorsionFree A := IsAddTorsionFree.of_module_rat A
  have hF := constantCoeff_C_mul_chiQ hchi2 hd₁
  ext n
  cases n with
  | zero =>
    rw [coeff_lser, ite_eq_left rfl, coeff_zero_eq_constantCoeff_apply, constantCoeff_logOf hF]
  | succ k =>
    have hLB := nsmul_coeff_logOf_chi huv hchi1 hchi2 d₁ hd₁ k
    have hne : (((k + 1 : ℕ) : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hinv : algebraMap ℚ A (((k + 1 : ℕ) : ℚ)⁻¹) * ((k + 1 : ℕ) : A) = 1 := by
      rw [show ((k + 1 : ℕ) : A) = algebraMap ℚ A ((k + 1 : ℕ) : ℚ) from (map_natCast _ _).symm,
        ← map_mul, inv_mul_cancel₀ hne, map_one]
    rw [coeff_lser, ite_eq_right (Nat.succ_ne_zero k), moments, ← hLB, nsmul_eq_mul, ← mul_assoc,
      hinv, one_mul]

/-- **The logarithmic-derivative equation, for the compositional inverse of the germ.**
With `m` computed from `h` by `eq:moments`, the inverse `χ` of `h = X·hQ` satisfies
`w χ'(w) = M(w) χ(w)` — the hypothesis the reconstruction results above carry. -/
theorem X_mul_derivative_chi (huv : hQ * hQinv = 1)
    (hchi1 : (X * chiQ).subst (X * hQ) = X) (hchi2 : (X * hQ).subst (X * chiQ) = X)
    (hd₁ : constantCoeff hQ = d₁) :
    X * d⁄dX (X * chiQ) = mser (moments hQinv) * (X * chiQ) := by
  have hF := constantCoeff_C_mul_chiQ hchi2 hd₁
  have hΛ := lser_moments huv hchi1 hchi2 hd₁
  have hCe : (C (constantCoeff hQinv) : A⟦X⟧) * C d₁ = 1 := by
    rw [← map_mul, mul_comm, constantCoeff_mul_eq_one huv hd₁, map_one]
  have hlog : d⁄dX (logOf (C d₁ * chiQ)) * (C d₁ * chiQ) = C d₁ * d⁄dX chiQ := by
    rw [derivative_logOf_mul hF, Derivation.leibniz]
    simp [smul_eq_mul]
  have hcancel : d⁄dX (logOf (C d₁ * chiQ)) * chiQ = d⁄dX chiQ :=
    calc d⁄dX (logOf (C d₁ * chiQ)) * chiQ
        = (C (constantCoeff hQinv) * C d₁) * (d⁄dX (logOf (C d₁ * chiQ)) * chiQ) := by
          rw [hCe, one_mul]
      _ = C (constantCoeff hQinv) * (d⁄dX (logOf (C d₁ * chiQ)) * (C d₁ * chiQ)) := by ring
      _ = C (constantCoeff hQinv) * (C d₁ * d⁄dX chiQ) := by rw [hlog]
      _ = (C (constantCoeff hQinv) * C d₁) * d⁄dX chiQ := by ring
      _ = d⁄dX chiQ := by rw [hCe, one_mul]
  have hlser : X * d⁄dX (lser (moments hQinv)) = mser (moments hQinv) - 1 := by
    rw [X_mul_derivative_lser, moments_zero, map_one]
  calc X * d⁄dX (X * chiQ)
      = X * chiQ + X * (X * d⁄dX chiQ) := by rw [derivative_X_mul]; ring
    _ = X * chiQ + X * (X * (d⁄dX (logOf (C d₁ * chiQ)) * chiQ)) := by rw [hcancel]
    _ = (1 + X * d⁄dX (lser (moments hQinv))) * (X * chiQ) := by rw [hΛ]; ring
    _ = mser (moments hQinv) * (X * chiQ) := by rw [hlser]; ring

/-- **`eq:Xi-chi`, unconditionally.**  `Ξ_μ = d₁χ` for the moment sequence `eq:moments`
reads off the germ. -/
theorem xi_moments_eq_smul (huv : hQ * hQinv = 1)
    (hchi1 : (X * chiQ).subst (X * hQ) = X) (hchi2 : (X * hQ).subst (X * chiQ) = X)
    (hd₁ : constantCoeff hQ = d₁) :
    xi (moments hQinv) = d₁ • (X * chiQ) := by
  refine xi_eq_smul (moments_zero hQinv) (X_mul_derivative_chi huv hchi1 hchi2 hd₁) ?_
  rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply,
    mul_comm]
  exact constantCoeff_chiQ_mul hchi2 hd₁

/-- **`eq:reconstruct-symbol`, unconditionally.**  `1 - Ξ_μ^{⟨-1⟩}(u) = f(u/d₁)` where the
moments are computed from `h = 1 - f` by `eq:moments`. -/
theorem reconstruct_symbol_of_moments (huv : hQ * hQinv = 1)
    (hchi1 : (X * chiQ).subst (X * hQ) = X) (hchi2 : (X * hQ).subst (X * chiQ) = X)
    (hd₁ : constantCoeff hQ = d₁) {e : A} (he : e * d₁ = 1) :
    1 - (xi (moments hQinv)).substInvOfIsUnit (isUnit_coeff_one_xi _)
      = rescale e (1 - X * hQ) := by
  have hu : IsUnit (coeff 1 (X * hQ : A⟦X⟧)) := isUnit_coeff_one_X_mul huv hd₁
  have hc1 : coeff 1 (X * hQ : A⟦X⟧) = d₁ := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, hd₁]
  have hQeq : (X * chiQ : A⟦X⟧) = (X * hQ).substInvOfIsUnit hu :=
    eq_substInvOfIsUnit (by simp) hu (hasSubst_X_mul chiQ) hchi2
  refine reconstruct_symbol (moments_zero hQinv) (by simp) hu (by rw [hc1]; exact he) ?_
  rw [← hQeq]
  exact X_mul_derivative_chi huv hchi1 hchi2 hd₁

omit [Algebra ℚ A] in
/-- The germ's compositional inverse exists, so the hypotheses above are satisfiable. -/
theorem exists_reconstruct (hu : IsUnit (constantCoeff hQ)) :
    ∃ chiQ : A⟦X⟧, (X * chiQ).subst (X * hQ) = X ∧ (X * hQ).subst (X * chiQ) = X :=
  exists_compInverse hQ hu

end Moments

/-! ## `cor:variance-defect`

The moments of `eq:moments` are `m_ℓ = [t^ℓ](t/h)^ℓ` with `h = 1 - f` and
`f(t) = D(-t) = Σ d_n(-t)^n`, so `h = d_1t - d_2t^2 + d_3t^3 - ⋯`.  Writing `h = X hq` with
`hq` of constant term `d_1` makes `t/h` pole-free: `q hq = 1` gives `h^ℓ q^ℓ = X^ℓ`, so
`q^ℓ` *is* `(t/h)^ℓ` and `m_ℓ = [t^ℓ] q^ℓ`.  The formulas below need no ℚ-algebra: they are
polynomial identities in `d_2`, `d_3` and the inverse `e` of `d_1`. -/

section Variance

variable {A : Type*} [CommRing A]

/-- `t/h` is pole-free: with `h = X hq` and `q hq = 1`, `h^ℓ q^ℓ = X^ℓ`, so `q^ℓ` is the
series `(t/h)^ℓ` whose `ℓ`-th coefficient is `m_ℓ`. -/
theorem pow_mul_pow_eq_X_pow {h hq q : A⟦X⟧} (hh : h = X * hq) (hqq : q * hq = 1) (l : ℕ) :
    h ^ l * q ^ l = X ^ l := by
  rw [hh, mul_pow, mul_assoc, ← mul_pow, mul_comm hq q, hqq, one_pow, mul_one]

private theorem coeff_zero_mul' (φ ψ : A⟦X⟧) :
    coeff 0 (φ * ψ) = coeff 0 φ * coeff 0 ψ := by
  simp only [coeff_zero_eq_constantCoeff_apply, map_mul]

private theorem coeff_one_mul' (φ ψ : A⟦X⟧) :
    coeff 1 (φ * ψ) = coeff 0 φ * coeff 1 ψ + coeff 1 φ * coeff 0 ψ := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_one]

private theorem coeff_two_mul' (φ ψ : A⟦X⟧) :
    coeff 2 (φ * ψ)
      = coeff 0 φ * coeff 2 ψ + coeff 1 φ * coeff 1 ψ + coeff 2 φ * coeff 0 ψ := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]

variable {hq q : A⟦X⟧} {d₁ d₂ d₃ e : A}

/-- The constant term of the reciprocal germ is the inverse of `d₁`. -/
theorem coeff_zero_inv_germ (hqq : q * hq = 1) (h0 : coeff 0 hq = d₁) (he : e * d₁ = 1) :
    coeff 0 q = e := by
  have h : coeff 0 q * d₁ = 1 := by
    have h' := congrArg (coeff 0) hqq
    rwa [coeff_zero_mul', h0, coeff_zero_one] at h'
  calc coeff 0 q = coeff 0 q * (d₁ * e) := by rw [mul_comm d₁ e, he, mul_one]
    _ = coeff 0 q * d₁ * e := by ring
    _ = e := by rw [h, one_mul]

/-- `m₁ = d₂/d₁²` of `cor:variance-defect`, with `e` the inverse of `d₁`. -/
theorem coeff_one_inv_germ (hqq : q * hq = 1) (h0 : coeff 0 hq = d₁) (h1 : coeff 1 hq = -d₂)
    (he : e * d₁ = 1) : coeff 1 q = e ^ 2 * d₂ := by
  have hq0 : coeff 0 q = e := coeff_zero_inv_germ hqq h0 he
  have hone : coeff 1 (1 : A⟦X⟧) = 0 := by simp
  have h : e * -d₂ + coeff 1 q * d₁ = 0 := by
    have h' := congrArg (coeff 1) hqq
    rwa [coeff_one_mul', h0, h1, hq0, hone] at h'
  calc coeff 1 q = coeff 1 q * (d₁ * e) := by rw [mul_comm d₁ e, he, mul_one]
    _ = (e * -d₂ + coeff 1 q * d₁) * e + e ^ 2 * d₂ := by ring
    _ = e ^ 2 * d₂ := by rw [h, zero_mul, zero_add]

/-- The second coefficient of the reciprocal germ. -/
theorem coeff_two_inv_germ (hqq : q * hq = 1) (h0 : coeff 0 hq = d₁) (h1 : coeff 1 hq = -d₂)
    (h2 : coeff 2 hq = d₃) (he : e * d₁ = 1) :
    coeff 2 q = e ^ 3 * d₂ ^ 2 - e ^ 2 * d₃ := by
  have hq0 : coeff 0 q = e := coeff_zero_inv_germ hqq h0 he
  have hq1 : coeff 1 q = e ^ 2 * d₂ := coeff_one_inv_germ hqq h0 h1 he
  have htwo : coeff 2 (1 : A⟦X⟧) = 0 := by simp
  have h : e * d₃ + e ^ 2 * d₂ * -d₂ + coeff 2 q * d₁ = 0 := by
    have h' := congrArg (coeff 2) hqq
    rwa [coeff_two_mul', h0, h1, h2, hq0, hq1, htwo] at h'
  calc coeff 2 q = coeff 2 q * (d₁ * e) := by rw [mul_comm d₁ e, he, mul_one]
    _ = (e * d₃ + e ^ 2 * d₂ * -d₂ + coeff 2 q * d₁) * e
          + (e ^ 3 * d₂ ^ 2 - e ^ 2 * d₃) := by ring
    _ = e ^ 3 * d₂ ^ 2 - e ^ 2 * d₃ := by rw [h, zero_mul, zero_add]

/-- `m₂ = (3d₂² - 2d₁d₃)/d₁⁴` of `cor:variance-defect`, with `e` the inverse of `d₁`. -/
theorem coeff_two_sq_inv_germ (hqq : q * hq = 1) (h0 : coeff 0 hq = d₁)
    (h1 : coeff 1 hq = -d₂) (h2 : coeff 2 hq = d₃) (he : e * d₁ = 1) :
    coeff 2 (q ^ 2) = 3 * e ^ 4 * d₂ ^ 2 - 2 * e ^ 3 * d₃ := by
  have hq0 : coeff 0 q = e := coeff_zero_inv_germ hqq h0 he
  have hq1 : coeff 1 q = e ^ 2 * d₂ := coeff_one_inv_germ hqq h0 h1 he
  have hq2 : coeff 2 q = e ^ 3 * d₂ ^ 2 - e ^ 2 * d₃ := coeff_two_inv_germ hqq h0 h1 h2 he
  rw [pow_two, coeff_two_mul', hq0, hq1, hq2]
  ring

/-- **`cor:variance-defect`, `eq:variance-defect`.**  `Var(μ_f) = m₂ - m₁² =
2(d₂² - d₁d₃)/d₁⁴`, with `e` the inverse of `d₁`. -/
theorem variance_defect (hqq : q * hq = 1) (h0 : coeff 0 hq = d₁) (h1 : coeff 1 hq = -d₂)
    (h2 : coeff 2 hq = d₃) (he : e * d₁ = 1) :
    coeff 2 (q ^ 2) - (coeff 1 q) ^ 2 = 2 * e ^ 4 * (d₂ ^ 2 - d₁ * d₃) := by
  rw [coeff_two_sq_inv_germ hqq h0 h1 h2 he, coeff_one_inv_germ hqq h0 h1 he]
  calc 3 * e ^ 4 * d₂ ^ 2 - 2 * e ^ 3 * d₃ - (e ^ 2 * d₂) ^ 2
      = 2 * e ^ 4 * d₂ ^ 2 - 2 * e ^ 3 * d₃ * (e * d₁) := by rw [he]; ring
    _ = 2 * e ^ 4 * (d₂ ^ 2 - d₁ * d₃) := by ring

end Variance

section VarianceField

variable {K : Type*} [Field K]

/-- `cor:variance-defect` over a field, in the paper's displayed form. -/
theorem variance_defect_field {hq q : K⟦X⟧} (hqq : q * hq = 1) {d₁ d₂ d₃ : K}
    (hd₁ : d₁ ≠ 0) (h0 : coeff 0 hq = d₁) (h1 : coeff 1 hq = -d₂) (h2 : coeff 2 hq = d₃) :
    coeff 1 q = d₂ / d₁ ^ 2 ∧
      coeff 2 (q ^ 2) = (3 * d₂ ^ 2 - 2 * d₁ * d₃) / d₁ ^ 4 ∧
      coeff 2 (q ^ 2) - (coeff 1 q) ^ 2 = 2 * (d₂ ^ 2 - d₁ * d₃) / d₁ ^ 4 := by
  have he : d₁⁻¹ * d₁ = 1 := inv_mul_cancel₀ hd₁
  refine ⟨?_, ?_, ?_⟩
  · rw [coeff_one_inv_germ hqq h0 h1 he, eq_div_iff (pow_ne_zero 2 hd₁)]
    field_simp
  · rw [coeff_two_sq_inv_germ hqq h0 h1 h2 he, eq_div_iff (pow_ne_zero 4 hd₁)]
    field_simp
  · rw [variance_defect hqq h0 h1 h2 he, eq_div_iff (pow_ne_zero 4 hd₁)]
    field_simp

end VarianceField

/-! ## The analytic transforms of `eq:Xi-mu` and `eq:M-transform`

For a probability measure `μ` carried by `[0,1]`, `M_μ(w) = ∫dμ(p)/(1-wp)` is analytic on
the open unit disc.  What is proved here is the bridge that licenses reading the formal
`mser m` above as `M_μ`: the integrand is dominated on the disc, `M_μ` is continuous there,
and the Taylor coefficients of `M_μ` at the origin are exactly the Hausdorff moments
`m_ℓ = ∫p^ℓdμ(p)` of `eq:moments`. -/

section Analytic

open MeasureTheory

variable {μ : Measure ℝ}

/-- `M_μ(w) = ∫ dμ(p)/(1-wp)` of `eq:M-transform`. -/
noncomputable def mTransform (μ : Measure ℝ) (w : ℂ) : ℂ := ∫ p, (1 - w * (p : ℂ))⁻¹ ∂μ

/-- The Hausdorff moments `m_ℓ = ∫ p^ℓ dμ(p)` of `eq:moments`. -/
noncomputable def momentC (μ : Measure ℝ) (l : ℕ) : ℂ := ∫ p, (p : ℂ) ^ l ∂μ

theorem norm_ofReal_le_one {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : ‖(p : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp.1]
  exact hp.2

private theorem norm_mul_ofReal_le {w : ℂ} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ‖w * (p : ℂ)‖ ≤ ‖w‖ := by
  rw [norm_mul]
  nlinarith [norm_ofReal_le_one hp, norm_nonneg w, norm_nonneg ((p : ℂ))]

/-- On `[0,1]` the denominator of `eq:M-transform` stays at distance `1 - ‖w‖` from zero. -/
theorem one_sub_norm_le_norm_one_sub {w : ℂ} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    1 - ‖w‖ ≤ ‖1 - w * (p : ℂ)‖ := by
  have h := norm_mul_ofReal_le (w := w) hp
  calc 1 - ‖w‖ ≤ ‖(1 : ℂ)‖ - ‖w * (p : ℂ)‖ := by rw [norm_one]; linarith
    _ ≤ ‖1 - w * (p : ℂ)‖ := norm_sub_norm_le _ _

theorem one_sub_mul_ofReal_ne_zero {w : ℂ} (hw : ‖w‖ < 1) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) : 1 - w * (p : ℂ) ≠ 0 := by
  intro h
  have := one_sub_norm_le_norm_one_sub (w := w) hp
  rw [h, norm_zero] at this
  linarith

theorem norm_inv_one_sub_mul_ofReal_le {w : ℂ} (hw : ‖w‖ < 1) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) : ‖(1 - w * (p : ℂ))⁻¹‖ ≤ (1 - ‖w‖)⁻¹ := by
  rw [norm_inv]
  exact inv_anti₀ (by linarith) (one_sub_norm_le_norm_one_sub hp)

theorem measurable_inv_one_sub_mul_ofReal (w : ℂ) :
    Measurable fun p : ℝ => (1 - w * (p : ℂ))⁻¹ :=
  ((measurable_const.sub
    (measurable_const.mul Complex.continuous_ofReal.measurable))).inv

/-- The integrand of `eq:M-transform` is integrable on the open unit disc. -/
theorem integrable_inv_one_sub_mul_ofReal [IsFiniteMeasure μ] {w : ℂ} (hw : ‖w‖ < 1)
    (hμ : ∀ᵐ p ∂μ, p ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun p : ℝ => (1 - w * (p : ℂ))⁻¹) μ :=
  Integrable.mono' (integrable_const ((1 - ‖w‖)⁻¹))
    (measurable_inv_one_sub_mul_ofReal w).aestronglyMeasurable
    (hμ.mono fun _ hp => norm_inv_one_sub_mul_ofReal_le hw hp)

/-- `M_μ` is continuous on the open unit disc. -/
theorem continuousAt_mTransform [IsFiniteMeasure μ] {w₀ : ℂ} (hw : ‖w₀‖ < 1)
    (hμ : ∀ᵐ p ∂μ, p ∈ Set.Icc (0 : ℝ) 1) : ContinuousAt (mTransform μ) w₀ := by
  set δ : ℝ := (1 - ‖w₀‖) / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have hr : ‖w₀‖ + δ < 1 := by rw [hδ]; linarith
  refine continuousAt_of_dominated (bound := fun _ => (1 - (‖w₀‖ + δ))⁻¹)
    (Filter.Eventually.of_forall fun w =>
      (measurable_inv_one_sub_mul_ofReal w).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · refine Filter.eventually_of_mem (Metric.ball_mem_nhds w₀ hδpos) fun w hwb => ?_
    have hwle : ‖w‖ ≤ ‖w₀‖ + δ := by
      have hd : ‖w - w₀‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hwb
      have := norm_sub_norm_le w w₀
      linarith
    refine hμ.mono fun p hp => ?_
    refine (norm_inv_one_sub_mul_ofReal_le (lt_of_le_of_lt hwle hr) hp).trans ?_
    exact inv_anti₀ (by linarith) (by linarith)
  · refine hμ.mono fun p hp => ?_
    exact ((continuous_id.mul continuous_const).continuousAt.const_sub 1).inv₀
      (one_sub_mul_ofReal_ne_zero hw hp)

/-- **The moments are the Taylor coefficients of `M_μ`.**  For `‖w‖ < 1`,
`M_μ(w) = Σ_{ℓ≥0} m_ℓ w^ℓ` with `m_ℓ = ∫p^ℓdμ(p)`.  This identifies the analytic
`eq:M-transform` with the formal `mser` used above. -/
theorem hasSum_mTransform [IsFiniteMeasure μ] {w : ℂ} (hw : ‖w‖ < 1)
    (hμ : ∀ᵐ p ∂μ, p ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun l : ℕ => momentC μ l * w ^ l) (mTransform μ w) := by
  have key : HasSum (fun l : ℕ => ∫ p, (w * (p : ℂ)) ^ l ∂μ)
      (∫ p, (1 - w * (p : ℂ))⁻¹ ∂μ) := by
    refine hasSum_integral_of_dominated_convergence (fun l _ => ‖w‖ ^ l)
      (fun l => (((continuous_const.mul Complex.continuous_ofReal).pow l).measurable
        |>.aestronglyMeasurable)) (fun l => ?_)
      (Filter.Eventually.of_forall fun _ =>
        summable_geometric_of_lt_one (norm_nonneg w) hw)
      (integrable_const _) ?_
    · refine hμ.mono fun p hp => ?_
      rw [norm_pow]
      gcongr
      exact norm_mul_ofReal_le hp
    · refine hμ.mono fun p hp => ?_
      exact hasSum_geometric_of_norm_lt_one
        (lt_of_le_of_lt (norm_mul_ofReal_le hp) hw)
  have hterm : ∀ l : ℕ, ∫ p, (w * (p : ℂ)) ^ l ∂μ = momentC μ l * w ^ l := by
    intro l
    simp only [mul_pow, momentC]
    rw [integral_const_mul, mul_comm]
  simpa only [hterm, mTransform] using key

/-! ### The analytic form of the logarithmic-derivative equation

`eq:Xi-mu` writes `Ξ_μ(w) = w exp(-∫log(1-wp)dμ(p))`.  Differentiating under the integral
sign turns the formal identity `X · d⁄dX (xi m) = mser m · xi m` proved above into
`w Ξ_μ'(w) = M_μ(w) Ξ_μ(w)` on the open unit disc. -/

/-- The exponent of `eq:Xi-mu`: `L_μ(w) = -∫log(1-wp)dμ(p)`. -/
noncomputable def logTransform (μ : Measure ℝ) (w : ℂ) : ℂ :=
  -∫ p, Complex.log (1 - w * (p : ℂ)) ∂μ

/-- `Ξ_μ(w) = w exp(-∫log(1-wp)dμ(p))` of `eq:Xi-mu`. -/
noncomputable def xiTransform (μ : Measure ℝ) (w : ℂ) : ℂ :=
  w * Complex.exp (logTransform μ w)

theorem one_sub_mul_ofReal_mem_slitPlane {w : ℂ} (hw : ‖w‖ < 1) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) : 1 - w * (p : ℂ) ∈ Complex.slitPlane := by
  have h : ‖-(w * (p : ℂ))‖ < 1 := by
    rw [norm_neg]
    exact lt_of_le_of_lt (norm_mul_ofReal_le hp) hw
  simpa only [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one h

theorem measurable_log_one_sub_mul_ofReal (w : ℂ) :
    Measurable fun p : ℝ => Complex.log (1 - w * (p : ℂ)) :=
  Complex.measurable_log.comp
    (measurable_const.sub (measurable_const.mul Complex.continuous_ofReal.measurable))

theorem measurable_div_one_sub_mul_ofReal (w : ℂ) :
    Measurable fun p : ℝ => -((p : ℂ) / (1 - w * (p : ℂ))) :=
  (Complex.continuous_ofReal.measurable.div
    (measurable_const.sub (measurable_const.mul Complex.continuous_ofReal.measurable))).neg

/-- The `w`-derivative of the integrand of `eq:Xi-mu`. -/
theorem hasDerivAt_log_one_sub {w : ℂ} (hw : ‖w‖ < 1) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun z : ℂ => Complex.log (1 - z * (p : ℂ)))
      (-((p : ℂ) / (1 - w * (p : ℂ)))) w := by
  have h₁ : HasDerivAt (fun z : ℂ => 1 - z * (p : ℂ)) (-(p : ℂ)) w := by
    simpa using ((hasDerivAt_id w).mul_const ((p : ℂ))).const_sub 1
  simpa only [neg_div] using h₁.clog (one_sub_mul_ofReal_mem_slitPlane hw hp)

/-- The integrand of `eq:Xi-mu` is bounded uniformly on `[0,1]`, hence integrable. -/
theorem integrable_log_one_sub_mul_ofReal [IsFiniteMeasure μ] {w : ℂ} (hw : ‖w‖ < 1)
    (hμ : ∀ᵐ p ∂μ, p ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun p : ℝ => Complex.log (1 - w * (p : ℂ))) μ := by
  refine Integrable.mono' (integrable_const (‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2 + ‖w‖))
    (measurable_log_one_sub_mul_ofReal w).aestronglyMeasurable (hμ.mono fun p hp => ?_)
  have hle : ‖w * (p : ℂ)‖ ≤ ‖w‖ := norm_mul_ofReal_le hp
  have hz : ‖-(w * (p : ℂ))‖ < 1 := by
    rw [norm_neg]; exact lt_of_le_of_lt hle hw
  have h := Complex.norm_log_one_add_le hz
  rw [show (1 : ℂ) + -(w * (p : ℂ)) = 1 - w * (p : ℂ) by ring, norm_neg] at h
  refine h.trans ?_
  have hinv : (1 - ‖w * (p : ℂ)‖)⁻¹ ≤ (1 - ‖w‖)⁻¹ :=
    inv_anti₀ (by linarith) (by linarith)
  have hnn : (0 : ℝ) ≤ (1 - ‖w * (p : ℂ)‖)⁻¹ := inv_nonneg.mpr (by linarith)
  have hstep : ‖w * (p : ℂ)‖ ^ 2 * (1 - ‖w * (p : ℂ)‖)⁻¹ ≤ ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ :=
    mul_le_mul (by gcongr) hinv hnn (by positivity)
  linarith

/-- **Differentiation under the integral sign for `eq:Xi-mu`.** -/
theorem hasDerivAt_integral_log [IsFiniteMeasure μ] {w₀ : ℂ} (hw : ‖w₀‖ < 1)
    (hμ : ∀ᵐ p ∂μ, p ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun w : ℂ => ∫ p, Complex.log (1 - w * (p : ℂ)) ∂μ)
      (-∫ p, (p : ℂ) / (1 - w₀ * (p : ℂ)) ∂μ) w₀ := by
  set δ : ℝ := (1 - ‖w₀‖) / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have hr : ‖w₀‖ + δ < 1 := by rw [hδ]; linarith
  have hD : (0 : ℝ) < 1 - (‖w₀‖ + δ) := by linarith
  have hball : ∀ w ∈ Metric.ball w₀ δ, ‖w‖ ≤ ‖w₀‖ + δ := by
    intro w hwb
    have hd : ‖w - w₀‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hwb
    have := norm_sub_norm_le w w₀
    linarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (w : ℂ) (p : ℝ) => Complex.log (1 - w * (p : ℂ)))
    (F' := fun (w : ℂ) (p : ℝ) => -((p : ℂ) / (1 - w * (p : ℂ))))
    (bound := fun _ => (1 - (‖w₀‖ + δ))⁻¹) (Metric.ball_mem_nhds w₀ hδpos)
    (Filter.Eventually.of_forall fun w =>
      (measurable_log_one_sub_mul_ofReal w).aestronglyMeasurable)
    (integrable_log_one_sub_mul_ofReal hw hμ)
    (measurable_div_one_sub_mul_ofReal w₀).aestronglyMeasurable ?_ (integrable_const _) ?_
  · rw [integral_neg] at key
    exact key.2
  · refine hμ.mono fun p hp w hwb => ?_
    have hwle : ‖w‖ ≤ ‖w₀‖ + δ := hball w hwb
    have h1 : ‖(p : ℂ)‖ ≤ 1 := norm_ofReal_le_one hp
    have h2 : 1 - (‖w₀‖ + δ) ≤ ‖1 - w * (p : ℂ)‖ :=
      le_trans (by linarith) (one_sub_norm_le_norm_one_sub (w := w) hp)
    have hb : (0 : ℝ) < ‖1 - w * (p : ℂ)‖ := lt_of_lt_of_le hD h2
    rw [norm_neg, norm_div, div_le_iff₀ hb, inv_mul_eq_div, le_div_iff₀ hD]
    nlinarith
  · refine hμ.mono fun p hp w hwb => ?_
    exact hasDerivAt_log_one_sub (lt_of_le_of_lt (hball w hwb) hr) hp

theorem hasDerivAt_logTransform [IsFiniteMeasure μ] {w₀ : ℂ} (hw : ‖w₀‖ < 1)
    (hμ : ∀ᵐ p ∂μ, p ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (logTransform μ) (∫ p, (p : ℂ) / (1 - w₀ * (p : ℂ)) ∂μ) w₀ := by
  have h : HasDerivAt (fun w : ℂ => -∫ p, Complex.log (1 - w * (p : ℂ)) ∂μ)
      (-(-∫ p, (p : ℂ) / (1 - w₀ * (p : ℂ)) ∂μ)) w₀ := (hasDerivAt_integral_log hw hμ).neg
  rw [neg_neg] at h
  exact h

/-- The algebraic step behind `w L_μ'(w) = M_μ(w) - 1`. -/
theorem mul_integral_eq_mTransform_sub_one [IsProbabilityMeasure μ] {w : ℂ} (hw : ‖w‖ < 1)
    (hμ : ∀ᵐ p ∂μ, p ∈ Set.Icc (0 : ℝ) 1) :
    w * ∫ p, (p : ℂ) / (1 - w * (p : ℂ)) ∂μ = mTransform μ w - 1 := by
  rw [← integral_const_mul]
  have hcongr : ∫ p, w * ((p : ℂ) / (1 - w * (p : ℂ))) ∂μ
      = ∫ p, ((1 - w * (p : ℂ))⁻¹ - 1) ∂μ := by
    refine integral_congr_ae (hμ.mono fun p hp => ?_)
    have hne : 1 - w * (p : ℂ) ≠ 0 := one_sub_mul_ofReal_ne_zero hw hp
    field_simp
    ring
  rw [hcongr, integral_sub (integrable_inv_one_sub_mul_ofReal hw hμ) (integrable_const 1)]
  simp [mTransform]

theorem hasDerivAt_xiTransform [IsFiniteMeasure μ] {w₀ : ℂ} (hw : ‖w₀‖ < 1)
    (hμ : ∀ᵐ p ∂μ, p ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (xiTransform μ)
      (Complex.exp (logTransform μ w₀) * (1 + w₀ * ∫ p, (p : ℂ) / (1 - w₀ * (p : ℂ)) ∂μ)) w₀ := by
  have h : HasDerivAt (fun w : ℂ => w * Complex.exp (logTransform μ w))
      (1 * Complex.exp (logTransform μ w₀)
        + w₀ * (Complex.exp (logTransform μ w₀)
          * ∫ p, (p : ℂ) / (1 - w₀ * (p : ℂ)) ∂μ)) w₀ :=
    (hasDerivAt_id w₀).mul (hasDerivAt_logTransform hw hμ).cexp
  have heq : (1 : ℂ) * Complex.exp (logTransform μ w₀)
      + w₀ * (Complex.exp (logTransform μ w₀) * ∫ p, (p : ℂ) / (1 - w₀ * (p : ℂ)) ∂μ)
      = Complex.exp (logTransform μ w₀)
        * (1 + w₀ * ∫ p, (p : ℂ) / (1 - w₀ * (p : ℂ)) ∂μ) := by ring
  rw [heq] at h
  exact h

/-- **The analytic logarithmic-derivative equation `w Ξ_μ'(w) = M_μ(w) Ξ_μ(w)`**, the
analytic counterpart of `X · d⁄dX (xi m) = mser m · xi m` proved above. -/
theorem mul_deriv_xiTransform [IsProbabilityMeasure μ] {w : ℂ} (hw : ‖w‖ < 1)
    (hμ : ∀ᵐ p ∂μ, p ∈ Set.Icc (0 : ℝ) 1) :
    w * deriv (xiTransform μ) w = mTransform μ w * xiTransform μ w := by
  rw [(hasDerivAt_xiTransform hw hμ).deriv, xiTransform]
  have hM : mTransform μ w = 1 + w * ∫ p, (p : ℂ) / (1 - w * (p : ℂ)) ∂μ := by
    rw [mul_integral_eq_mTransform_sub_one hw hμ]; ring
  rw [hM]; ring

/-! ### The one-point spectrum `μ = δ_c`

Closed forms for the transforms at a Dirac mass, which exhibit the hypotheses of
`mul_deriv_xiTransform` as satisfiable and give the smallest instance of `eq:Xi-mu`. -/

theorem ae_mem_Icc_dirac {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ p ∂(Measure.dirac c), p ∈ Set.Icc (0 : ℝ) 1 :=
  (ae_dirac_iff measurableSet_Icc).2 hc

@[simp] theorem momentC_dirac (c : ℝ) (l : ℕ) : momentC (Measure.dirac c) l = (c : ℂ) ^ l := by
  rw [momentC, integral_dirac]

@[simp] theorem mTransform_dirac (c : ℝ) (w : ℂ) :
    mTransform (Measure.dirac c) w = (1 - w * (c : ℂ))⁻¹ := by
  rw [mTransform, integral_dirac]

theorem xiTransform_dirac {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) {w : ℂ} (hw : ‖w‖ < 1) :
    xiTransform (Measure.dirac c) w = w / (1 - w * (c : ℂ)) := by
  have hne : 1 - w * (c : ℂ) ≠ 0 := one_sub_mul_ofReal_ne_zero hw hc
  rw [xiTransform, logTransform, integral_dirac, Complex.exp_neg, Complex.exp_log hne,
    div_eq_mul_inv]

/-- The one-point instance of `w Ξ_μ'(w) = M_μ(w) Ξ_μ(w)`. -/
theorem mul_deriv_xiTransform_dirac {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) {w : ℂ} (hw : ‖w‖ < 1) :
    w * deriv (xiTransform (Measure.dirac c)) w
      = (1 - w * (c : ℂ))⁻¹ * xiTransform (Measure.dirac c) w := by
  simpa using mul_deriv_xiTransform (μ := Measure.dirac c) hw (ae_mem_Icc_dirac hc)

end Analytic

end EdreiRecon
