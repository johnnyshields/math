/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiClass.InfiniteCoeff
import EdreiClass.SchoenbergSum
import Shields.Analysis.Complex.ExponentialType
import Shields.Analysis.Complex.Hurwitz
import Shields.Analysis.Complex.LaguerrePolya

/-!
# Growth and the negative ray

`SchoenbergSum` reduces the Schoenberg--Edrei summability to a bound on the symbol, leaving a growth
estimate: that a totally positive Toeplitz symbol is entire of exponential type with its zeros on
the negative ray.  This module supplies the two framework halves of that estimate and says exactly
what is left.

*Zeros on the ray* is a limit statement and is proved here.
`Shields.mem_of_tendstoLocallyUniformly_of_zeros_subset` is Hurwitz's theorem in the form that a
closed constraint on the zeros survives a locally uniform limit, so a symbol presented as a locally
uniform limit of polynomials with nonpositive real roots has its own zeros on the closed negative
ray --- with no hypothesis on the *rate*, and none on multiplicity.

*Exponential type* is proved for the Edrei representation: `hasExpType_edreiEntirePart` gives
`e^{γz}∏(1 + z/xᵢ)` type `|γ| + ε` for every `ε > 0`, from the summability alone.  Composed with
`Shields.HasExpType.sum_divisor_le` --- Jensen's inequality --- that bounds the number of zeros in a
disc of radius `r` linearly in `r`.

**The coordinates here are `eq:SE-symbol`'s, not `eq:PickR`'s, and the two carry opposite signs.**
`e^{γz}∏(1 + z/xᵢ) = e^{γz}∏(1 + αᵢz)` is the numerator of `D`, whose zeros are `-xᵢ` and so lie on
the ray this module localizes.  `PickInfinite` works with `f(t) = D(-t)`, whose zeros are the
*positive* `xᵢ`; its `edreiProductInf` is therefore not this object reflected by accident but by
construction, and a statement moved between the two without reflecting is wrong about which ray the
zeros are on.

What remains is neither of these.  It is that a totally positive symbol **has** such a presentation:
that its sections are polynomials with nonpositive real roots (the finite
Aissen--Schoenberg--Whitney theorem) and that they converge locally uniformly to it.  Both are
hypotheses in the types below, and nothing here proves either.

* `negRay`, `RootsInNegRay` --- the ray and the polynomial condition.
* `mem_negRay_of_zero` --- the Hurwitz conclusion.
* `im_apply_ofReal_of_growth` --- the symbol is real on the axis.
* `hasExpType_edreiEntirePart`, `sum_divisor_edreiEntirePart_le` --- the representation's growth,
  and the zero count it bounds.
* `exists_growth_witness_exp` --- non-vacuity at `f = exp`, the Edrei class's own entire factor.

Sorry-free.
-/

open Filter Metric Set Topology

namespace EdreiClass

/-! ### The ray -/

/-- **The closed negative ray**, origin included: where a Schoenberg--Edrei symbol's zeros sit. -/
def negRay : Set ℂ := {z : ℂ | z.im = 0 ∧ z.re ≤ 0}

/-- The ray is closed, which is the only property Hurwitz localization needs of it. -/
theorem isClosed_negRay : IsClosed negRay := by
  have h : negRay = (Complex.im ⁻¹' {0}) ∩ (Complex.re ⁻¹' Iic 0) := by
    ext z; simp [negRay]
  rw [h]
  exact (isClosed_singleton.preimage Complex.continuous_im).inter
    (isClosed_Iic.preimage Complex.continuous_re)

/-- Every zero of `p` lies on the closed negative ray.

Stated through `eval` rather than through `p.roots`, because that is the form the limit theorem
consumes and it needs no `p ≠ 0`: the zero polynomial simply fails the condition. -/
def RootsInNegRay (p : Polynomial ℂ) : Prop := ∀ z : ℂ, p.eval z = 0 → z ∈ negRay

/-- For a nonzero polynomial the condition is the statement about `p.roots`. -/
theorem rootsInNegRay_iff {p : Polynomial ℂ} (hp : p ≠ 0) :
    RootsInNegRay p ↔ ∀ z ∈ p.roots, z ∈ negRay := by
  constructor
  · exact fun h z hz => h z (Polynomial.mem_roots'.mp hz).2
  · exact fun h z hz => h z (Polynomial.mem_roots'.mpr ⟨hp, hz⟩)

/-! ### The limit keeps the zeros on the ray -/

/-- **Zeros on the ray survive a locally uniform limit.**  A symbol presented as a locally uniform
limit of polynomials whose roots are real and nonpositive has every zero on the closed negative ray.

No rate and no multiplicity hypothesis enters: the whole content is that `negRay` is closed. -/
theorem mem_negRay_of_zero {p : ℕ → Polynomial ℂ} {f : ℂ → ℂ}
    (hray : ∀ n, RootsInNegRay (p n))
    (hconv : TendstoLocallyUniformly (fun n z => (p n).eval z) f atTop)
    (hfne : ∃ w, f w ≠ 0) {z₀ : ℂ} (hz₀ : f z₀ = 0) :
    z₀ ∈ negRay :=
  Shields.mem_of_tendstoLocallyUniformly_of_zeros_subset isClosed_negRay
    (fun n => (p n).differentiable) (.of_forall fun n z hz => hray n z hz) hconv hfne hz₀

/-- The limit is entire. -/
theorem differentiable_of_growth {p : ℕ → Polynomial ℂ} {f : ℂ → ℂ}
    (hconv : TendstoLocallyUniformly (fun n z => (p n).eval z) f atTop) :
    Differentiable ℂ f := by
  rw [← differentiableOn_univ]
  have hlu : TendstoLocallyUniformlyOn (fun n z => (p n).eval z) f atTop univ :=
    tendstoLocallyUniformlyOn_univ.mpr hconv
  exact hlu.differentiableOn (.of_forall fun n => (p n).differentiable.differentiableOn)
    isOpen_univ

/-- The limit is real on the real axis, when the approximants have real coefficients. -/
theorem im_apply_ofReal_of_growth {p : ℕ → Polynomial ℂ} {f : ℂ → ℂ}
    (hcoeff : ∀ n, Shields.HasRealCoeffs (p n))
    (hconv : TendstoLocallyUniformly (fun n z => (p n).eval z) f atTop) (x : ℝ) :
    (f (x : ℂ)).im = 0 :=
  Shields.im_apply_ofReal_of_tendsto hcoeff hconv x

/-! ### The representation's growth

The zeros on the ray are `-xᵢ` with `xᵢ > 0`, so the Edrei entire factor is
`e^{γz}∏(1 - z/(-xᵢ)) = e^{γz}∏(1 + z/xᵢ)`.  Its exponential type is `|γ|`: the product contributes
nothing, having *minimal* type.
-/

variable {x : ℕ → ℝ} {γ : ℝ}

/-- The summability hypothesis in the shared canonical product's coordinates. -/
theorem summable_inv_norm_negRay (hx : ∀ i, 0 < x i) (hsum : Summable fun i => (x i)⁻¹) :
    Summable fun i => ‖((-(x i) : ℝ) : ℂ)‖⁻¹ := by
  refine hsum.congr fun i => ?_
  rw [Complex.norm_real, norm_neg, Real.norm_eq_abs, abs_of_pos (hx i)]

/-- **The Edrei entire factor.**  `e^{γz}∏(1 + z/xᵢ)`, written through the shared canonical
product at the reflected family. -/
noncomputable def edreiEntirePart (γ : ℝ) (x : ℕ → ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((γ : ℂ) * z) * Shields.canonicalProduct (fun i => ((-(x i) : ℝ) : ℂ)) z

/-- **The Edrei entire factor is entire of exponential type `|γ| + ε` for every `ε > 0`.**  The
product's contribution is minimal, so the type is carried entirely by the exponential.

This is the growth half of the Aissen--Schoenberg--Whitney--Edrei estimate, proved for the
representation.  What it does not prove --- and what remains --- is that a totally positive symbol
*is* of this form. -/
theorem hasExpType_edreiEntirePart (hx : ∀ i, 0 < x i) (hsum : Summable fun i => (x i)⁻¹)
    {ε : ℝ} (hε : 0 < ε) : Shields.HasExpType (edreiEntirePart γ x) (|γ| + ε) := by
  have hnorm := summable_inv_norm_negRay hx hsum
  have hne : ∀ i, ((-(x i) : ℝ) : ℂ) ≠ 0 := by
    intro i h
    rw [Complex.ofReal_eq_zero, neg_eq_zero] at h
    exact (hx i).ne' h
  have hprod := Shields.hasExpType_canonicalProduct hne hnorm hε
  have hexp : Shields.HasExpType (fun z => Complex.exp ((γ : ℂ) * z)) |γ| := by
    have h := Shields.hasExpType_exp_mul (γ : ℂ)
    rwa [Complex.norm_real, Real.norm_eq_abs] at h
  exact hexp.mul hprod

/-- The factor is entire. -/
theorem differentiable_edreiEntirePart (hx : ∀ i, 0 < x i) (hsum : Summable fun i => (x i)⁻¹) :
    Differentiable ℂ (edreiEntirePart γ x) :=
  (Complex.differentiable_exp.comp (differentiable_id.const_mul ((γ : ℂ)))).mul
    (Shields.differentiable_canonicalProduct (summable_inv_norm_negRay hx hsum))

/-- The factor does not vanish at the origin: `e^0 = 1` and no `-xᵢ` is `0`. -/
theorem edreiEntirePart_zero_ne_zero (hx : ∀ i, 0 < x i)
    (hsum : Summable fun i => (x i)⁻¹) : edreiEntirePart γ x 0 ≠ 0 := by
  have hne : ∀ i, ((-(x i) : ℝ) : ℂ) ≠ 0 := by
    intro i h
    rw [Complex.ofReal_eq_zero, neg_eq_zero] at h
    exact (hx i).ne' h
  refine mul_ne_zero (Complex.exp_ne_zero _) ?_
  exact Shields.canonicalProduct_ne_zero hne (summable_inv_norm_negRay hx hsum) fun i => hne i

/-- **The zero count of the Edrei entire factor is linear in the radius**, with an explicit
constant: Jensen's inequality applied to the exponential-type bound. -/
theorem sum_divisor_edreiEntirePart_le (hx : ∀ i, 0 < x i) (hsum : Summable fun i => (x i)⁻¹)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ r : ℝ, 0 < r →
      ((∑ᶠ u, MeromorphicOn.divisor (edreiEntirePart γ x) (closedBall (0 : ℂ) r) u : ℤ) : ℝ)
        ≤ B + (2 * (|γ| + ε) / Real.log 2) * r :=
  (hasExpType_edreiEntirePart hx hsum hε).exists_sum_divisor_le
    (by positivity) (differentiable_edreiEntirePart hx hsum)
    (edreiEntirePart_zero_ne_zero hx hsum)

/-! ### Non-vacuity

The hypothesis shape is inhabited by the Edrei class's own entire factor: `exp` is a locally uniform
limit of the Euler approximants `(1 + z/n)^n`, whose only root is `-n`.
-/

/-- **The growth data is inhabited at `f = exp`.**  Every hypothesis of `mem_negRay_of_zero` and
`im_apply_ofReal_of_growth` holds there, and its conclusion is vacuously consistent: `exp` has no
zero at all. -/
theorem exists_growth_witness_exp :
    ∃ p : ℕ → Polynomial ℂ, (∀ n, RootsInNegRay (p n)) ∧
      (∀ n, Shields.HasRealCoeffs (p n)) ∧
      TendstoLocallyUniformly (fun n z => (p n).eval z) Complex.exp atTop := by
  obtain ⟨p, hcoeff, hray, hconv⟩ := Shields.exists_tendstoLocallyUniformly_exp
  exact ⟨p, fun n z hz => hray n z hz, hcoeff, hconv⟩

/-- A polynomial witness with an actual zero: `z + 1` has its only root at `-1`. -/
theorem rootsInNegRay_X_add_one : RootsInNegRay (Polynomial.X + 1 : Polynomial ℂ) := by
  intro z hz
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at hz
  have hz' : z = -1 := by linear_combination hz
  rw [hz']
  exact ⟨by simp, by simp⟩


/-! ### The presentation exists for every Edrei entire factor

The hypothesis shape above is not merely inhabited at `exp`: **every** function of the form
`e^{γz}∏(1 + z/xᵢ)` is a locally uniform limit of polynomials with nonpositive real roots, so for
the whole entire part of the Schoenberg--Edrei form the reduction runs end to end.

The class is closed under locally uniform limits by the diagonal choice
(`Shields.exists_poly_tendstoLocallyUniformly_of_tendstoLocallyUniformly`), which is what carries
the statement from finitely many zeros to infinitely many.
-/

/-- **Locally uniform limits of polynomials with roots on the closed negative ray.** -/
def IsNegRayLimit (f : ℂ → ℂ) : Prop :=
  ∃ p : ℕ → Polynomial ℂ, (∀ n, RootsInNegRay (p n)) ∧
    TendstoLocallyUniformly (fun n z => (p n).eval z) f atTop

/-- Transport along a pointwise identity. -/
theorem IsNegRayLimit.congr {f g : ℂ → ℂ} (hf : IsNegRayLimit f) (hfg : ∀ z, g z = f z) :
    IsNegRayLimit g := by
  obtain ⟨p, hray, hconv⟩ := hf
  refine ⟨p, hray, ?_⟩
  have : g = f := funext hfg
  rwa [this]

/-- Every zero of a member lies on the ray. -/
theorem IsNegRayLimit.mem_negRay {f : ℂ → ℂ} (hf : IsNegRayLimit f) (hne : ∃ w, f w ≠ 0)
    {z₀ : ℂ} (hz : f z₀ = 0) : z₀ ∈ negRay := by
  obtain ⟨p, hray, hconv⟩ := hf
  exact mem_negRay_of_zero hray hconv hne hz

/-- Every member is entire. -/
theorem IsNegRayLimit.differentiable {f : ℂ → ℂ} (hf : IsNegRayLimit f) : Differentiable ℂ f := by
  obtain ⟨p, -, hconv⟩ := hf
  exact differentiable_of_growth hconv

/-- **The class is closed under locally uniform limits.** -/
theorem isNegRayLimit_of_tendstoLocallyUniformly {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ n, IsNegRayLimit (F n)) (hconv : TendstoLocallyUniformly F f atTop) :
    IsNegRayLimit f :=
  Shields.exists_poly_tendstoLocallyUniformly_of_tendstoLocallyUniformly
    (P := RootsInNegRay) hF hconv

/-- A polynomial with roots on the ray is a member, through the constant sequence. -/
theorem isNegRayLimit_eval {q : Polynomial ℂ} (hq : RootsInNegRay q) :
    IsNegRayLimit (fun z => q.eval z) := by
  refine ⟨fun _ => q, fun _ => hq, ?_⟩
  intro u hu x
  refine ⟨Set.univ, univ_mem, ?_⟩
  filter_upwards with n y _
  simpa using refl_mem_uniformity hu

/-- **`e^{γz}` is a member**, for `γ ≥ 0`: the Euler approximants `(1 + γz/n)^n` have their only
root at `-n/γ`.  At `γ = 0` the function is the constant `1`, whose approximants are constant. -/
theorem isNegRayLimit_exp_mul {γ : ℝ} (hγ : 0 ≤ γ) :
    IsNegRayLimit (fun z => Complex.exp ((γ : ℂ) * z)) := by
  rcases eq_or_lt_of_le hγ with hγ0 | hγ0
  · -- `γ = 0`: the constant `1`
    refine (isNegRayLimit_eval (q := 1) ?_).congr fun z => ?_
    · intro z hz; simp at hz
    · rw [← hγ0]; simp
  · obtain ⟨p, -, hray, hconv⟩ := Shields.exists_tendstoLocallyUniformly_exp
    refine ⟨fun n => (p n).comp (Polynomial.C (γ : ℂ) * Polynomial.X), fun n z hz => ?_, ?_⟩
    · rw [Polynomial.eval_comp] at hz
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hz
      obtain ⟨him, hre⟩ := hray n _ hz
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at him
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at hre
      constructor
      · nlinarith [him]
      · nlinarith [hre, him]
    · have hcomp := hconv.comp (fun z : ℂ => (γ : ℂ) * z) (continuous_const.mul continuous_id)
      have h1 : (fun n : ℕ => (fun z : ℂ => Polynomial.eval z (p n)) ∘ fun z : ℂ => (γ : ℂ) * z)
          = fun n : ℕ => fun z : ℂ =>
            Polynomial.eval z ((p n).comp (Polynomial.C (γ : ℂ) * Polynomial.X)) := by
        funext n z
        rw [Polynomial.eval_comp]
        simp
      have h2 : (Complex.exp ∘ fun z : ℂ => (γ : ℂ) * z) = fun z => Complex.exp ((γ : ℂ) * z) := rfl
      rw [h1, h2] at hcomp
      exact hcomp

/-- **Multiplying by a polynomial with roots on the ray stays in the class.**  On a compact set the
polynomial is bounded, so uniform convergence survives the multiplication. -/
theorem IsNegRayLimit.mul_eval {f : ℂ → ℂ} (hf : IsNegRayLimit f) {q : Polynomial ℂ}
    (hq : RootsInNegRay q) : IsNegRayLimit (fun z => f z * q.eval z) := by
  obtain ⟨p, hray, hconv⟩ := hf
  refine ⟨fun n => p n * q, fun n z hz => ?_, ?_⟩
  · rw [Polynomial.eval_mul, mul_eq_zero] at hz
    rcases hz with h | h
    · exact hray n z h
    · exact hq z h
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := fun z : ℂ => q.eval z)
    (Polynomial.continuous q).continuousOn
  set C₀ : ℝ := max C 0 with hC₀
  have hC₀0 : 0 ≤ C₀ := le_max_right _ _
  have hCC₀ : ∀ z ∈ K, ‖q.eval z‖ ≤ C₀ := fun z hz => le_trans (hC z hz) (le_max_left _ _)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hconvK : TendstoUniformlyOn (fun n z => (p n).eval z) f atTop K :=
    tendstoLocallyUniformly_iff_forall_isCompact.mp hconv K hK
  have hεC : 0 < ε / (C₀ + 1) := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconvK _ hεC] with n hn z hz
  have hstep : dist (f z * q.eval z) ((p n * q).eval z)
      = dist (f z) ((p n).eval z) * ‖q.eval z‖ := by
    rw [Polynomial.eval_mul, dist_eq_norm, dist_eq_norm, ← sub_mul, norm_mul]
  rw [hstep]
  have h1 : dist (f z) ((p n).eval z) < ε / (C₀ + 1) := hn z hz
  have h2 : ‖q.eval z‖ ≤ C₀ := hCC₀ z hz
  calc dist (f z) ((p n).eval z) * ‖q.eval z‖ ≤ (ε / (C₀ + 1)) * C₀ := by
        exact mul_le_mul h1.le h2 (norm_nonneg _) (le_of_lt hεC)
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

/-! #### The finite product -/

/-- The polynomial `∏_{i<M}(1 + z/xᵢ)`. -/
noncomputable def rayPoly {M : ℕ} (x : Fin M → ℝ) : Polynomial ℂ :=
  ∏ i, (Polynomial.C ((((x i)⁻¹ : ℝ) : ℂ)) * Polynomial.X + 1)

theorem eval_rayPoly {M : ℕ} (x : Fin M → ℝ) (z : ℂ) :
    (rayPoly x).eval z = ∏ i, (1 + z / ((x i : ℝ) : ℂ)) := by
  rw [rayPoly, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one]
  rw [Complex.ofReal_inv, div_eq_mul_inv, mul_comm z]
  ring

theorem rootsInNegRay_rayPoly {M : ℕ} {x : Fin M → ℝ} (hx : ∀ i, 0 < x i) :
    RootsInNegRay (rayPoly x) := by
  intro z hz
  rw [rayPoly, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨i, -, hi⟩ := hz
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one] at hi
  have hxi : ((x i : ℝ) : ℂ) ≠ 0 := by
    simpa using (hx i).ne'
  have hzx : z = -((x i : ℝ) : ℂ) := by
    have h1 : (((x i)⁻¹ : ℝ) : ℂ) * z = -1 := by linear_combination hi
    have h2 : ((x i : ℝ) : ℂ) * ((((x i)⁻¹ : ℝ) : ℂ) * z) = ((x i : ℝ) : ℂ) * (-1) := by rw [h1]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (hx i).ne', Complex.ofReal_one,
      one_mul] at h2
    rw [h2]
    ring
  rw [hzx]
  refine ⟨by simp, ?_⟩
  simp only [Complex.neg_re, Complex.ofReal_re, neg_nonpos]
  exact (hx i).le

/-- The polynomial `∏_{i ∈ S}(1 + z/xᵢ)`, over a finite index set of naturals. -/
noncomputable def rayPolyFinset (x : ℕ → ℝ) (S : Finset ℕ) : Polynomial ℂ :=
  ∏ i ∈ S, (Polynomial.C ((((x i)⁻¹ : ℝ) : ℂ)) * Polynomial.X + 1)

theorem eval_rayPolyFinset {x : ℕ → ℝ} (S : Finset ℕ) (z : ℂ) :
    (rayPolyFinset x S).eval z = ∏ i ∈ S, (1 + z / ((x i : ℝ) : ℂ)) := by
  rw [rayPolyFinset, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one]
  rw [Complex.ofReal_inv, div_eq_mul_inv, mul_comm z]
  ring

theorem rootsInNegRay_rayPolyFinset {x : ℕ → ℝ} (hx : ∀ i, 0 < x i) (S : Finset ℕ) :
    RootsInNegRay (rayPolyFinset x S) := by
  intro z hz
  rw [rayPolyFinset, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨i, -, hi⟩ := hz
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one] at hi
  have hzx : z = -((x i : ℝ) : ℂ) := by
    have h1 : (((x i)⁻¹ : ℝ) : ℂ) * z = -1 := by linear_combination hi
    have h2 : ((x i : ℝ) : ℂ) * ((((x i)⁻¹ : ℝ) : ℂ) * z) = ((x i : ℝ) : ℂ) * (-1) := by rw [h1]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (hx i).ne', Complex.ofReal_one,
      one_mul] at h2
    rw [h2]
    ring
  rw [hzx]
  refine ⟨by simp, ?_⟩
  simp only [Complex.neg_re, Complex.ofReal_re, neg_nonpos]
  exact (hx i).le

/-- **The Edrei entire factor with finitely many zeros is a member of the class.** -/
theorem isNegRayLimit_finite_edrei {γ : ℝ} (hγ : 0 ≤ γ) {M : ℕ} {x : Fin M → ℝ}
    (hx : ∀ i, 0 < x i) :
    IsNegRayLimit (fun z => Complex.exp ((γ : ℂ) * z) * ∏ i, (1 + z / ((x i : ℝ) : ℂ))) :=
  ((isNegRayLimit_exp_mul hγ).mul_eval (rootsInNegRay_rayPoly hx)).congr fun z => by
    rw [eval_rayPoly]


/-! #### The infinite product

The partial products of the canonical product converge to it locally uniformly, each partial product
is a finite Edrei factor, and the class is closed under locally uniform limits.  So the whole entire
part of the Schoenberg--Edrei form is a member, with no finiteness left in the statement.
-/

/-- Local uniformity on every ball about the origin is local uniformity on the plane. -/
theorem tendstoLocallyUniformly_of_forall_ball {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (h : ∀ R : ℝ, TendstoLocallyUniformlyOn F f atTop (Metric.ball (0 : ℂ) R)) :
    TendstoLocallyUniformly F f atTop := by
  rw [← tendstoLocallyUniformlyOn_univ]
  intro u hu x _
  have hxb : x ∈ Metric.ball (0 : ℂ) (‖x‖ + 1) := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  obtain ⟨t, ht, H⟩ := h (‖x‖ + 1) u hu x hxb
  rw [nhdsWithin_eq_nhds.mpr (Metric.isOpen_ball.mem_nhds hxb)] at ht
  rw [nhdsWithin_univ]
  exact ⟨t, ht, H⟩

/-- Multiplying a locally uniform limit by a fixed continuous function keeps it one: the fixed
factor is bounded on each compact set. -/
theorem tendstoLocallyUniformly_mul_left {A : ℕ → ℂ → ℂ} {a g : ℂ → ℂ} (hg : Continuous g)
    (hA : TendstoLocallyUniformly A a atTop) :
    TendstoLocallyUniformly (fun n z => g z * A n z) (fun z => g z * a z) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  set C₀ : ℝ := max C 0 with hC₀
  have hC₀0 : 0 ≤ C₀ := le_max_right _ _
  have hCC₀ : ∀ z ∈ K, ‖g z‖ ≤ C₀ := fun z hz => le_trans (hC z hz) (le_max_left _ _)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hεC : 0 < ε / (C₀ + 1) := by positivity
  have hAK : TendstoUniformlyOn A a atTop K :=
    tendstoLocallyUniformly_iff_forall_isCompact.mp hA K hK
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hAK _ hεC] with n hn z hz
  have hstep : dist (g z * a z) (g z * A n z) = ‖g z‖ * dist (a z) (A n z) := by
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul]
  rw [hstep]
  calc ‖g z‖ * dist (a z) (A n z) ≤ C₀ * (ε / (C₀ + 1)) :=
        mul_le_mul (hCC₀ z hz) (hn z hz).le dist_nonneg hC₀0
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

/-- The canonical product written in the `1 + f` form Mathlib's product criterion produces. -/
theorem canonicalProduct_eq_tprod (a : ℕ → ℂ) (z : ℂ) :
    Shields.canonicalProduct a z = ∏' i, (1 + -(z / a i)) := by
  unfold Shields.canonicalProduct
  exact tprod_congr fun i => Shields.one_sub_div_eq a z i

/-- **The partial products converge to the canonical product locally uniformly**, in the `1 + z/xᵢ`
form the reflected family produces. -/
theorem tendstoLocallyUniformly_partialProd {x : ℕ → ℝ} (hx : ∀ i, 0 < x i)
    (hsum : Summable fun i => (x i)⁻¹) :
    TendstoLocallyUniformly (fun N z => ∏ i ∈ Finset.range N, (1 + z / ((x i : ℝ) : ℂ)))
      (Shields.canonicalProduct fun i => ((-(x i) : ℝ) : ℂ)) atTop := by
  have hnorm := summable_inv_norm_negRay hx hsum
  have hfac : ∀ (z : ℂ) (i : ℕ), (1 + -(z / ((-(x i) : ℝ) : ℂ))) = 1 + z / ((x i : ℝ) : ℂ) := by
    intro z i
    rw [Complex.ofReal_neg, div_neg, neg_neg]
  refine tendstoLocallyUniformly_of_forall_ball fun R => ?_
  have hre := tendstoLocallyUniformlyOn_comp_tendsto
    (Shields.hasProdLocallyUniformlyOn_canonical hnorm R) Filter.tendsto_finset_range
  refine (hre.congr fun N z _ => ?_).congr_right fun z _ => ?_
  · exact Finset.prod_congr rfl fun i _ => hfac z i
  · exact (canonicalProduct_eq_tprod _ z).symm

/-- **The Edrei entire factor is a member of the class**, with infinitely many zeros allowed.

So the second input of `mem_negRay_of_zero` --- a locally uniform presentation by polynomials with
nonpositive real roots --- is available for every function of the Schoenberg--Edrei entire form, and
not only at `exp`.  What remains open is the converse: that a totally positive symbol *is* of that
form. -/
theorem isNegRayLimit_edreiEntirePart {γ : ℝ} (hγ : 0 ≤ γ) {x : ℕ → ℝ} (hx : ∀ i, 0 < x i)
    (hsum : Summable fun i => (x i)⁻¹) : IsNegRayLimit (edreiEntirePart γ x) := by
  refine isNegRayLimit_of_tendstoLocallyUniformly
    (F := fun N z => Complex.exp ((γ : ℂ) * z) * ∏ i ∈ Finset.range N, (1 + z / ((x i : ℝ) : ℂ)))
    (fun N => ?_) ?_
  · -- each partial product is a finite Edrei factor
    refine ((isNegRayLimit_exp_mul hγ).mul_eval
      (rootsInNegRay_rayPolyFinset (x := x) hx (Finset.range N))).congr fun z => ?_
    rw [eval_rayPolyFinset]
  · exact tendstoLocallyUniformly_mul_left
      (Complex.continuous_exp.comp (continuous_const.mul continuous_id))
      (tendstoLocallyUniformly_partialProd hx hsum)


/-- **The zeros of the Edrei entire factor lie on the closed negative ray**, with nothing assumed
beyond the summability: the presentation is constructed, not hypothesized. -/
theorem mem_negRay_of_edreiEntirePart_eq_zero {γ : ℝ} (hγ : 0 ≤ γ) {x : ℕ → ℝ}
    (hx : ∀ i, 0 < x i) (hsum : Summable fun i => (x i)⁻¹) {z₀ : ℂ}
    (hz : edreiEntirePart γ x z₀ = 0) : z₀ ∈ negRay :=
  (isNegRayLimit_edreiEntirePart hγ hx hsum).mem_negRay
    ⟨0, edreiEntirePart_zero_ne_zero hx hsum⟩ hz

/-! ### Axiom footprint -/

/-- info: 'EdreiClass.mem_negRay_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mem_negRay_of_zero

/-- info: 'EdreiClass.hasExpType_edreiEntirePart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasExpType_edreiEntirePart

/-- info: 'EdreiClass.sum_divisor_edreiEntirePart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_divisor_edreiEntirePart_le

/-- info: 'EdreiClass.exists_growth_witness_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_growth_witness_exp

/-- info: 'EdreiClass.isNegRayLimit_exp_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isNegRayLimit_exp_mul

/-- info: 'EdreiClass.isNegRayLimit_finite_edrei' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isNegRayLimit_finite_edrei

/-- info: 'EdreiClass.isNegRayLimit_edreiEntirePart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isNegRayLimit_edreiEntirePart

/-- info: 'EdreiClass.mem_negRay_of_edreiEntirePart_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mem_negRay_of_edreiEntirePart_eq_zero

end EdreiClass
