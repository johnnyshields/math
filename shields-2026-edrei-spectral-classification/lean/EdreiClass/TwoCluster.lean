/-
# The two-cluster expansion, the edge normal form, and the microscopic sinc limit

Formalizes `shields-2026-edrei-spectral-classification.tex`, §9 «Generic bi-infinite bands
and two sinc edges» (`sec:bands`, `prop:two-cluster`, `lem:edge-normal-form`,
`eq:sinc-upper`).

`SincEdge.lean` and `ZeroCounting.lean` carry `eq:sinc-upper` as the typed hypothesis
`hunif` and derive `eq:root-upper` from it.  What produces `hunif` is the two-cluster
expansion `prop:two-cluster` fed through the edge normal form `lem:edge-normal-form`.
This module builds that route.

What is proved:

* **`eq:two-cluster` to `eq:edge-analytic`** (`two_cluster_eq_divSine`).  The substitution
  `𝒜_± = A(±θ)/(±iθ)` collapses the two-cluster sum to the divided sine `divSine` of the
  single profile `Φ(θ) = A(θ)𝔯_+(θ)^{-n}`.  An identity, with the additive remainder of
  `eq:two-cluster` riding along untouched.
* **Evenness in `θ`** (`divSine_neg`).  Both sides of `eq:edge-analytic` are unchanged by
  the sheet exchange, hence single-valued in `p`.  This is what makes the limit profile
  `sinc(π√(λ/𝒞))` single-valued, and it is an identity, not an estimate.
* **`eq:edge-theta` and its normalization** (`edgeTheta`, `edgeTheta_neg`,
  `two_mul_I_mul_edgeTheta`, `edgeTheta_eq_im`, `hasDerivAt_edgeTheta`,
  `exists_edgeInverse`).  Writing `Lg` for a branch of `log 𝔯_+` in the Morse coordinate,
  the sheet exchange is `𝔯_-(u) = 𝔯_+(-u)`, so `θ = (Lg(u) - Lg(-u))/(2i)` is odd with no
  branch to choose, and `θ'(0) = Lg'(0)/i ≠ 0`.  In the `θ` coordinate the logarithm then
  has derivative **exactly** `i`, whatever `Lg'(0)` was — the identity `Θ = Θ_* + θ`, which
  is what leaves `eq:root-upper` at fourth order rather than third.  The inverse is the
  analytic inverse function theorem, `AnalyticAt.analyticAt_localInverse`.
* **`eq:edge-morse`** (`edgeParam`, `edgeParam_neg`, `edgeParam_level`, `edgeParam_sub`,
  `tendsto_nat_sq_mul_edgeParam`).  The level equation composed with the Morse normal form
  of `Confluence.exists_morse_inverse` is `1/p = 1/p_* - κu²` **exactly**, so `p` is an
  explicit even analytic function of the coordinate and the Morse expansion is a
  computation.  `scaleConst_div_pi_sq` is `eq:Cpm` read as `𝒞_{k,±}/π² = p_*^2κτ²`.
* **The amplitude** (`amplitude_mul_eq`, `analyticAt_amplitudeExt`).  `f'(t_+)` has a
  simple zero at the edge and the Morse chain identity `f'(ψ(u))ψ'(u) = 2κu` cancels it, so
  `A = iθ𝒜_+` is regular and nonvanishing where each amplitude separately is not.
* **`eq:sinc-upper` at a fixed microscopic parameter** (`tendsto_edgeRatio`,
  `tendsto_edgeRatio_edgeProfile`, `tendsto_edgeRatio_of_twoCluster`).  Along any edge
  scaling with `nθ_n → L ≠ 0`, the ratio `𝒟_{n,k}(p)/𝒟_{n,k}(p_*)` converges to `sinc L`,
  and `L = π√(λ/𝒞)` by `eq:edge-morse`.  The `O(q^n|𝔯_+|^{-n})` remainder is handled
  (`tendsto_rem_of_geometric`, `tendsto_rem_div_divSine_zero`,
  `tendsto_div_add_of_negligible`), so `𝒟_{n,k}` itself is the object in the conclusion.

  No Cauchy estimate enters, and no stationary-phase or Laplace-method input: unlike the
  abstract `O(1/n)` perturbation of the sibling paper's `EdgePerturbation`, the deviation
  from the exponential model here is the explicit analytic pair `A`, `Lg`, and the exponent
  splits as `n\,Lg(θ_n) = n\,Lg(0) + i\,nθ_n + (nθ_n)(g(θ_n)/θ_n)` with the last factor
  tending to `g'(0) = 0`.

What is **not** proved, and is the residual between this module and `SincEdge`'s `hunif`:

* ~~**Local uniformity in `λ`.**~~  **Closed, in `EdgeUniform`.**  What is proved *here* is
  still convergence at each `λ` separately, along an arbitrary edge-scaling sequence.  But
  the rewrite this bullet said was missing exists: `EdgeUniform.tendstoUniformlyOn_edgeRatio`
  is `tendsto_edgeRatio` restated against exactly the inputs compactness makes uniform — `hθ`
  uniform on `s`, and `L` bounded above and below there — and
  `EdgeUniform.tendstoUniformlyOn_edgeProfile`'s conclusion **is** `hunif`.  `EdgeLattice`
  applies it, so the lattice statement no longer assumes it.  No Vitali or normal-families
  theorem was needed, and none is used.
* **Uniform convergence of the derivatives**, which `ZeroCounting`'s index matching needs
  on top of `hunif`.  Nothing here addresses it.
* **The hypotheses of `tendsto_edgeRatio_of_twoCluster` at the paper's own `𝒟_{n,k}`** —
  `hDθ`, `hD0`, `hr`, `hs`, the two-cluster representation with a negligible remainder.  The
  *expansion* half is no longer a gap: `DeformAndreief.deformStep_andreief` supplies the whole
  `DeformStep` hypothesis for the paper's integrand, so `Closures.torusIntegral_deform_expansion`
  holds at every `k` **and so does its instantiation** — `Closures`' own docstring records that,
  and the reading of it as still open was stale.  What remains is the *estimate* half, the
  negligibility of `r` and `s`, which is `prop:app-local-extraction` at packet size `k+1` and
  reaches `MixedRatio.norm_mixed_le_gap_mul_rootTerm` with `hgap` from
  `GapDischarge.hgap_of_pointwise`.  That is an assembly, not an absence.

`../scripts/verify_lean_two_cluster.py` checks every identity stated here on an exact edge
model, including `eq:beta-shift` in two independent forms and `eq:root-upper` with the
`β_{k,±}` shift separated from the unshifted form by its convergence rate.

Sorry-free.
-/
import Mathlib
import EdreiClass.SincEdge
import EdreiClass.Confluence

open Filter Topology Set

namespace EdreiClass

/-! ## The divided sine of `eq:edge-analytic` -/

/-- Paper §9 `eq:edge-analytic` — the divided sine
`(Φ(θ) − Φ(−θ))/(iθ)`, with the removable value at `θ = 0` filled in. -/
noncomputable def divSine (Φ : ℂ → ℂ) (θ : ℂ) : ℂ :=
  if θ = 0 then -2 * Complex.I * deriv Φ 0 else (Φ θ - Φ (-θ)) / (Complex.I * θ)

@[simp] theorem divSine_zero (Φ : ℂ → ℂ) :
    divSine Φ 0 = -2 * Complex.I * deriv Φ 0 := ite_eq_left rfl

theorem divSine_of_ne_zero {Φ : ℂ → ℂ} {θ : ℂ} (hθ : θ ≠ 0) :
    divSine Φ θ = (Φ θ - Φ (-θ)) / (Complex.I * θ) := ite_eq_right hθ

/-- **Paper §9 `lem:edge-normal-form`, the evenness clause.**  Both sides of
`eq:edge-analytic` are even in `θ`, hence single-valued in `p`: the two sheets of the
double cover are exchanged by `θ ↦ −θ`, and the divided sine does not see the exchange.
This is what makes the limit profile `sinc(π√(λ/𝒞))` single-valued, and it is an identity,
not an estimate. -/
@[simp] theorem divSine_neg (Φ : ℂ → ℂ) (θ : ℂ) : divSine Φ (-θ) = divSine Φ θ := by
  rcases eq_or_ne θ 0 with rfl | hθ
  · simp
  · rw [divSine_of_ne_zero (neg_ne_zero.mpr hθ), divSine_of_ne_zero hθ, neg_neg,
      show Complex.I * -θ = -(Complex.I * θ) by ring,
      show Φ (-θ) - Φ θ = -(Φ θ - Φ (-θ)) by ring, neg_div_neg_eq]

/-! ## `prop:two-cluster` in the edge coordinate

`eq:two-cluster` is a sum over the two selected `k`-subsets, and the substitution
`𝒜_± = A(±θ)/(±iθ)` of `lem:edge-normal-form` collapses it to the divided sine of one
profile.  The sheet exchange is `θ ↦ -θ`: it carries `𝒜_+` to `𝒜_-` and `𝔯_+` to `𝔯_-`,
so one amplitude and one root product, each read on both sheets, is all that appears. -/

/-- **Paper §9, `eq:two-cluster` to `eq:edge-analytic`.**  With `𝒜_-(θ) = 𝒜_+(-θ)` and
`𝔯_-(θ) = 𝔯_+(-θ)` — the sheet exchange of `lem:edge-normal-form` — the two-cluster
principal sum is the divided sine of `Φ(θ) = A(θ)𝔯_+(θ)^{-n}`, `A(θ) = iθ𝒜_+(θ)`.

The identity is exact; the `O(q^n|𝔯_+|^{-n})` remainder of `eq:two-cluster` rides along
unchanged and is handled where it is bounded. -/
theorem two_cluster_eq_divSine (Amp P : ℂ → ℂ) {θ : ℂ} (hθ : θ ≠ 0) :
    Amp θ * P θ + Amp (-θ) * P (-θ)
      = divSine (fun z => Complex.I * z * Amp z * P z) θ := by
  rw [divSine_of_ne_zero hθ]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp
  ring

/-! ## The analytic edge profile

Paper §9 `eq:edge-analytic`.  `Φ_n(θ) = A(θ)𝔯_+(θ)^{-n}`, written through a branch `Lg`
of `log 𝔯_+` so that the `n`-th power is an exponential and the `n`-dependence sits in one
place. -/

/-- Paper §9 `eq:edge-analytic` — the analytic edge profile `A(θ)e^{-n\,Lg(θ)}`. -/
noncomputable def edgeProfileFn (A Lg : ℂ → ℂ) (n : ℕ) (θ : ℂ) : ℂ :=
  A θ * Complex.exp (-((n : ℂ) * Lg θ))

/-- The critical value of `eq:edge-analytic`: differentiating the profile at the edge
gives `Φ_n'(0) = 𝔯_+(0)^{-n}(A'(0) - nA(0)\,Lg'(0))`.  Under the normalization
`Lg'(0) = i` of `eq:edge-theta` the second term is `-inA(0)`, which is the `n + β_{k,±}`
of the paper's divided sine at `λ = 0`. -/
theorem hasDerivAt_edgeProfileFn {A Lg : ℂ → ℂ} {a' l' : ℂ}
    (hA : HasDerivAt A a' 0) (hLg : HasDerivAt Lg l' 0) (n : ℕ) :
    HasDerivAt (edgeProfileFn A Lg n)
      (Complex.exp (-((n : ℂ) * Lg 0)) * (a' - (n : ℂ) * A 0 * l')) 0 := by
  have h1 : HasDerivAt (fun z => -((n : ℂ) * Lg z)) (-((n : ℂ) * l')) 0 :=
    (hLg.const_mul (n : ℂ)).neg
  have h2 := h1.cexp
  have h3 := hA.mul h2
  refine h3.congr_deriv ?_
  ring

theorem deriv_edgeProfileFn {A Lg : ℂ → ℂ} {a' l' : ℂ}
    (hA : HasDerivAt A a' 0) (hLg : HasDerivAt Lg l' 0) (n : ℕ) :
    deriv (edgeProfileFn A Lg n) 0
      = Complex.exp (-((n : ℂ) * Lg 0)) * (a' - (n : ℂ) * A 0 * l') :=
  (hasDerivAt_edgeProfileFn hA hLg n).deriv

/-! ## The microscopic limit `eq:sinc-upper`

Two elementary limits carry the whole step.  The edge scaling puts `θ_n` at distance
`O(1/n)` from the edge with `nθ_n` convergent; the profile's exponent is then
`n\,Lg(θ_n) = n\,Lg(0) + i\,nθ_n + n\,g(θ_n)` with `g(θ) = O(θ^2)`, so the last term is
`(nθ_n)·(g(θ_n)/θ_n) → 0`.  No Cauchy estimate and no stationary-phase input enters: the
perturbation is not an abstract `O(1/n)` but the explicit analytic pair `A`, `Lg`. -/

/-- If `n·w_n` converges then `w_n → 0`. -/
theorem tendsto_zero_of_nat_mul {w : ℕ → ℂ} {M : ℂ}
    (hw : Tendsto (fun n : ℕ => (n : ℂ) * w n) atTop (𝓝 M)) :
    Tendsto w atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hb : Tendsto (fun n : ℕ => ‖(n : ℂ) * w n‖ / (n : ℝ)) atTop (𝓝 0) :=
    hw.norm.div_atTop tendsto_natCast_atTop_atTop
  refine hb.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [norm_mul, Complex.norm_natCast]
  field_simp

/-- **The exponent along the edge scaling.**  For `g` differentiable at the origin and a
sequence with `n·w_n → M ≠ 0`, one has `n(g(w_n) - g(0)) → M g'(0)`.  Applied to
`Lg` this is the statement that the microscopic exponent is `i·nθ_n` to leading order, the
`O(θ^2)` part of `Lg` contributing nothing in the limit. -/
theorem tendsto_nat_mul_sub_of_hasDerivAt {g : ℂ → ℂ} {d : ℂ} (hg : HasDerivAt g d 0)
    {w : ℕ → ℂ} {M : ℂ} (hM : M ≠ 0)
    (hw : Tendsto (fun n : ℕ => (n : ℂ) * w n) atTop (𝓝 M)) :
    Tendsto (fun n : ℕ => (n : ℂ) * (g (w n) - g 0)) atTop (𝓝 (M * d)) := by
  have hw0 : Tendsto w atTop (𝓝 0) := tendsto_zero_of_nat_mul hw
  have hne : ∀ᶠ n : ℕ in atTop, w n ≠ 0 := by
    filter_upwards [hw.eventually_ne hM] with n hn
    rintro h
    exact hn (by rw [h, mul_zero])
  have hwn : Tendsto w atTop (𝓝[≠] (0 : ℂ)) := tendsto_nhdsWithin_iff.mpr ⟨hw0, hne⟩
  have hslope : Tendsto (slope g 0) (𝓝[≠] (0 : ℂ)) (𝓝 d) :=
    hasDerivAt_iff_tendsto_slope.mp hg
  refine Tendsto.congr' ?_ (hw.mul (hslope.comp hwn))
  filter_upwards [hne] with n hn
  simp only [Function.comp_apply, slope_def_field, sub_zero]
  field_simp

/-- `e^{-iL} - e^{iL} = -2i\sin L`. -/
private theorem exp_sub_exp_eq (L : ℂ) :
    Complex.exp (-(L * Complex.I)) - Complex.exp (L * Complex.I)
      = -2 * Complex.I * Complex.sin L := by
  rw [Complex.sin]
  simp only [neg_mul]
  linear_combination (Complex.exp (-(L * Complex.I)) - Complex.exp (L * Complex.I)) *
    Complex.I_sq

/-- **The edge ratio as a quotient of two convergent families.**  For `θ ≠ 0` and a
nonvanishing critical factor `a' - nA(0)l'`, the ratio of divided sines is `T_n(θ)/D_n(θ)`
with

  `T_n(θ) = A(θ)e^{-n(Lg θ - Lg 0)} - A(-θ)e^{-n(Lg(-θ) - Lg 0)}`,
  `D_n(θ) = 2(θ a' - (nθ)A(0)l')`,

the common factor `e^{-n Lg 0}` canceling.  Both families converge along an edge scaling,
which is what `tendsto_edgeRatio` and `EdgeUniform.tendstoUniformlyOn_edgeRatio` use. -/
theorem edgeRatio_eq_div {A Lg : ℂ → ℂ} {a' l' : ℂ}
    (hA : HasDerivAt A a' 0) (hLg : HasDerivAt Lg l' 0) (n : ℕ) {θ : ℂ} (hθn : θ ≠ 0)
    (hfac : a' - (n : ℂ) * A 0 * l' ≠ 0) :
    divSine (edgeProfileFn A Lg n) θ / divSine (edgeProfileFn A Lg n) 0
      = (A θ * Complex.exp (-((n : ℂ) * (Lg θ - Lg 0)))
          - A (-θ) * Complex.exp (-((n : ℂ) * (Lg (-θ) - Lg 0))))
        / (2 * (θ * a' - (n : ℂ) * θ * A 0 * l')) := by
  have hsplit : 2 * (θ * a' - (n : ℂ) * θ * A 0 * l')
      = 2 * θ * (a' - (n : ℂ) * A 0 * l') := by ring
  have hnum : edgeProfileFn A Lg n θ - edgeProfileFn A Lg n (-θ)
      = Complex.exp (-((n : ℂ) * Lg 0)) * (A θ * Complex.exp (-((n : ℂ) * (Lg θ - Lg 0)))
          - A (-θ) * Complex.exp (-((n : ℂ) * (Lg (-θ) - Lg 0)))) := by
    have hE : ∀ z : ℂ, Complex.exp (-((n : ℂ) * Lg z))
        = Complex.exp (-((n : ℂ) * Lg 0)) * Complex.exp (-((n : ℂ) * (Lg z - Lg 0))) := by
      intro z
      rw [← Complex.exp_add]
      congr 1
      ring
    simp only [edgeProfileFn]
    rw [hE θ, hE (-θ)]
    ring
  have hEne : Complex.exp (-((n : ℂ) * Lg 0)) ≠ 0 := Complex.exp_ne_zero _
  rw [divSine_of_ne_zero hθn, hnum, divSine_zero, deriv_edgeProfileFn hA hLg n, hsplit]
  field_simp
  rw [Complex.I_sq]
  ring

/-- **The limit of the edge ratio**, `(ce^{-iL} - ce^{iL})/(-2Lci) = sinc L`. -/
theorem divSineLimit_eq_csinc {c L : ℂ} (hc : c ≠ 0) (hL : L ≠ 0) :
    (c * Complex.exp (-(L * Complex.I)) - c * Complex.exp (L * Complex.I))
      / (-2 * L * c * Complex.I) = csinc L := by
  rw [csinc_of_ne_zero hL,
    show c * Complex.exp (-(L * Complex.I)) - c * Complex.exp (L * Complex.I)
      = c * (Complex.exp (-(L * Complex.I)) - Complex.exp (L * Complex.I)) from by ring,
    exp_sub_exp_eq]
  field_simp

/-- **Paper §9 `thm:two-sinc`, `eq:sinc-upper` — the microscopic edge limit.**

Let `Φ_n(θ) = A(θ)e^{-n\,Lg(θ)}` be the analytic edge profile of `eq:edge-analytic`, with
`A` differentiable at the edge and `A(0) ≠ 0`, and with the uniformizer normalized by
`eq:edge-theta`, which is exactly `Lg'(0) = i` (see `exists_edgeInverse`).  Along any
edge scaling `θ_n` with `nθ_n → L ≠ 0`,

  `𝒟_{n,k}(p)/𝒟_{n,k}(p_*) = divSine Φ_n (θ_n)/divSine Φ_n 0 → sinc L`.

With `L = π√(λ/𝒞_{k,±})`, supplied by `eq:edge-morse`, this is `eq:sinc-upper` and
`eq:sinc-lower`.

Every step is an elementary limit.  The exponential `e^{-n\,Lg(0)}` cancels between
numerator and denominator, and what is left is `T_n/(2(θ_na'(0) - (nθ_n)A(0)i))`, whose
numerator converges by `tendsto_nat_mul_sub_of_hasDerivAt` and whose denominator converges
to `-2iLA(0) ≠ 0`.  The divided sine at `λ = 0` supplies the `n` that makes the ratio
finite: this is the paper's "dividing by the value at `λ = 0`, where the divided sine
equals `n + β_{k,±} + O(n^{-1})`". -/
theorem tendsto_edgeRatio {A Lg : ℂ → ℂ} {a' : ℂ}
    (hA : HasDerivAt A a' 0) (hA0 : A 0 ≠ 0)
    (hLg : HasDerivAt Lg Complex.I 0)
    {θ : ℕ → ℂ} {L : ℂ} (hL : L ≠ 0)
    (hθ : Tendsto (fun n : ℕ => (n : ℂ) * θ n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ =>
        divSine (edgeProfileFn A Lg n) (θ n) / divSine (edgeProfileFn A Lg n) 0)
      atTop (𝓝 (csinc L)) := by
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hθ0 : Tendsto θ atTop (𝓝 0) := tendsto_zero_of_nat_mul hθ
  have hθne : ∀ᶠ n : ℕ in atTop, θ n ≠ 0 := by
    filter_upwards [hθ.eventually_ne hL] with n hn
    rintro h
    exact hn (by rw [h, mul_zero])
  -- the two exponent limits
  have hexp₁ : Tendsto (fun n : ℕ => (n : ℂ) * (Lg (θ n) - Lg 0)) atTop
      (𝓝 (L * Complex.I)) := tendsto_nat_mul_sub_of_hasDerivAt hLg hL hθ
  have hθneg : Tendsto (fun n : ℕ => (n : ℂ) * (-θ n)) atTop (𝓝 (-L)) := by
    simpa using hθ.neg
  have hexp₂ : Tendsto (fun n : ℕ => (n : ℂ) * (Lg (-θ n) - Lg 0)) atTop
      (𝓝 (-L * Complex.I)) :=
    tendsto_nat_mul_sub_of_hasDerivAt hLg (neg_ne_zero.mpr hL) hθneg
  -- the amplitude limits
  have hAc : Tendsto A (𝓝 0) (𝓝 (A 0)) := hA.continuousAt
  have hA₁ : Tendsto (fun n : ℕ => A (θ n)) atTop (𝓝 (A 0)) := hAc.comp hθ0
  have hA₂ : Tendsto (fun n : ℕ => A (-θ n)) atTop (𝓝 (A 0)) := by
    refine hAc.comp ?_
    simpa using hθ0.neg
  -- the numerator
  set T : ℕ → ℂ := fun n =>
    A (θ n) * Complex.exp (-((n : ℂ) * (Lg (θ n) - Lg 0)))
      - A (-θ n) * Complex.exp (-((n : ℂ) * (Lg (-θ n) - Lg 0))) with hTdef
  have hexp₂' : Tendsto (fun n : ℕ => -((n : ℂ) * (Lg (-θ n) - Lg 0))) atTop
      (𝓝 (L * Complex.I)) := by
    rw [show (L * Complex.I : ℂ) = -(-L * Complex.I) from by ring]
    exact hexp₂.neg
  have hT : Tendsto T atTop
      (𝓝 (A 0 * Complex.exp (-(L * Complex.I)) - A 0 * Complex.exp (L * Complex.I))) :=
    Tendsto.sub (hA₁.mul hexp₁.neg.cexp) (hA₂.mul hexp₂'.cexp)
  -- the denominator
  set D : ℕ → ℂ := fun n => 2 * (θ n * a' - ((n : ℂ) * θ n) * A 0 * Complex.I) with hDdef
  have hD : Tendsto D atTop (𝓝 (2 * (0 * a' - L * A 0 * Complex.I))) := by
    refine Tendsto.const_mul 2 (Tendsto.sub (hθ0.mul_const a') ?_)
    exact (hθ.mul_const (A 0)).mul_const Complex.I
  have hDval : (2 : ℂ) * (0 * a' - L * A 0 * Complex.I) = -2 * L * A 0 * Complex.I := by ring
  rw [hDval] at hD
  have hDne : (-2 : ℂ) * L * A 0 * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hL) hA0) hI
  -- the ratio is `T/D` wherever `D` does not vanish
  have hkey : (fun n : ℕ =>
      divSine (edgeProfileFn A Lg n) (θ n) / divSine (edgeProfileFn A Lg n) 0)
      =ᶠ[atTop] fun n : ℕ => T n / D n := by
    filter_upwards [hθne, hD.eventually_ne hDne] with n hθn hDn
    have hsplit : D n = 2 * θ n * (a' - (n : ℂ) * A 0 * Complex.I) := by rw [hDdef]; ring
    have hfac : a' - (n : ℂ) * A 0 * Complex.I ≠ 0 := by
      intro h
      exact hDn (by rw [hsplit, h, mul_zero])
    exact edgeRatio_eq_div hA hLg n hθn hfac
  refine Tendsto.congr' hkey.symm ?_
  have hval := divSineLimit_eq_csinc hA0 hL
  rw [← hval]
  exact hT.div hD hDne

/-- **Paper §9 `eq:sinc-upper` and `eq:sinc-lower`, in the paper's own variables.**  The
limit `L` of `nθ_n` is `π√(λ/𝒞_{k,±})` by `eq:edge-morse`, and there the limit profile is
`SincEdge`'s `edgeProfile`, i.e. `sinc(π√(λ/𝒞))`. -/
theorem tendsto_edgeRatio_edgeProfile {A Lg : ℂ → ℂ} {a' : ℂ}
    (hA : HasDerivAt A a' 0) (hA0 : A 0 ≠ 0) (hLg : HasDerivAt Lg Complex.I 0)
    {C lam : ℝ} (hC : 0 < C) (hlam : 0 < lam) {θ : ℕ → ℂ}
    (hθ : Tendsto (fun n : ℕ => (n : ℂ) * θ n) atTop (𝓝 ((edgeArg C lam : ℝ) : ℂ))) :
    Tendsto (fun n : ℕ =>
        divSine (edgeProfileFn A Lg n) (θ n) / divSine (edgeProfileFn A Lg n) 0)
      atTop (𝓝 ((edgeProfile C lam : ℝ) : ℂ)) := by
  have hpos : 0 < edgeArg C lam :=
    mul_pos Real.pi_pos (Real.sqrt_pos.mpr (div_pos hlam hC))
  have hne : ((edgeArg C lam : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have h := tendsto_edgeRatio hA hA0 hLg hne hθ
  rwa [csinc_ofReal] at h

/-! ## `lem:edge-normal-form`: the uniformizer `eq:edge-theta`

The normalization is the whole point of `eq:edge-theta`, and it is an identity rather than
an expansion.  Writing `Lg` for a branch of `log 𝔯_+` in the Morse coordinate, the sheet
exchange is `𝔯_-(u) = 𝔯_+(-u)`, so `θ = (1/2i)log(𝔯_+/𝔯_-)` is `(Lg(u) - Lg(-u))/(2i)` —
manifestly odd, with no branch to choose.  In the `θ` coordinate the logarithm then has
derivative exactly `i` at the edge, which is what leaves the error of `eq:root-upper` at
fourth order rather than third. -/

/-- Paper §9 `eq:edge-theta` — the local uniformizer `θ = (1/2i)\log(𝔯_+/𝔯_-)`, written on
a branch `Lg` of `\log 𝔯_+` through the sheet exchange `𝔯_-(u) = 𝔯_+(-u)`. -/
noncomputable def edgeTheta (Lg : ℂ → ℂ) (u : ℂ) : ℂ := (Lg u - Lg (-u)) / (2 * Complex.I)

@[simp] theorem edgeTheta_zero (Lg : ℂ → ℂ) : edgeTheta Lg 0 = 0 := by
  simp [edgeTheta]

/-- **Paper §9 `lem:edge-normal-form`.**  `θ` is odd — exactly, not to leading order.  The
sheet exchange `u ↦ -u` swaps `𝔯_+` and `𝔯_-`, and the definition `eq:edge-theta` is
antisymmetric in them. -/
@[simp] theorem edgeTheta_neg (Lg : ℂ → ℂ) (u : ℂ) : edgeTheta Lg (-u) = -edgeTheta Lg u := by
  rw [edgeTheta, edgeTheta, neg_neg, ← neg_div]
  ring_nf

/-- **Paper §9 `eq:edge-theta` as an identity.**  `\log 𝔯_+ - \log 𝔯_- = 2iθ`. -/
theorem two_mul_I_mul_edgeTheta (Lg : ℂ → ℂ) (u : ℂ) :
    2 * Complex.I * edgeTheta Lg u = Lg u - Lg (-u) := by
  rw [edgeTheta]
  field_simp

/-- **Paper §9 `lem:edge-normal-form`, `Θ = Θ_* + θ`.**  On the band side the two branches
are conjugate, and then the argument of `𝔯_+` exceeds its value at the edge by exactly `θ`:
the normalization makes the phase law an identity, so the zero locations of `eq:edge-sine`
are `nθ - δ(θ) ∈ πℤ` with no expansion error in the phase. -/
theorem edgeTheta_eq_im {Lg : ℂ → ℂ} {u : ℂ}
    (h : Lg (-u) - Lg 0 = starRingEnd ℂ (Lg u - Lg 0)) :
    edgeTheta Lg u = (((Lg u).im - (Lg 0).im : ℝ) : ℂ) := by
  have h2 := two_mul_I_mul_edgeTheta Lg u
  have hsub : Lg u - Lg (-u) = (Lg u - Lg 0) - starRingEnd ℂ (Lg u - Lg 0) := by
    rw [← h]; ring
  rw [hsub, Complex.sub_conj, Complex.sub_im] at h2
  have hcancel : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  refine mul_left_cancel₀ hcancel ?_
  rw [h2]
  push_cast
  ring

theorem analyticAt_edgeTheta {Lg : ℂ → ℂ} (hLg : AnalyticAt ℂ Lg 0) :
    AnalyticAt ℂ (edgeTheta Lg) 0 := by
  have h1 : AnalyticAt ℂ Lg ((fun u : ℂ => -u) 0) := by simpa using hLg
  have hn : AnalyticAt ℂ (fun u : ℂ => Lg (-u)) 0 := by
    simpa [Function.comp_def] using h1.comp (analyticAt_id.neg)
  exact (hLg.sub hn).div_const

/-- **Paper §9 `lem:edge-normal-form`.**  `θ` has nonvanishing derivative at the edge:
`θ'(0) = Lg'(0)/i`.  With `Lg = \log 𝔯_+ = \log(𝔯_I ψ)` in the Morse coordinate this is
`1/(iτ)`, which is the paper's "nonvanishing derivative there". -/
theorem hasDerivAt_edgeTheta {Lg : ℂ → ℂ} {l' : ℂ} (h : HasDerivAt Lg l' 0) :
    HasDerivAt (edgeTheta Lg) (l' / Complex.I) 0 := by
  have h0 : HasDerivAt (fun u : ℂ => -u) (-1 : ℂ) 0 := hasDerivAt_neg' 0
  have h1 : HasDerivAt Lg l' ((fun u : ℂ => -u) 0) := by simpa using h
  have hneg : HasDerivAt (fun u : ℂ => Lg (-u)) (-l') 0 := by
    simpa [Function.comp_def] using h1.comp (0 : ℂ) h0
  have hd := (h.sub hneg).div_const (2 * Complex.I)
  refine hd.congr_deriv ?_
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp
  ring

/-- **Paper §9 `lem:edge-normal-form`, the normalization of `eq:edge-theta`.**

`θ` is an odd analytic function of the Morse coordinate with `θ'(0) = Lg'(0)/i ≠ 0`, so it
inverts analytically; and in the `θ` coordinate the branch `\log 𝔯_+` has derivative
**exactly `i`** at the edge, whatever `Lg'(0)` was.  That is the content of the
normalization: `Θ = Θ_* + θ` is an identity, and the paper's `O_{k,j}(n^{-4})` in
`eq:root-upper` — rather than `O(n^{-3})` — is what it buys.

The inverse comes from the analytic inverse function theorem, which the pinned Mathlib
revision carries as `AnalyticAt.analyticAt_localInverse`. -/
theorem exists_edgeInverse {Lg : ℂ → ℂ} {l' : ℂ} (hLg : AnalyticAt ℂ Lg 0)
    (hd : HasDerivAt Lg l' 0) (hl : l' ≠ 0) :
    ∃ uof : ℂ → ℂ, AnalyticAt ℂ uof 0 ∧ uof 0 = 0 ∧
      deriv uof 0 = Complex.I / l' ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), edgeTheta Lg (uof z) = z) ∧
      HasDerivAt (fun z => Lg (uof z)) Complex.I 0 := by
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hΘa : AnalyticAt ℂ (edgeTheta Lg) 0 := analyticAt_edgeTheta hLg
  have hΘd : HasDerivAt (edgeTheta Lg) (l' / Complex.I) 0 := hasDerivAt_edgeTheta hd
  have hΘdv : deriv (edgeTheta Lg) 0 = l' / Complex.I := hΘd.deriv
  have hΘne : deriv (edgeTheta Lg) 0 ≠ 0 := by rw [hΘdv]; exact div_ne_zero hl hI
  set uof := hΘa.hasStrictDerivAt.localInverse _ _ _ hΘne with huofdef
  have hua : AnalyticAt ℂ uof (edgeTheta Lg 0) := hΘa.analyticAt_localInverse hΘne
  have hu0 : uof (edgeTheta Lg 0) = 0 := HasStrictFDerivAt.localInverse_apply_image ..
  have hright : ∀ᶠ z in 𝓝 (edgeTheta Lg 0), edgeTheta Lg (uof z) = z :=
    hΘa.hasStrictDerivAt.eventually_right_inverse ..
  have hud : deriv uof (edgeTheta Lg 0) = (deriv (edgeTheta Lg) 0)⁻¹ :=
    (hΘa.hasStrictDerivAt.to_localInverse (hf' := hΘne)).hasDerivAt.deriv
  rw [edgeTheta_zero] at hua hu0 hright hud
  have hudv : deriv uof 0 = Complex.I / l' := by
    rw [hud, hΘdv, inv_div]
  refine ⟨uof, hua, hu0, hudv, hright, ?_⟩
  have huD : HasDerivAt uof (Complex.I / l') 0 := by
    have := hua.differentiableAt.hasDerivAt
    rwa [hudv] at this
  have hLgD : HasDerivAt Lg l' (uof 0) := by rw [hu0]; exact hd
  have hcomp := hLgD.comp (0 : ℂ) huD
  refine (by simpa [Function.comp_def] using hcomp : HasDerivAt (fun z => Lg (uof z))
    (l' * (Complex.I / l')) 0).congr_deriv ?_
  field_simp

/-! ## `lem:edge-normal-form`: the parameter is an even analytic function of `θ`

The level equation `f(t_±) = 1 - 1/p` composed with the Morse normal form
`f(ψ(u)) = f(τ) + κu²` of `Confluence.exists_morse_inverse` is `1/p = 1/p_* - κu²`,
exactly.  So `p` is the explicit even analytic function below, and `eq:edge-morse` is a
computation rather than an estimate. -/

/-- Paper §9 `lem:edge-normal-form` — the parameter in the Morse coordinate,
`p(u) = (p_*^{-1} - κu²)^{-1}`. -/
noncomputable def edgeParam (pc κ u : ℂ) : ℂ := (pc⁻¹ - κ * u ^ 2)⁻¹

@[simp] theorem edgeParam_zero (pc κ : ℂ) : edgeParam pc κ 0 = pc := by
  simp [edgeParam]

/-- **Paper §9 `lem:edge-normal-form`.**  `p` is an even function of the Morse coordinate,
hence — `θ` being odd — an even analytic function of `θ`.  This is why the two sheets give
one parameter and the profile is single-valued in `p`. -/
@[simp] theorem edgeParam_neg (pc κ u : ℂ) : edgeParam pc κ (-u) = edgeParam pc κ u := by
  rw [edgeParam, edgeParam, neg_sq]

/-- **Paper §9, the level equation at the edge.**  `f(t) = 1 - 1/p` with the Morse normal
form `f(ψ(u)) = f(τ) + κu²` and `f(τ) = 1 - 1/p_*` is exactly `p = edgeParam p_* κ u`. -/
theorem edgeParam_level (pc κ u : ℂ) :
    1 - (edgeParam pc κ u)⁻¹ = (1 - pc⁻¹) + κ * u ^ 2 := by
  rw [edgeParam, inv_inv]; ring

/-- **Paper §9 `eq:edge-morse`, exact form.**  `p - p_* = p_*^2κu^2/(1 - p_*κu^2)`; the
`O(θ^4)` of the paper is the deviation of the denominator from `1`. -/
theorem edgeParam_sub (pc κ u : ℂ) (hpc : pc ≠ 0) (hden : pc⁻¹ - κ * u ^ 2 ≠ 0) :
    edgeParam pc κ u - pc = pc ^ 2 * κ * u ^ 2 / (1 - pc * κ * u ^ 2) := by
  have h1 : 1 - pc * κ * u ^ 2 = pc * (pc⁻¹ - κ * u ^ 2) := by field_simp
  have hne1 : 1 - pc * κ * u ^ 2 ≠ 0 := by rw [h1]; exact mul_ne_zero hpc hden
  rw [edgeParam, eq_div_iff hne1, h1]
  field_simp
  ring

/-- **Paper §9 `eq:Cpm` in the Morse coordinate.**  `𝒞_{k,±}/π² = p_*^2κτ²` with
`κ = f''(τ)/2`: the edge constant of `eq:Cpm` is exactly the quadratic coefficient the
Morse normal form produces. -/
theorem scaleConst_div_pi_sq (pc tau f2 : ℝ) :
    scaleConst pc tau f2 / Real.pi ^ 2 = pc ^ 2 * kappa f2 * tau ^ 2 := by
  rw [scaleConst, kappa]
  field_simp [Real.pi_ne_zero]

/-- **Paper §9 `eq:edge-morse` along the edge scaling.**  If `n·u_n → M` then
`n²(p_* - p(u_n)) → -p_*^2κM²`.  With `M = iτL` this is `p_*^2κτ²L² = (𝒞/π²)L²`, so the
paper's `p = p_* - λ/n²` corresponds to `L = π√(λ/𝒞)`: the microscopic parameter and the
limit of the uniformizer determine each other, which is `θ = (π/n)√(λ/𝒞) + O(n^{-3})`. -/
theorem tendsto_nat_sq_mul_edgeParam {pc κ : ℂ} (hpc : pc ≠ 0) {u : ℕ → ℂ} {M : ℂ}
    (hu : Tendsto (fun n : ℕ => (n : ℂ) * u n) atTop (𝓝 M)) :
    Tendsto (fun n : ℕ => (n : ℂ) ^ 2 * (pc - edgeParam pc κ (u n))) atTop
      (𝓝 (-(pc ^ 2 * κ * M ^ 2))) := by
  have hu0 : Tendsto u atTop (𝓝 0) := tendsto_zero_of_nat_mul hu
  have hnum : Tendsto (fun n : ℕ => -(pc ^ 2 * κ * ((n : ℂ) * u n) ^ 2)) atTop
      (𝓝 (-(pc ^ 2 * κ * M ^ 2))) := ((hu.pow 2).const_mul _).neg
  have hden : Tendsto (fun n : ℕ => 1 - pc * κ * u n ^ 2) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (((hu0.pow 2).const_mul (pc * κ)))
  have hlim : Tendsto (fun n : ℕ =>
      -(pc ^ 2 * κ * ((n : ℂ) * u n) ^ 2) / (1 - pc * κ * u n ^ 2)) atTop
      (𝓝 (-(pc ^ 2 * κ * M ^ 2))) := by
    have h : Tendsto (fun n : ℕ =>
        -(pc ^ 2 * κ * ((n : ℂ) * u n) ^ 2) / (1 - pc * κ * u n ^ 2)) atTop
        (𝓝 (-(pc ^ 2 * κ * M ^ 2) / 1)) := hnum.div hden one_ne_zero
    rwa [div_one] at h
  refine hlim.congr' ?_
  filter_upwards [hden.eventually_ne one_ne_zero] with n hn
  have hd : pc⁻¹ - κ * u n ^ 2 ≠ 0 := by
    intro hc
    apply hn
    rw [show (1 : ℂ) - pc * κ * u n ^ 2 = pc * (pc⁻¹ - κ * u n ^ 2) from by field_simp, hc,
      mul_zero]
  have h := edgeParam_sub pc κ (u n) hpc hd
  rw [show (pc - edgeParam pc κ (u n)) = -(edgeParam pc κ (u n) - pc) from by ring, h]
  field_simp

/-! ## `lem:edge-normal-form`: the amplitude `A = iθ𝒜_+`

`𝒜_± = W(p)g(t_±)/(p f'(t_±))` with `g(t) = t^{-k}∏_{ν<k}(t - t_ν)^2`.  At the edge
`f'(t_+)` has a simple zero, so each amplitude separately blows up and only `iθ𝒜_+` is
regular — the paper's "since `f'(t_+)` has a simple zero in `θ` at the origin, `A` is
analytic with `A(0) ≠ 0`".  The cancellation is the Morse chain identity
`f'(ψ(u))ψ'(u) = 2κu` that `Confluence.quadratic_cancellation_limit` establishes on the way
to `eq:app-quadratic-limit`: dividing by it trades the vanishing residue denominator for
the nonvanishing `ψ'`. -/

/-- **Paper §9 `lem:edge-normal-form`, the amplitude.**  Multiplying `𝒜_+` by the Morse
coordinate cancels the vanishing residue denominator: `u𝒜_+(u) = G(u)ψ'(u)/(2κp(u))`,
whose right-hand side has no pole at the edge. -/
theorem amplitude_mul_eq {f ψ P G : ℂ → ℂ} {κ u : ℂ} (hκ : κ ≠ 0) (hu : u ≠ 0)
    (hP : P u ≠ 0) (hdψ : deriv ψ u ≠ 0)
    (hchain : deriv f (ψ u) * deriv ψ u = 2 * κ * u) :
    u * (G u / (P u * deriv f (ψ u))) = G u * deriv ψ u / (2 * κ * P u) := by
  have hf : deriv f (ψ u) = 2 * κ * u / deriv ψ u := (eq_div_iff hdψ).mpr hchain
  rw [hf]
  field_simp

/-- **Paper §9 `lem:edge-normal-form`, `A(0) ≠ 0`.**  The regularized amplitude is analytic
at the edge and does not vanish there: `G(0)` is `W(p_*)g(τ)`, nonzero by
`eq:Asubset-closed`, and `ψ'(0) = 1`. -/
theorem analyticAt_amplitudeExt {ψ P G : ℂ → ℂ} {κ : ℂ} (hκ : κ ≠ 0)
    (hG : AnalyticAt ℂ G 0) (hP : AnalyticAt ℂ P 0) (hψ : AnalyticAt ℂ (deriv ψ) 0)
    (hP0 : P 0 ≠ 0) :
    AnalyticAt ℂ (fun u => G u * deriv ψ u / (2 * κ * P u)) 0 :=
  (hG.mul hψ).div (analyticAt_const.mul hP)
    (mul_ne_zero (mul_ne_zero two_ne_zero hκ) hP0)

theorem amplitudeExt_ne_zero {ψ P G : ℂ → ℂ} {κ : ℂ} (hκ : κ ≠ 0)
    (hG0 : G 0 ≠ 0) (hψ0 : deriv ψ 0 ≠ 0) (hP0 : P 0 ≠ 0) :
    G 0 * deriv ψ 0 / (2 * κ * P 0) ≠ 0 :=
  div_ne_zero (mul_ne_zero hG0 hψ0) (mul_ne_zero (mul_ne_zero two_ne_zero hκ) hP0)

/-! ## The remainder of `eq:two-cluster`

`eq:edge-analytic` carries the additive remainder `O(q^n|𝔯_+|^{-n})` of `prop:two-cluster`,
and the divided sine at `λ = 0` is of size `n|𝔯_+(0)|^{-n}`.  So the remainder is smaller by
a factor `nq^n` and drops out of the ratio; this is the paper's "the additive remainder is
smaller by a factor `nq^n`". -/

/-- A geometric remainder against `|𝔯_+(0)|^{-n}` is `o(n|𝔯_+(0)|^{-n})`. -/
theorem tendsto_rem_of_geometric {r E : ℕ → ℂ} {K q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hE : ∀ n, E n ≠ 0) (hbnd : ∀ n, ‖r n‖ ≤ K * q ^ n * ‖E n‖) :
    Tendsto (fun n : ℕ => r n / ((n : ℂ) * E n)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ => |K| * q ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul |K|
  refine squeeze_zero' (.of_forall fun n => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hEn : (0 : ℝ) < ‖E n‖ := norm_pos_iff.mpr (hE n)
  have hqn : (0 : ℝ) ≤ q ^ n := pow_nonneg hq0 n
  rw [norm_div, norm_mul, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  have h1 : ‖r n‖ ≤ |K| * q ^ n * ‖E n‖ :=
    (hbnd n).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K) hqn) hEn.le)
  have h2 : |K| * q ^ n * ‖E n‖ ≤ |K| * q ^ n * ((n : ℝ) * ‖E n‖) := by
    have hKq : (0 : ℝ) ≤ |K| * q ^ n := by positivity
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hEn.le hnR) hKq
  linarith

/-- **The remainder drops out of the ratio.**  With the divided sine at `λ = 0` of size
`n|𝔯_+(0)|^{-n}` — which is `divSine Φ_n 0 = -2i𝔯_+(0)^{-n}(A'(0) - inA(0))` — any
`o(n|𝔯_+(0)|^{-n})` remainder is negligible against it. -/
theorem tendsto_rem_div_divSine_zero {A Lg : ℂ → ℂ} {a' : ℂ}
    (hA : HasDerivAt A a' 0) (hA0 : A 0 ≠ 0) (hLg : HasDerivAt Lg Complex.I 0)
    {r : ℕ → ℂ}
    (hr : Tendsto (fun n : ℕ => r n / ((n : ℂ) * Complex.exp (-((n : ℂ) * Lg 0)))) atTop
      (𝓝 0)) :
    Tendsto (fun n : ℕ => r n / divSine (edgeProfileFn A Lg n) 0) atTop (𝓝 0) := by
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hgl : Tendsto (fun n : ℕ => -2 * Complex.I * (a' * ((n : ℂ))⁻¹ - A 0 * Complex.I))
      atTop (𝓝 (-2 * A 0)) := by
    have h : Tendsto (fun n : ℕ => -2 * Complex.I * (a' * ((n : ℂ))⁻¹ - A 0 * Complex.I))
        atTop (𝓝 (-2 * Complex.I * (a' * 0 - A 0 * Complex.I))) :=
      Tendsto.const_mul _ (Tendsto.sub (tendsto_const_nhds.mul tendsto_inv_atTop_nhds_zero_nat)
        tendsto_const_nhds)
    have hval : (-2 : ℂ) * Complex.I * (a' * 0 - A 0 * Complex.I) = -2 * A 0 := by
      linear_combination (2 * A 0) * Complex.I_sq
    rwa [hval] at h
  have h2A : (-2 : ℂ) * A 0 ≠ 0 := mul_ne_zero (by norm_num) hA0
  have hquot : Tendsto (fun n : ℕ =>
      r n / ((n : ℂ) * Complex.exp (-((n : ℂ) * Lg 0)))
        / (-2 * Complex.I * (a' * ((n : ℂ))⁻¹ - A 0 * Complex.I))) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ =>
        r n / ((n : ℂ) * Complex.exp (-((n : ℂ) * Lg 0)))
          / (-2 * Complex.I * (a' * ((n : ℂ))⁻¹ - A 0 * Complex.I))) atTop
        (𝓝 (0 / (-2 * A 0))) := hr.div hgl h2A
    rwa [zero_div] at h
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hgl.eventually_ne h2A] with n hn hgn
  have hnC : ((n : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hE : Complex.exp (-((n : ℂ) * Lg 0)) ≠ 0 := Complex.exp_ne_zero _
  have hfac : a' - (n : ℂ) * A 0 * Complex.I ≠ 0 := by
    intro hc
    apply hgn
    have : a' * ((n : ℂ))⁻¹ - A 0 * Complex.I
        = ((n : ℂ))⁻¹ * (a' - (n : ℂ) * A 0 * Complex.I) := by field_simp
    rw [this, hc, mul_zero, mul_zero]
  rw [divSine_zero, deriv_edgeProfileFn hA hLg n]
  field_simp

/-- The divided sine at `λ = 0` is eventually nonzero: it is
`-2i𝔯_+(0)^{-n}(A'(0) - inA(0))`, and `|nA(0)| → ∞`.  This is the paper's "for all `n`
large enough that `𝒟_{n,k}(p_{k,±}) ≠ 0`, which the proof supplies". -/
theorem eventually_divSine_zero_ne {A Lg : ℂ → ℂ} {a' : ℂ}
    (hA : HasDerivAt A a' 0) (hA0 : A 0 ≠ 0) (hLg : HasDerivAt Lg Complex.I 0) :
    ∀ᶠ n : ℕ in atTop, divSine (edgeProfileFn A Lg n) 0 ≠ 0 := by
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hgl : Tendsto (fun n : ℕ => a' * ((n : ℂ))⁻¹ - A 0 * Complex.I) atTop
      (𝓝 (a' * 0 - A 0 * Complex.I)) :=
    Tendsto.sub (tendsto_const_nhds.mul tendsto_inv_atTop_nhds_zero_nat) tendsto_const_nhds
  have hne : a' * 0 - A 0 * Complex.I ≠ 0 := by
    rw [mul_zero, zero_sub, neg_ne_zero]
    exact mul_ne_zero hA0 hI
  filter_upwards [eventually_gt_atTop 0, hgl.eventually_ne hne] with n hn hgn
  have hnC : ((n : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hfac : a' - (n : ℂ) * A 0 * Complex.I ≠ 0 := by
    intro hc
    apply hgn
    have : a' * ((n : ℂ))⁻¹ - A 0 * Complex.I
        = ((n : ℂ))⁻¹ * (a' - (n : ℂ) * A 0 * Complex.I) := by field_simp
    rw [this, hc, mul_zero]
  rw [divSine_zero, deriv_edgeProfileFn hA hLg n]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hI)
    (mul_ne_zero (Complex.exp_ne_zero _) hfac)

/-- A negligible additive perturbation of numerator and denominator does not move a limit. -/
theorem tendsto_div_add_of_negligible {N Dn r s : ℕ → ℂ} {ℓ : ℂ}
    (hND : Tendsto (fun n => N n / Dn n) atTop (𝓝 ℓ))
    (hr : Tendsto (fun n => r n / Dn n) atTop (𝓝 0))
    (hs : Tendsto (fun n => s n / Dn n) atTop (𝓝 0))
    (hne : ∀ᶠ n in atTop, Dn n ≠ 0) :
    Tendsto (fun n => (N n + r n) / (Dn n + s n)) atTop (𝓝 ℓ) := by
  have hden : Tendsto (fun n => 1 + s n / Dn n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hs
  have hnum : Tendsto (fun n => N n / Dn n + r n / Dn n) atTop (𝓝 (ℓ + 0)) := hND.add hr
  rw [add_zero] at hnum
  have h : Tendsto (fun n => (N n / Dn n + r n / Dn n) / (1 + s n / Dn n)) atTop (𝓝 (ℓ / 1)) :=
    hnum.div hden one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [hne, hden.eventually_ne one_ne_zero] with n hn hdn
  have hsum : Dn n + s n ≠ 0 := by
    intro hc
    apply hdn
    have hsn : s n = -Dn n := by linear_combination hc
    rw [hsn, neg_div, div_self hn]
    ring
  field_simp

/-! ## Assembly: `eq:sinc-upper` from `prop:two-cluster` and `lem:edge-normal-form` -/

/-- **Paper §9 `thm:two-sinc`, `eq:sinc-upper` — the microscopic limit for `𝒟_{n,k}` itself.**

The hypotheses are exactly the outputs of `prop:two-cluster` and `lem:edge-normal-form`:

* `𝒟_{n,k}`, read in the uniformizer, is the divided sine of `eq:edge-analytic` plus the
  additive remainder of `eq:two-cluster` — at the edge scaling point and at the edge;
* the amplitude `A` of `lem:edge-normal-form` is differentiable at the edge with
  `A(0) ≠ 0`;
* the branch `Lg` of `\log 𝔯_+` has `Lg'(0) = i`, which is the normalization
  `eq:edge-theta`, supplied by `exists_edgeInverse`;
* the remainders are `o(n|𝔯_+(0)|^{-n})`, which `tendsto_rem_of_geometric` gets from the
  `O(q^n|𝔯_+|^{-n})` of `eq:two-cluster`;
* the edge scaling `p = p_* ∓ λ/n²` gives `nθ_n → L = π√(λ/𝒞_{k,±})` by `eq:edge-morse`,
  which is `tendsto_nat_sq_mul_edgeParam`.

The conclusion is `eq:sinc-upper` at the microscopic parameter, with no hypothesis left
about the profile. -/
theorem tendsto_edgeRatio_of_twoCluster {A Lg : ℂ → ℂ} {a' : ℂ}
    (hA : HasDerivAt A a' 0) (hA0 : A 0 ≠ 0) (hLg : HasDerivAt Lg Complex.I 0)
    {Dnk : ℕ → ℂ → ℂ} {r s θ : ℕ → ℂ} {L : ℂ} (hL : L ≠ 0)
    (hθ : Tendsto (fun n : ℕ => (n : ℂ) * θ n) atTop (𝓝 L))
    (hDθ : ∀ n, Dnk n (θ n) = divSine (edgeProfileFn A Lg n) (θ n) + r n)
    (hD0 : ∀ n, Dnk n 0 = divSine (edgeProfileFn A Lg n) 0 + s n)
    (hr : Tendsto (fun n : ℕ => r n / ((n : ℂ) * Complex.exp (-((n : ℂ) * Lg 0)))) atTop (𝓝 0))
    (hs : Tendsto (fun n : ℕ => s n / ((n : ℂ) * Complex.exp (-((n : ℂ) * Lg 0)))) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => Dnk n (θ n) / Dnk n 0) atTop (𝓝 (csinc L)) := by
  have h := tendsto_div_add_of_negligible (tendsto_edgeRatio hA hA0 hLg hL hθ)
    (tendsto_rem_div_divSine_zero hA hA0 hLg hr)
    (tendsto_rem_div_divSine_zero hA hA0 hLg hs)
    (eventually_divSine_zero_ne hA hA0 hLg)
  refine h.congr fun n => ?_
  rw [hDθ n, hD0 n]

end EdreiClass
