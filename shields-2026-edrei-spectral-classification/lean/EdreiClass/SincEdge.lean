/-
# Two sinc edges, the clock law, and the fugacity coordinate

Formalizes `shields-2026-edrei-spectral-classification.tex`, §9 «Generic bi-infinite
bands and two sinc edges» (`sec:bands`, `thm:two-sinc`, `cor:clock`,
`cor:fugacity-transport`).

What is proved here, in the order of the section:

* **The limiting edge profile and its zero lattice** (`thm:two-sinc`,
  `eq:sinc-upper`, `eq:root-upper`).  `Real.sinc` is Mathlib's; the complex
  cardinal sine is not, and `csinc` supplies it, entire and even, with the zero
  set `csinc z = 0 ↔ z ∈ πℤ ∖ {0}`.  Over `ℝ` the profile
  `λ ↦ sinc(π √(λ/𝒞))` vanishes on `λ > 0` exactly on the lattice `λ = j²𝒞`,
  `j ≥ 1`, which is the leading order of `eq:root-upper`.
* **Branch independence** of `sinc(π√(λ/𝒞))`.  The square root is two-valued and
  the profile is not: `sinc` is even, so the two branches agree.  Proved over `ℝ`
  and over `ℂ`, where the paper's convergence is stated.
* **From `eq:sinc-upper` to `eq:root-upper`.**  With the convergence as a typed
  hypothesis, two implications: a limit of zeros of the approximants is a zero of
  the profile, and — the direction usually delegated to Hurwitz's theorem — near
  every lattice point `j²𝒞` the approximants eventually have a zero.  The second
  needs no zero-counting here, because the approximants are real-valued: the
  profile changes sign across each `j²𝒞`, and the intermediate value theorem
  localizes the zero.  Mathlib carries no Hurwitz theorem, no Rouché and no
  argument principle, so this route is what makes the implication unconditional.
* **The fugacity coordinate** (`cor:fugacity-transport`, `eq:fugacity-coordinate`).
  `ξ(p) = -(1-p)/p` and `p(ξ) = 1/(1-ξ)` are mutually inverse; `ξ` is an
  increasing order isomorphism, hence a homeomorphism, of `(0,1)` onto
  `(-∞,0)`; `p'(ξ) = p(ξ)²` is the Jacobian of `eq:fugacity-density`; weak
  convergence is preserved by the pushforward; `ξ(q) - ξ(p) = (q-p)/(pq)` is
  exact, with quadratic remainder `(q-p)²/(pq²)` against the linearization of
  `eq:fugacity-edges`; and `ξ(1-p) = 1/ξ(p)` carries Edrei duality to inversion.
  `eq:fugacity-edge-constants` is the division of `eq:Cpm` by `p_{k,±}²`.
* **The quantile of `cor:clock`.**  For a continuous strictly decreasing tail
  function `F(p) = μ([p,d])` with `F(c) = 1`, `F(d) = 0`, the decreasing quantile
  is a strictly decreasing continuous bijection `(0,1) → (c,d)`; and the counting
  estimate `eq:clock-counting`, taken as a hypothesis, inverts to the corollary's
  `ρ_{n,j} = q_k((j+η_{n,j})/(n-k))` with the same bound on `η`.
* **The spacing algebra**: `π/(n|Θ'|) = 1/(nμ')` under `Θ' = -πμ'`, and the
  `O(n^{-2})` cost of replacing `n` by `n-k`.

What is **not** proved is the microscopic limit `eq:sinc-upper` itself, which is
the hardest analysis in the paper; it appears only as a hypothesis, never as a
`sorry`.  Producing it consumes the two-cluster expansion `prop:two-cluster`, the
edge normal form `lem:edge-normal-form`, and — for the index matching that says
the zero near `j²𝒞` is the `j`-th one rather than merely some zero — a
zero-counting theorem of Hurwitz or Rouché type.

`scripts/verify_lean_sinc_edge.py` checks every identity stated here numerically.

Sorry-free.
-/
import Mathlib
import EdreiClass.Transfer
import Shields.Analysis.SpecialFunctions.Complex.Sinc

open Filter Topology Set MeasureTheory

namespace EdreiClass

export Shields (csinc csinc_eq_dslope csinc_eq_zero_iff csinc_neg csinc_ofReal csinc_of_ne_zero
  csinc_pi_mul_congr_sq csinc_zero differentiable_csinc sinc_eq_zero_iff sinc_pi_mul_congr_sq)

/-! ## The cardinal sine

`Real.sinc` is Mathlib's (`Mathlib/Analysis/SpecialFunctions/Trigonometric/Sinc.lean`),
with the paper's convention `sinc 0 = 1` and with `sinc_zero`, `sinc_of_ne_zero`,
`sinc_neg` and `continuous_sinc` already proved.  The complex cardinal sine is not
in Mathlib and is built below. -/

-- [COPIED] from exterior-sinc-hierarchies/lean/ExtSinc/Sinc.lean, verbatim apart from
-- the namespace rename `ExtSinc` → `EdreiClass`.

noncomputable def edgeArg (C lam : ℝ) : ℝ := Real.pi * Real.sqrt (lam / C)

/-- At a lattice point the edge argument is an integer multiple of `π`:
`π √(j²𝒞/𝒞) = π j`.  Both directions of the zero lattice run through this. -/
private theorem edgeArg_sq (C : ℝ) (hC : 0 < C) (j : ℕ) :
    edgeArg C ((j : ℝ) ^ 2 * C) = Real.pi * (j : ℝ) := by
  unfold edgeArg
  rw [mul_div_assoc, div_self hC.ne', mul_one, Real.sqrt_sq (by positivity)]

/-- **Paper §9 `eq:root-upper` (leading order).**  For `𝒞 > 0` and each `j ≥ 1`,
`λ = j²𝒞` is a zero of the limiting edge profile `λ ↦ sinc(π √(λ/𝒞))`. -/
theorem edge_zero_at (C : ℝ) (hC : 0 < C) (j : ℕ) (hj : 1 ≤ j) :
    Real.sinc (edgeArg C ((j : ℝ) ^ 2 * C)) = 0 := by
  rw [edgeArg_sq C hC j,
    Real.sinc_of_ne_zero (mul_pos Real.pi_pos (Nat.cast_pos.mpr hj)).ne',
    mul_comm Real.pi (j : ℝ), Real.sin_nat_mul_pi, zero_div]

/-- **Paper §9 `eq:root-upper` (leading order), sharp form.**  For `𝒞 > 0` and
`λ > 0`, the limiting edge profile `sinc(π √(λ/𝒞))` vanishes exactly at `λ = j²𝒞`
for a positive integer `j`.  So the positive zeros of the microscopic sinc law
form precisely the lattice `{j²𝒞 : j ≥ 1}`. -/
theorem edge_zero_iff (C : ℝ) (hC : 0 < C) (lam : ℝ) (hlam : 0 < lam) :
    Real.sinc (edgeArg C lam) = 0 ↔ ∃ j : ℕ, 1 ≤ j ∧ lam = (j : ℝ) ^ 2 * C := by
  have hLC : 0 < lam / C := div_pos hlam hC
  have hsqrt_pos : 0 < Real.sqrt (lam / C) := Real.sqrt_pos.mpr hLC
  have hu_ne : edgeArg C lam ≠ 0 := by
    unfold edgeArg; exact (mul_pos Real.pi_pos hsqrt_pos).ne'
  rw [sinc_eq_zero_iff hu_ne, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hn' : (n : ℝ) * Real.pi = Real.sqrt (lam / C) * Real.pi := by
      unfold edgeArg at hn; rw [mul_comm Real.pi] at hn; exact hn
    have hsqrt_eq : (n : ℝ) = Real.sqrt (lam / C) :=
      mul_right_cancel₀ Real.pi_ne_zero hn'
    have hnpos : 0 < (n : ℝ) := hsqrt_eq ▸ hsqrt_pos
    have hn0 : 0 < n := by exact_mod_cast hnpos
    refine ⟨n.toNat, by omega, ?_⟩
    have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
      have := Int.toNat_of_nonneg hn0.le
      exact_mod_cast this
    rw [hcast]
    have hsq : (n : ℝ) ^ 2 = lam / C := by rw [hsqrt_eq, Real.sq_sqrt hLC.le]
    field_simp [hC.ne'] at hsq
    linarith [hsq]
  · rintro ⟨j, hj, rfl⟩
    exact ⟨(j : ℤ), by rw [edgeArg_sq C hC j]; push_cast; ring⟩

-- [END COPIED]

/-! ### The complex cardinal sine

The paper states `eq:sinc-upper` locally uniformly for `λ ∈ ℂ`, so the profile is
needed over `ℂ`, where Mathlib has no `sinc`. -/

/-! ## Branch independence of the edge profile

`√(λ/𝒞)` is two-valued, and `sinc(π√(λ/𝒞))` is not.  Evenness is the reason, and
it is unconditional: no choice of branch has to be made anywhere in `thm:two-sinc`. -/

noncomputable def edgeProfile (C lam : ℝ) : ℝ := Real.sinc (edgeArg C lam)

/-- **Any square root of `λ/𝒞` computes the edge profile.**  The concrete branch
`Real.sqrt` in `edgeArg` is one choice among two and the value does not depend on
it. -/
theorem edgeProfile_eq_of_sq {C lam s : ℝ} (hC : 0 < C) (hlam : 0 ≤ lam)
    (hs : s ^ 2 = lam / C) : Real.sinc (Real.pi * s) = edgeProfile C lam := by
  refine sinc_pi_mul_congr_sq ?_
  rw [hs, Real.sq_sqrt (div_nonneg hlam hC.le)]

/-- The edge profile in the square-root variable: `λ = x²𝒞` turns
`sinc(π√(λ/𝒞))` into `sinc(πx)`. -/
theorem edgeProfile_sq_mul {C : ℝ} (hC : 0 < C) (x : ℝ) :
    edgeProfile C (x ^ 2 * C) = Real.sinc (Real.pi * x) :=
  (edgeProfile_eq_of_sq hC (by positivity) (by field_simp)).symm

/-! ## From the sinc limit to the root locations

`eq:sinc-upper` is an input here, not an output: it is carried as a typed
hypothesis.  What is proved are the two implications that turn it into
`eq:root-upper`. -/

/-- **The profile changes sign across every lattice point.**  For `j ≥ 1` and
`0 < δ < 1`, `sinc(π(j-δ))` and `sinc(π(j+δ))` have opposite signs.  Only
`sin(jπ) = 0` and the Pythagorean identity are used, so no parity computation of
`cos(jπ)` is needed. -/
theorem sinc_pi_mul_sign_change {j : ℕ} (hj : 1 ≤ j) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    Real.sinc (Real.pi * ((j : ℝ) - δ)) * Real.sinc (Real.pi * ((j : ℝ) + δ)) < 0 := by
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hlo : 0 < (j : ℝ) - δ := by linarith
  have hhi : 0 < (j : ℝ) + δ := by linarith
  have hsin_j : Real.sin (Real.pi * (j : ℝ)) = 0 := by
    rw [mul_comm]; exact Real.sin_nat_mul_pi j
  have hcos_sq : Real.cos (Real.pi * (j : ℝ)) ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq (Real.pi * (j : ℝ))
    rw [hsin_j] at this; linarith
  have hsinδ : 0 < Real.sin (Real.pi * δ) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  -- the two sine values are `∓cos(πj) sin(πδ)`
  have hslo : Real.sin (Real.pi * ((j : ℝ) - δ))
      = -(Real.cos (Real.pi * (j : ℝ)) * Real.sin (Real.pi * δ)) := by
    rw [mul_sub, Real.sin_sub, hsin_j]; ring
  have hshi : Real.sin (Real.pi * ((j : ℝ) + δ))
      = Real.cos (Real.pi * (j : ℝ)) * Real.sin (Real.pi * δ) := by
    rw [mul_add, Real.sin_add, hsin_j]; ring
  have hnum : -(Real.cos (Real.pi * (j : ℝ)) * Real.sin (Real.pi * δ))
      * (Real.cos (Real.pi * (j : ℝ)) * Real.sin (Real.pi * δ)) < 0 := by
    have hexp : -(Real.cos (Real.pi * (j : ℝ)) * Real.sin (Real.pi * δ))
        * (Real.cos (Real.pi * (j : ℝ)) * Real.sin (Real.pi * δ))
        = -(Real.cos (Real.pi * (j : ℝ)) ^ 2 * Real.sin (Real.pi * δ) ^ 2) := by ring
    rw [hexp, hcos_sq, one_mul, neg_lt_zero]
    exact pow_pos hsinδ 2
  rw [Real.sinc_of_ne_zero (by positivity), Real.sinc_of_ne_zero (by positivity),
    hslo, hshi, div_mul_div_comm]
  exact div_neg_of_neg_of_pos hnum (by positivity)

/-- **A sign change survives uniform convergence.**  If `Fᵢ → f` uniformly on
`[a,b]`, each `Fᵢ` is continuous there, and `f` changes sign between the
endpoints, then eventually `Fᵢ` has a zero in `(a,b)`.

This is the substitute for Hurwitz's theorem in the real-rooted setting of
`thm:two-sinc`: the intermediate value theorem localizes the zero, and no
zero-counting is needed.  Mathlib carries no Hurwitz theorem, no Rouché and no
argument principle. -/
theorem eventually_exists_zero_of_tendstoUniformlyOn
    {ι : Type*} {L : Filter ι} {F : ι → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hFc : ∀ i, ContinuousOn (F i) (Icc a b))
    (hunif : TendstoUniformlyOn F f L (Icc a b)) (hsign : f a * f b < 0) :
    ∀ᶠ i in L, ∃ x ∈ Ioo a b, F i x = 0 := by
  set ε := min |f a| |f b| with hε
  have hfa : f a ≠ 0 := by rintro h; rw [h] at hsign; simp at hsign
  have hfb : f b ≠ 0 := by rintro h; rw [h] at hsign; simp at hsign
  have hεpos : 0 < ε := lt_min (abs_pos.mpr hfa) (abs_pos.mpr hfb)
  have hmem_a : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hmem_b : b ∈ Icc a b := ⟨hab, le_rfl⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif ε hεpos] with i hi
  have hia : |f a - F i a| < ε := by
    have := hi a hmem_a; rwa [Real.dist_eq] at this
  have hib : |f b - F i b| < ε := by
    have := hi b hmem_b; rwa [Real.dist_eq] at this
  have hεa : ε ≤ |f a| := min_le_left _ _
  have hεb : ε ≤ |f b| := min_le_right _ _
  -- the approximant inherits the sign at both endpoints
  rcases lt_or_gt_of_ne hfa with hA | hA
  · -- `f a < 0`, hence `f b > 0`
    have hB : 0 < f b := by nlinarith
    have h1 : F i a < 0 := by
      rw [abs_of_neg hA] at hεa; rw [abs_lt] at hia; linarith
    have h2 : 0 < F i b := by
      rw [abs_of_pos hB] at hεb; rw [abs_lt] at hib; linarith
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo hab (hFc i) ⟨h1, h2⟩
    exact ⟨x, hx, hx0⟩
  · -- `f a > 0`, hence `f b < 0`
    have hB : f b < 0 := by nlinarith
    have h1 : 0 < F i a := by
      rw [abs_of_pos hA] at hεa; rw [abs_lt] at hia; linarith
    have h2 : F i b < 0 := by
      rw [abs_of_neg hB] at hεb; rw [abs_lt] at hib; linarith
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo' hab (hFc i) ⟨h2, h1⟩
    exact ⟨x, hx, hx0⟩

/-- **Paper §9 `eq:root-upper`, the existence half.**  Assume the microscopic
limit `eq:sinc-upper` in the form of uniform convergence of the rescaled ratios
`Fᵢ` to the edge profile on compact intervals.  Then for each `j ≥ 1` and each
`ε > 0` the approximants eventually have a zero within `ε` of the lattice point
`j²𝒞` — the leading order of `eq:root-upper`.

The convergence is a hypothesis, not a conclusion: producing it for
`𝒟_{n,k}(p_{k,+} - λ/n²)/𝒟_{n,k}(p_{k,+})` is what `prop:two-cluster` and
`lem:edge-normal-form` do.

The hypothesis asks for uniformity only on intervals with `0 < a`, which is all this proof
instantiates: the interval it uses is `[((j-δ)²𝒞, ((j+δ)²𝒞]` with `j ≥ 1` and `δ ≤ 1/2`,
so its left endpoint is at least `𝒞/4`.  The restriction is not cosmetic.  Three inputs of
the pointwise argument that produces this convergence — `θ_n ≠ 0`, the slope limit behind
the exponent, and the nonvanishing of the divided sine's denominator — each need
`L = π√(λ/𝒞) ≠ 0`, which compactness does not supply on an interval containing the origin;
with `0 < a` they are all available.  `ZeroCounting` already states its own hypotheses in
this form. -/
theorem eventually_exists_root_near_lattice
    {ι : Type*} {L : Filter ι} {F : ι → ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    (hFc : ∀ i, Continuous (F i))
    (hunif : ∀ a b : ℝ, 0 < a → TendstoUniformlyOn F (edgeProfile C) L (Icc a b))
    {j : ℕ} (hj : 1 ≤ j) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in L, ∃ lam, |lam - (j : ℝ) ^ 2 * C| < ε ∧ F i lam = 0 := by
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  -- pick a half-width `δ` in the square-root variable small enough that the
  -- corresponding `λ`-interval sits inside `(j²𝒞 - ε, j²𝒞 + ε)`
  set δ := min (1 / 2) (ε / ((2 * (j : ℝ) + 1) * C)) with hδdef
  have hCpos : (0 : ℝ) < (2 * (j : ℝ) + 1) * C := by positivity
  have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδhalf : δ ≤ 1 / 2 := min_le_left _ _
  have hδ1 : δ < 1 := by linarith
  have hδbound : δ * ((2 * (j : ℝ) + 1) * C) ≤ ε := by
    have : δ ≤ ε / ((2 * (j : ℝ) + 1) * C) := min_le_right _ _
    calc δ * ((2 * (j : ℝ) + 1) * C) ≤ (ε / ((2 * (j : ℝ) + 1) * C)) * ((2 * (j : ℝ) + 1) * C) :=
          by nlinarith
      _ = ε := by field_simp
  have hlo : 0 < (j : ℝ) - δ := by linarith
  have hsq : ((j : ℝ) - δ) ^ 2 ≤ ((j : ℝ) + δ) ^ 2 := by nlinarith
  set a := ((j : ℝ) - δ) ^ 2 * C with ha
  set b := ((j : ℝ) + δ) ^ 2 * C with hb
  have hab : a ≤ b := by
    rw [ha, hb]; exact mul_le_mul_of_nonneg_right hsq hC.le
  -- the profile changes sign between the two endpoints
  have hsign : edgeProfile C a * edgeProfile C b < 0 := by
    rw [ha, hb, edgeProfile_sq_mul hC ((j : ℝ) - δ), edgeProfile_sq_mul hC ((j : ℝ) + δ)]
    exact sinc_pi_mul_sign_change hj hδpos hδ1
  have hapos : 0 < a := by rw [ha]; exact mul_pos (pow_pos hlo 2) hC
  filter_upwards [eventually_exists_zero_of_tendstoUniformlyOn hab
    (fun i => (hFc i).continuousOn) (hunif a b hapos) hsign] with i hi
  obtain ⟨x, hx, hx0⟩ := hi
  refine ⟨x, ?_, hx0⟩
  -- both endpoints are within `ε` of `j²𝒞`
  have hka : (j : ℝ) ^ 2 * C - a = (2 * (j : ℝ) * δ - δ ^ 2) * C := by rw [ha]; ring
  have hkb : b - (j : ℝ) ^ 2 * C = (2 * (j : ℝ) * δ + δ ^ 2) * C := by rw [hb]; ring
  have h1 : (j : ℝ) ^ 2 * C - a < ε := by
    rw [hka]
    have hid : (2 * (j : ℝ) * δ - δ ^ 2) * C
        = δ * ((2 * (j : ℝ) + 1) * C) - (δ + δ ^ 2) * C := by ring
    have hpos : 0 < (δ + δ ^ 2) * C := by positivity
    rw [hid]; linarith
  have h2 : b - (j : ℝ) ^ 2 * C < ε := by
    rw [hkb]
    have hid : (2 * (j : ℝ) * δ + δ ^ 2) * C
        = δ * ((2 * (j : ℝ) + 1) * C) - (δ - δ ^ 2) * C := by ring
    have hpos : 0 < (δ - δ ^ 2) * C := mul_pos (by nlinarith) hC
    rw [hid]; linarith
  rw [abs_lt]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- **Paper §9 `eq:root-upper`, the limit-point half.**  A convergent sequence of
zeros of the approximants has a zero of the edge profile as its limit.  With
`edge_zero_iff` this says every limit point of the rescaled zeros lies on the
lattice `{j²𝒞 : j ≥ 1}`.

Elementary: no zero-counting is involved, only continuity of the limit and
uniformity of the convergence. -/
theorem limit_zero_of_tendstoUniformlyOn
    {ι : Type*} {L : Filter ι} [L.NeBot] {F : ι → ℝ → ℝ} {f : ℝ → ℝ} {x : ι → ℝ} {x₀ a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hunif : TendstoUniformlyOn F f L (Icc a b))
    (hx₀ : x₀ ∈ Icc a b) (hmem : ∀ᶠ i in L, x i ∈ Icc a b)
    (hx : Tendsto x L (𝓝 x₀)) (hzero : ∀ᶠ i in L, F i (x i) = 0) :
    f x₀ = 0 := by
  have hxw : Tendsto x L (𝓝[Icc a b] x₀) := tendsto_nhdsWithin_iff.mpr ⟨hx, hmem⟩
  have h := hunif.tendsto_comp (hf x₀ hx₀) hxw
  have h0 : Tendsto (fun i => F i (x i)) L (𝓝 0) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    exact hzero.mono fun i hi => hi.symm
  exact tendsto_nhds_unique h h0

/-! ## The fugacity coordinate

`eq:fugacity-coordinate`, read as a map, is what `cor:fugacity-transport`
transports the limiting objects along.  Everything in this section is
unconditional.

The coordinate itself and its inverse are `fugacity` and `fugacityInv` of
`Transfer.lean`, where `cor:principal-minor-transform` needs them; what is added
here is the order and limit structure `cor:fugacity-transport` runs on. -/

attribute [local simp] fugacityInv_fugacity fugacity_fugacityInv

theorem fugacity_eq_one_sub_inv {p : ℝ} (hp : p ≠ 0) : fugacity p = 1 - p⁻¹ := by
  unfold fugacity; field_simp; ring

theorem one_sub_fugacity {p : ℝ} (hp : p ≠ 0) : 1 - fugacity p = p⁻¹ := by
  rw [fugacity_eq_one_sub_inv hp]; ring

/-- **Paper §9 `eq:fugacity-edges`, exact form.**  `ξ(q) - ξ(p) = (q-p)/(pq)`;
in particular the local rescaling ratio is `1/(pq)`, which tends to `q^{-2}` as
`p ↑ q`. -/
theorem fugacity_sub_fugacity {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) :
    fugacity q - fugacity p = (q - p) / (p * q) := by
  rw [fugacity_eq_one_sub_inv hp, fugacity_eq_one_sub_inv hq]
  field_simp
  ring

theorem fugacity_mem_Iio {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : fugacity p ∈ Iio (0 : ℝ) := by
  have h : fugacity p < 0 := by
    rw [fugacity]
    exact div_neg_of_neg_of_pos (by linarith [hp.2]) hp.1
  exact h

/-- **Paper §9 `cor:fugacity-transport`.**  `ξ` is strictly increasing on the
positive axis, `ξ'(p) = p^{-2} > 0`. -/
theorem fugacity_strictMonoOn : StrictMonoOn fugacity (Ioi (0 : ℝ)) := by
  intro p hp q hq hpq
  have hp0 : (0 : ℝ) < p := hp
  have hq0 : (0 : ℝ) < q := hq
  have h := fugacity_sub_fugacity (ne_of_gt hp0) (ne_of_gt hq0)
  have hpos : 0 < (q - p) / (p * q) := div_pos (by linarith) (mul_pos hp0 hq0)
  linarith

/-- **Paper §9 `cor:fugacity-transport`.**  `ξ` is an order isomorphism of `(0,1)`
onto `(-∞,0)`. -/
noncomputable def fugacityOrderIso : Ioo (0 : ℝ) 1 ≃o Iio (0 : ℝ) :=
  StrictMono.orderIsoOfSurjective
    (fun p => ⟨fugacity p.1, fugacity_mem_Iio p.2⟩)
    (fun p q hpq => by
      have := fugacity_strictMonoOn p.2.1 q.2.1 hpq
      exact this)
    (fun x => ⟨⟨fugacityInv x.1, fugacityInv_mem_Ioo x.2⟩,
      Subtype.ext (fugacity_fugacityInv (by have := x.2; simp only [mem_Iio] at this; linarith))⟩)

@[simp] theorem fugacityOrderIso_apply (p : Ioo (0 : ℝ) 1) :
    (fugacityOrderIso p : ℝ) = fugacity p := rfl

/-- **Paper §9 `cor:fugacity-transport`.**  `ξ` is an increasing homeomorphism of
`(0,1)` onto `(-∞,0)`: the corollary's opening sentence.  Both intervals carry the
order topology (they are order-connected subsets of `ℝ`), so continuity of the map
and of its inverse comes from the order isomorphism. -/
noncomputable def fugacityHomeomorph : Ioo (0 : ℝ) 1 ≃ₜ Iio (0 : ℝ) :=
  fugacityOrderIso.toHomeomorph

@[simp] theorem fugacityHomeomorph_apply (p : Ioo (0 : ℝ) 1) :
    (fugacityHomeomorph p : ℝ) = fugacity p := rfl

/-- **Paper §9 `cor:fugacity-transport`, self-duality.**  `ξ` carries Edrei duality
`p ↦ 1-p` to the inversion `ξ ↦ 1/ξ`. -/
theorem fugacity_one_sub {p : ℝ} (hp1 : p ≠ 1) :
    fugacity (1 - p) = (fugacity p)⁻¹ := by
  have h : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp1)
  unfold fugacity
  rw [inv_div]
  field_simp
  ring

/-! ### Derivatives and the Jacobian of `eq:fugacity-density` -/

/-- Paper §9 `cor:fugacity-transport` proof — `ξ'(p) = p^{-2}`. -/
theorem hasDerivAt_fugacity {p : ℝ} (hp : p ≠ 0) : HasDerivAt fugacity (p ^ 2)⁻¹ p := by
  have hinv : HasDerivAt (fun q : ℝ => q⁻¹) (-1 / p ^ 2) p :=
    (hasDerivAt_id' (x := p)).inv hp
  have h : HasDerivAt (fun q : ℝ => 1 - q⁻¹) (p ^ 2)⁻¹ p := by
    refine (hinv.const_sub (1 : ℝ)).congr_deriv ?_
    rw [neg_div, neg_neg, one_div]
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hp] with q hq
  exact fugacity_eq_one_sub_inv hq

/-- **Paper §9 `eq:fugacity-density`, the Jacobian.**  `p'(ξ) = 1/(1-ξ)² = p(ξ)²`:
the exponent is `2`, which is the factor the transported density carries. -/
theorem hasDerivAt_fugacityInv {x : ℝ} (hx : x ≠ 1) :
    HasDerivAt fugacityInv (fugacityInv x ^ 2) x := by
  have h1 : (1 : ℝ) - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hd : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := (hasDerivAt_id' (x := x)).const_sub (1 : ℝ)
  have h := hd.inv h1
  have hfun : fugacityInv = fun y : ℝ => (1 - y)⁻¹ := by
    funext y; rw [fugacityInv]
  rw [hfun]
  refine h.congr_deriv ?_
  change - -1 / (1 - x) ^ 2 = ((1 - x)⁻¹) ^ 2
  rw [neg_neg, one_div, inv_pow]

/-- **Paper §9 `eq:fugacity-density`.**  If the parameter distribution function `F`
has density `m` at `p(ξ)`, the transported distribution function `F ∘ p` has
density `p(ξ)² m(p(ξ))` at `ξ`.  This is the corollary's own proof: differentiate
`μ^ξ((-∞,ξ]) = μ((0,p(ξ)])` and use `p'(ξ) = p(ξ)²`. -/
theorem hasDerivAt_fugacity_density {F : ℝ → ℝ} {m x : ℝ} (hx : x ≠ 1)
    (hF : HasDerivAt F m (fugacityInv x)) :
    HasDerivAt (F ∘ fugacityInv) (fugacityInv x ^ 2 * m) x := by
  simpa [mul_comm] using hF.comp x (hasDerivAt_fugacityInv hx)

/-! ### The edge rescaling of `eq:fugacity-edges` -/

/-- **Paper §9 `eq:fugacity-edges`, the quadratic remainder.**  The difference
between the exact increment and its linearization `q^{-2}(q-p)` is exactly
`(q-p)²/(pq²)`.  With `q - ρ^{(k)}_{n,j} = O(n^{-2})` from `eq:root-upper`, the
remainder is `O(n^{-4})` and is absorbed by the error term of `eq:fugacity-edges`. -/
theorem fugacity_sub_fugacity_sub_linear {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) :
    fugacity q - fugacity p - (q - p) / q ^ 2 = (q - p) ^ 2 / (p * q ^ 2) := by
  rw [fugacity_sub_fugacity hp hq]
  field_simp

/-- Paper §9 `eq:Cpm` — the edge scale `𝒞_{k,+} = (π²/2) p_{k,+}² f''(τ) τ²`.  The
lower edge is the same expression with the opposite sign. -/
noncomputable def scaleConst (pc tau f2 : ℝ) : ℝ :=
  Real.pi ^ 2 / 2 * pc ^ 2 * f2 * tau ^ 2

/-- **Paper §9 `eq:fugacity-edge-constants`.**  Dividing `eq:Cpm` by `p_{k,±}²`
cancels the explicit spectral factor: in the fugacity variable the edge constants
are data of the inverse geometry alone. -/
theorem scaleConst_div_sq (pc tau f2 : ℝ) (hpc : pc ≠ 0) :
    scaleConst pc tau f2 / pc ^ 2 = Real.pi ^ 2 / 2 * f2 * tau ^ 2 := by
  unfold scaleConst; field_simp

/-! ### Weak convergence under the pushforward

`cor:fugacity-transport` (1).  Mathlib's
`MeasureTheory.ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous` is the
pushforward statement; the only work is that `ξ` is continuous where it is used.
Two forms are given: on the interval itself, through the homeomorphism, and on
`ℝ` under the corollary's own hypothesis that the mass stays in a compact subset
of `(0,1)`. -/

theorem measurable_fugacity : Measurable fugacity :=
  ((measurable_const.sub measurable_id).neg).div measurable_id

/-- **Paper §9 `cor:fugacity-transport` (1), on the interval.**  Weak convergence
of probability measures on `(0,1)` is carried to weak convergence of the
pushforwards on `(-∞,0)`. -/
theorem tendsto_map_fugacity_Ioo {ι : Type*} {L : Filter ι}
    (νs : ι → ProbabilityMeasure (Ioo (0 : ℝ) 1)) (ν : ProbabilityMeasure (Ioo (0 : ℝ) 1))
    (hlim : Tendsto νs L (𝓝 ν)) :
    Tendsto (fun i => (νs i).map fugacityHomeomorph) L
      (𝓝 (ν.map fugacityHomeomorph)) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim
    fugacityHomeomorph.continuous

/-- The truncation of `ξ` below a positive level, continuous on all of `ℝ` and
agreeing with `ξ` from that level up.  It exists only to make the corollary's
compact-support hypothesis usable against Mathlib's pushforward lemma, which asks
for a globally continuous map. -/
noncomputable def fugacityTrunc (a p : ℝ) : ℝ := fugacity (max a p)

theorem continuous_fugacityTrunc {a : ℝ} (ha : 0 < a) : Continuous (fugacityTrunc a) := by
  have hne : ∀ p : ℝ, max a p ≠ 0 := fun p => ne_of_gt (lt_of_lt_of_le ha (le_max_left _ _))
  have : fugacityTrunc a = fun p => 1 - (max a p)⁻¹ := by
    funext p; rw [fugacityTrunc, fugacity_eq_one_sub_inv (hne p)]
  rw [this]
  exact continuous_const.sub ((continuous_const.max continuous_id).inv₀ hne)

theorem fugacityTrunc_eqOn {a : ℝ} : EqOn (fugacityTrunc a) fugacity (Ici a) := by
  intro p hp
  rw [fugacityTrunc, max_eq_right hp]

/-- **Paper §9 `cor:fugacity-transport` (1), on the line.**  If every measure in a
weakly convergent family puts no mass below a positive level — the corollary's
hypothesis that the support is compactly contained in `(0,1)` — then the
pushforwards along `ξ` converge weakly. -/
theorem tendsto_map_fugacity {ι : Type*} {L : Filter ι} {a : ℝ} (ha : 0 < a)
    (νs : ι → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (hs : ∀ i, (νs i : Measure ℝ) (Iio a) = 0) (hν : (ν : Measure ℝ) (Iio a) = 0)
    (hlim : Tendsto νs L (𝓝 ν)) :
    Tendsto (fun i => (νs i).map fugacity) L
      (𝓝 (ν.map fugacity)) := by
  have hcont := continuous_fugacityTrunc ha
  have key : ∀ (μ : ProbabilityMeasure ℝ), (μ : Measure ℝ) (Iio a) = 0 →
      μ.map fugacity = μ.map (fugacityTrunc a) := by
    intro μ hμ
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    refine (Measure.map_congr ?_).symm
    have hae : ∀ᵐ p ∂(μ : Measure ℝ), p ∈ Ici a := by
      rw [ae_iff]
      have hset : {p : ℝ | ¬ p ∈ Ici a} = Iio a := by ext p; simp [not_le]
      rw [hset]; exact hμ
    exact hae.mono fun p hp => fugacityTrunc_eqOn hp
  simp only [key _ (hs _), key _ hν]
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hcont

/-! ## The quantile of `cor:clock`

The corollary's content is the counting estimate `eq:clock-counting`; the step
that turns it into the quantile statement is the inversion of a continuous
strictly decreasing tail function, which is what is proved here. -/

/-- **Paper §9 `cor:clock`.**  For a continuous strictly decreasing tail function
`F(p) = μ([p, d])` with `F(c) = 1` and `F(d) = 0`, the decreasing quantile is a
strictly decreasing continuous bijection `(0,1) → (c,d)` inverting `F`.

Only the intermediate value theorem and the continuity of an order isomorphism
are used; no asymptotics enter. -/
theorem exists_quantile {F : ℝ → ℝ} {c d : ℝ} (hcd : c < d)
    (hFcont : ContinuousOn F (Icc c d)) (hFanti : StrictAntiOn F (Icc c d))
    (hFc : F c = 1) (hFd : F d = 0) :
    ∃ q : ℝ → ℝ,
      (∀ u ∈ Ioo (0 : ℝ) 1, q u ∈ Ioo c d) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, F (q u) = u) ∧
      (∀ p ∈ Ioo c d, F p ∈ Ioo (0 : ℝ) 1 ∧ q (F p) = p) ∧
      StrictAntiOn q (Ioo (0 : ℝ) 1) ∧
      ContinuousOn q (Ioo (0 : ℝ) 1) := by
  -- `F` takes values strictly between `0` and `1` on the open interval
  have hFmem : ∀ p ∈ Ioo c d, F p ∈ Ioo (0 : ℝ) 1 := by
    intro p hp
    have hpm : p ∈ Icc c d := ⟨hp.1.le, hp.2.le⟩
    have h1 : F p < 1 := hFc ▸ hFanti ⟨le_rfl, hcd.le⟩ hpm hp.1
    have h0 : 0 < F p := hFd ▸ hFanti hpm ⟨hcd.le, le_rfl⟩ hp.2
    exact ⟨h0, h1⟩
  -- the increasing normalization `Φ = 1 - F`, as an order isomorphism
  have hmem : ∀ p : Ioo c d, 1 - F p ∈ Ioo (0 : ℝ) 1 := by
    intro p
    obtain ⟨h0, h1⟩ := hFmem p.1 p.2
    exact ⟨by linarith, by linarith⟩
  have hmono : StrictMono (fun p : Ioo c d => (⟨1 - F p.1, hmem p⟩ : Ioo (0 : ℝ) 1)) := by
    intro p q hpq
    have := hFanti ⟨p.2.1.le, p.2.2.le⟩ ⟨q.2.1.le, q.2.2.le⟩ hpq
    simpa using by linarith
  have hsurj : Function.Surjective (fun p : Ioo c d => (⟨1 - F p.1, hmem p⟩ : Ioo (0 : ℝ) 1)) := by
    intro y
    have hy : 1 - y.1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [y.2.2], by linarith [y.2.1]⟩
    have hsub : Ioo (0 : ℝ) 1 ⊆ F '' Ioo c d := by
      have := intermediate_value_Ioo' hcd.le hFcont
      rwa [hFc, hFd] at this
    obtain ⟨p, hp, hFp⟩ := hsub hy
    exact ⟨⟨p, hp⟩, Subtype.ext (by simp [hFp])⟩
  set e : Ioo c d ≃o Ioo (0 : ℝ) 1 :=
    StrictMono.orderIsoOfSurjective _ hmono hsurj with he
  have he_apply : ∀ p : Ioo c d, ((e p : Ioo (0 : ℝ) 1) : ℝ) = 1 - F p.1 := fun p => rfl
  -- the flip `u ↦ 1 - u` of `(0,1)`
  have hflip : ∀ u ∈ Ioo (0 : ℝ) 1, 1 - u ∈ Ioo (0 : ℝ) 1 :=
    fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
  classical
  set qf : ℝ → ℝ :=
    fun u => if h : u ∈ Ioo (0 : ℝ) 1 then ((e.symm ⟨1 - u, hflip u h⟩ : Ioo c d) : ℝ) else c
    with hqf
  have hqeval : ∀ (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1),
      qf u = ((e.symm ⟨1 - u, hflip u hu⟩ : Ioo c d) : ℝ) := fun u hu => dite_eq_left hu
  refine ⟨qf, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu; rw [hqeval u hu]; exact (e.symm ⟨1 - u, hflip u hu⟩).2
  · intro u hu
    rw [hqeval u hu]
    have h := he_apply (e.symm ⟨1 - u, hflip u hu⟩)
    rw [e.apply_symm_apply] at h
    simp only at h
    linarith
  · intro p hp
    refine ⟨hFmem p hp, ?_⟩
    rw [hqeval (F p) (hFmem p hp)]
    have hpt : (⟨1 - F p, hflip _ (hFmem p hp)⟩ : Ioo (0 : ℝ) 1) = e ⟨p, hp⟩ := by
      apply Subtype.ext; rw [he_apply]
    rw [hpt, e.symm_apply_apply]
  · intro u hu v hv huv
    rw [hqeval u hu, hqeval v hv]
    have hlt : (⟨1 - v, hflip v hv⟩ : Ioo (0 : ℝ) 1) < ⟨1 - u, hflip u hu⟩ := by
      change 1 - v < 1 - u
      linarith
    exact e.symm.strictMono hlt
  · rw [continuousOn_iff_continuous_domRestrict]
    have hres : (Ioo (0 : ℝ) 1).domRestrict qf
        = fun u : Ioo (0 : ℝ) 1 => ((e.symm ⟨1 - u.1, hflip u.1 u.2⟩ : Ioo c d) : ℝ) := by
      funext u; exact hqeval u.1 u.2
    rw [hres]
    have hflipcont :
        Continuous (fun u : Ioo (0 : ℝ) 1 => (⟨1 - u.1, hflip u.1 u.2⟩ : Ioo (0 : ℝ) 1)) :=
      Continuous.subtype_mk (by fun_prop) _
    exact continuous_subtype_val.comp (e.symm.toHomeomorph.continuous.comp hflipcont)

/-- **Paper §9 `cor:clock`, the inversion step.**  Take the counting estimate
`eq:clock-counting` as a hypothesis, in the form that `(n-k)F(ρ_{n,j})` is within
a fixed constant of `j`.  Then the corollary's quantile form holds with the same
constant bounding `η`, the quantile being the inverse of `F` supplied by
`exists_quantile`.

The estimate is the mathematical content; this is the bookkeeping it inverts
into.

The index range `1 ≤ j ≤ n-k` is the corollary's own, and it is not decoration:
at fixed `n` the quantity `(n-k)F(ρ_{n,j}) - j` cannot stay bounded as `j` runs
over all of `ℕ`, so dropping the guard would make the hypotheses unsatisfiable
and the statement vacuous. -/
theorem clock_quantile_of_counting {F q : ℝ → ℝ} {c d : ℝ} {ρ : ℕ → ℕ → ℝ} {k : ℕ} {M : ℝ}
    (hq : ∀ p ∈ Ioo c d, q (F p) = p)
    (hmem : ∀ n j : ℕ, 1 ≤ j → j ≤ n - k → ρ n j ∈ Ioo c d)
    (hcount : ∀ n j : ℕ, 1 ≤ j → j ≤ n - k →
      |((n : ℝ) - (k : ℝ)) * F (ρ n j) - (j : ℝ)| ≤ M) :
    ∃ η : ℕ → ℕ → ℝ,
      (∀ n j : ℕ, 1 ≤ j → j ≤ n - k → |η n j| ≤ M) ∧
      ∀ n j : ℕ, 1 ≤ j → j ≤ n - k → (k : ℝ) ≠ (n : ℝ) →
        ρ n j = q (((j : ℝ) + η n j) / ((n : ℝ) - (k : ℝ))) := by
  refine ⟨fun n j => ((n : ℝ) - (k : ℝ)) * F (ρ n j) - (j : ℝ), hcount, ?_⟩
  intro n j hj1 hj2 hnk
  have hne : (n : ℝ) - (k : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hnk)
  have hsimp : ((j : ℝ) + (((n : ℝ) - (k : ℝ)) * F (ρ n j) - (j : ℝ)))
      / ((n : ℝ) - (k : ℝ)) = F (ρ n j) := by
    field_simp
    ring
  rw [hsimp, hq _ (hmem n j hj1 hj2)]

/-! ## The spacing algebra

`cor:clock`'s displayed spacing.  Both steps are elementary and both are stated
identities in the paper. -/

/-- **Paper §9 `cor:clock`.**  With the phase law `Θ' = -π μ'` and `μ' > 0`, the
phase spacing `π/(n|Θ'|)` is the reciprocal density spacing `1/(n μ')`. -/
theorem spacing_eq {n Θ' μ' : ℝ} (hn : n ≠ 0) (hμ : 0 < μ') (hΘ : Θ' = -(Real.pi * μ')) :
    Real.pi / (n * |Θ'|) = 1 / (n * μ') := by
  have habs : |Θ'| = Real.pi * μ' := by
    rw [hΘ, abs_neg, abs_of_pos (by positivity)]
  rw [habs]
  field_simp

/-- **Paper §9 `cor:clock`.**  Replacing `n` by `n-k` in the spacing costs
`O(n^{-2})`, which the corollary's error term absorbs. -/
theorem shift_index_bound {n k : ℕ} (hk : 0 < k) (hn : 2 * k ≤ n) :
    |1 / ((n : ℝ) - k) - 1 / (n : ℝ)| ≤ 2 * k / (n : ℝ) ^ 2 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hnR : (2 : ℝ) * k ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hd : (0 : ℝ) < (n : ℝ) - k := by linarith
  have hhalf : (n : ℝ) / 2 ≤ (n : ℝ) - k := by linarith
  have heq : 1 / ((n : ℝ) - k) - 1 / (n : ℝ) = (k : ℝ) / ((n : ℝ) * ((n : ℝ) - k)) := by
    field_simp
    ring
  rw [heq, abs_of_pos (by positivity)]
  have hdiff : 2 * (k : ℝ) / (n : ℝ) ^ 2 - (k : ℝ) / ((n : ℝ) * ((n : ℝ) - k))
      = (k : ℝ) * ((n : ℝ) - 2 * (k : ℝ)) / ((n : ℝ) ^ 2 * ((n : ℝ) - k)) := by
    field_simp
    ring
  have hnn : 0 ≤ (k : ℝ) * ((n : ℝ) - 2 * (k : ℝ)) / ((n : ℝ) ^ 2 * ((n : ℝ) - k)) :=
    div_nonneg (by nlinarith) (by positivity)
  linarith

end EdreiClass
