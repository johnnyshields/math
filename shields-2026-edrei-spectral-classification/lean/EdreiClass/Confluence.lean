/-
# Confluence, amplitude regularity, and the point at infinity

Formalizes `shields-2026-edrei-spectral-classification.tex`, Appendix A
«Uniform meromorphic Andréief and residue estimates» (`app:uniform-asymptotics`,
`lem:app-quadratic-cancellation`, `lem:app-confluent-amplitude`, `lem:app-infinity`).

What is proved here:

* **`lem:app-quadratic-cancellation`** — `quadratic_cancellation_limit`.  At an internal
  selected-cluster collision the level equation has the two local roots `ζ_± = ψ(±u)` for an
  analytic Morse coordinate `ψ`, and the ratio of `eq:app-quadratic-limit` converges to
  `-4/f''(τ)²`.  The paper writes `ζ_± = τ ± u + O(u²)` and reads the limit off the Taylor
  expansion; the Morse coordinate makes the two branches *exactly* `ψ(u)` and `ψ(-u)`, so the
  limit is computed rather than estimated.  `f''(τ) ≠ 0` is a hypothesis: the paper obtains it
  from Pick critical rigidity (`lem:pick-rigidity`), which is not formalized.
* **`lem:app-confluent-amplitude`** — `amplitude_prod_analyticAt`, `amplitude_prod_ne_zero`
  (the collision-disk product of `eq:app-A-H` is analytic and nonvanishing when each factor is)
  and `amplitude_bounds_of_isCompact` (`eq:app-amplitude-bounds`).
* **`lem:app-infinity`** — `exists_principal_branch` (`t₁(w) = w/d₁ + O(w²)` from the implicit
  function theorem at `h(t) = w`), `rootProduct_linear` (`eq:app-R-infinity`:
  `𝔯_k(1/w) = a_k w + O(w²)` with `a_k ≠ 0`) and `leadingCoeff_asymptotic`
  (`eq:app-leading-coefficient`, by the maximum principle on the `w`-chart disk).
* **`lem:app-higher-confluence-amplitude`** — `det_hankel_poly_grid`: for `Q` of degree `m`, the
  `(m+1) × (m+1)` Hankel determinant of `Q` sampled on the arithmetic grid `s + i + j` is
  `(-1)^(m(m+1)/2) * (m! * Q.leadingCoeff)^(m+1)`, with no dependence on the shift `s`.  That
  independence is the `n`-independence the lemma turns on, since the paper's shift is `-n-k`.
  Three steps get there: `det_fwdDiff_hankel`, the antitriangular core — under `Δ^(m+1) F = 0`
  the determinant of `[Δ^(d+e) F(s)]` is `(-1)^(m(m+1)/2) * (Δ^m F(s))^(m+1)`, proved by
  expanding along the last row, where only the `(m, 0)` entry survives and its minor is the same
  matrix one size down for `Δ F`; `hankel_grid_eq_binom_mul`, the Gregory–Newton factorization
  `[F(s+i+j)] = B W Bᵀ` with `B` the binomial matrix; and `det_hankel_grid`, which combines them
  through `det B = 1`.  The paper indexes this block by its size and the degree `m - 1`; the
  index here is the degree, so the paper's `m × m` block is the case `m - 1`.

The analytic inputs the paper supplies from elsewhere in the appendix — that the selected packet
is holomorphic in `z`, that the complementary factor stays away from the packet, that the
Andréief contour error is `O(q^n)` — enter as typed hypotheses, never as `sorry`.

Sorry-free.
-/
import Mathlib
import Shields.Analysis.Complex.MorseLemma

open Filter Topology Asymptotics Metric

namespace EdreiClass

export Shields (exists_morse_inverse exists_morse_square exists_quadratic_factor)

/-! ## The analytic Morse lemma at a quadratic critical point

The local model that `lem:app-quadratic-cancellation` runs on.  The pinned Mathlib revision
carries the analytic inverse function theorem (`AnalyticAt.analyticAt_localInverse`) but not the
Morse lemma; the assembly below is three steps — order-two factorization, holomorphic square
root, inversion. -/

section Morse

variable {f : ℂ → ℂ} {τ m : ℂ}

-- [COPIED] from exterior-sinc-hierarchies/lean/ExtSinc/CriticalConstants.lean

/-- The leading Taylor coefficient `κ = f''(τ)/2` of `f − m` at a quadratic critical point.
Field-general: the same constant is produced by the complex local model and consumed by the real
edge machinery. -/
noncomputable def kappa {K : Type*} [Field K] (f2 : K) : K := f2 / 2

-- [COPIED] from exterior-sinc-hierarchies/lean/ExtSinc/Morse.lean

end Morse

/-! ## `lem:app-quadratic-cancellation`

The paper's `eq:app-quadratic-limit`.  The two colliding selected roots are written
`ζ_± = τ ± u + O(u²)`; the Morse coordinate realizes them exactly as `ψ(±u)`, so the ratio
`(ζ_+ - ζ_-)²/(f'(ζ_+)f'(ζ_-))` becomes a computable expression whose limit is `-4/f''(τ)²`. -/

section QuadraticCancellation

variable {f : ℂ → ℂ} {τ m : ℂ}

/-- Negation maps the punctured neighborhood of `0` to itself. -/
private theorem tendsto_neg_punctured :
    Tendsto (fun u : ℂ => -u) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
  have hn : Tendsto (fun u : ℂ => -u) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa using (continuous_neg (G := ℂ)).tendsto (0 : ℂ)
  rw [tendsto_nhdsWithin_iff]
  constructor
  · exact hn.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with u hu
    simpa using neg_ne_zero.2 (by simpa using hu)

/-- **Paper `lem:app-quadratic-cancellation` and `eq:app-quadratic-limit`.**

At an internal selected-cluster collision `z = z_*` where `H_{z_*}` has a double zero at `τ ≠ 0`
— equivalently `f(τ) = 1 - 1/z_*` (here `f τ = m`) and `f'(τ) = 0` — with `f''(τ) ≠ 0` supplied
by Pick critical rigidity, the two local roots are `ζ_± = ψ(±u)` for an analytic `ψ` with
`ψ 0 = τ` and `ψ' 0 = 1`.  They are distinct for `u ≠ 0`, both solve the level equation at
`m + κu²`, and

  `(ζ_+ - ζ_-)² / (f'(ζ_+) f'(ζ_-)) → -4/f''(τ)²`.

The limit is nonzero, which is what makes the squared Vandermonde of `eq:app-A-H` cancel the two
vanishing residue denominators. -/
theorem quadratic_cancellation_limit (hf : AnalyticAt ℂ f τ) (hm : f τ = m)
    (h1 : deriv f τ = 0) (h2 : iteratedDeriv 2 f τ ≠ 0) :
    ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = τ ∧ deriv ψ 0 = 1 ∧
      (∀ᶠ u in 𝓝 (0 : ℂ),
        f (ψ u) = m + kappa (iteratedDeriv 2 f τ) * u ^ 2 ∧
        f (ψ (-u)) = m + kappa (iteratedDeriv 2 f τ) * u ^ 2) ∧
      (∀ᶠ u in 𝓝[≠] (0 : ℂ), ψ u ≠ ψ (-u)) ∧
      Tendsto (fun u => (ψ u - ψ (-u)) ^ 2 / (deriv f (ψ u) * deriv f (ψ (-u))))
        (𝓝[≠] (0 : ℂ)) (𝓝 (-4 / iteratedDeriv 2 f τ ^ 2)) := by
  obtain ⟨ψ, κ, hκv, hκ, hψa, hψ0, hψd, heq, s, hs, hinj⟩ := exists_morse_inverse hf hm h1 h2
  have hnegt : Tendsto (fun u : ℂ => -u) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa using (continuous_neg (G := ℂ)).tendsto (0 : ℂ)
  -- The level equation at `ψ(-u)`.
  have heqN : ∀ᶠ u in 𝓝 (0 : ℂ), f (ψ (-u)) = m + κ * u ^ 2 := by
    filter_upwards [hnegt.eventually heq] with u hu
    rw [hu]; ring
  -- `f' (ψ w) · ψ' w = 2κw`, by differentiating the Morse identity on a neighborhood.
  have hψnear : ∀ᶠ w in 𝓝 (0 : ℂ), AnalyticAt ℂ ψ w := hψa.eventually_analyticAt
  have htend : Tendsto ψ (𝓝 0) (𝓝 τ) := hψ0 ▸ hψa.continuousAt
  have hfnear : ∀ᶠ w in 𝓝 (0 : ℂ), AnalyticAt ℂ f (ψ w) := htend.eventually hf.eventually_analyticAt
  have heq2 : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ᶠ v in 𝓝 w, f (ψ v) = m + κ * v ^ 2 :=
    eventually_eventually_nhds.2 heq
  have hchain : ∀ᶠ w in 𝓝 (0 : ℂ), deriv f (ψ w) * deriv ψ w = 2 * κ * w := by
    filter_upwards [hψnear, hfnear, heq2] with w hw1 hw2 hw3
    have hcomp : HasDerivAt (fun v => f (ψ v)) (deriv f (ψ w) * deriv ψ w) w :=
      HasDerivAt.comp w hw2.differentiableAt.hasDerivAt hw1.differentiableAt.hasDerivAt
    have hrhs : HasDerivAt (fun v : ℂ => m + κ * v ^ 2) (2 * κ * w) w :=
      ((hasDerivAt_const w m).add (((hasDerivAt_id w).pow 2).const_mul κ)).congr_deriv
        (by simp only [id_eq]; ring)
    have hEq : (fun v => f (ψ v)) =ᶠ[𝓝 w] fun v : ℂ => m + κ * v ^ 2 := hw3
    rw [← hcomp.deriv, hEq.deriv_eq, hrhs.deriv]
  -- `ψ'` is nonvanishing near `0`, since `ψ' 0 = 1`.
  have hdψne : ∀ᶠ w in 𝓝 (0 : ℂ), deriv ψ w ≠ 0 :=
    hψa.deriv.continuousAt.eventually_ne (by rw [hψd]; exact one_ne_zero)
  have hchainN : ∀ᶠ u in 𝓝 (0 : ℂ), deriv f (ψ (-u)) * deriv ψ (-u) = 2 * κ * (-u) :=
    hnegt.eventually hchain
  have hdψneN : ∀ᶠ u in 𝓝 (0 : ℂ), deriv ψ (-u) ≠ 0 := hnegt.eventually hdψne
  -- The ratio, rewritten with both residue denominators eliminated.
  have hkey : ∀ᶠ u in 𝓝[≠] (0 : ℂ),
      (ψ u - ψ (-u)) ^ 2 / (deriv f (ψ u) * deriv f (ψ (-u)))
        = -(((ψ u - ψ (-u)) / u) ^ 2 * (deriv ψ u * deriv ψ (-u))) / (4 * κ ^ 2) := by
    filter_upwards [self_mem_nhdsWithin,
      (hchain.and hdψne).filter_mono nhdsWithin_le_nhds,
      (hchainN.and hdψneN).filter_mono nhdsWithin_le_nhds] with u hu hc hcN
    obtain ⟨hc1, hc2⟩ := hc
    obtain ⟨hcN1, hcN2⟩ := hcN
    have hu0 : u ≠ 0 := by simpa using hu
    have hfu : deriv f (ψ u) = 2 * κ * u / deriv ψ u := (eq_div_iff hc2).mpr hc1
    have hfuN : deriv f (ψ (-u)) = 2 * κ * (-u) / deriv ψ (-u) := (eq_div_iff hcN2).mpr hcN1
    rw [hfu, hfuN]
    field_simp
    ring
  -- The two limits feeding the ratio.
  have hsl : Tendsto (slope ψ 0) (𝓝[≠] (0 : ℂ)) (𝓝 (1 : ℂ)) := by
    have := hasDerivAt_iff_tendsto_slope.mp (hψa.differentiableAt.hasDerivAt)
    rwa [hψd] at this
  have hA : Tendsto (fun u : ℂ => (ψ u - τ) / u) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    refine hsl.congr fun u => ?_
    rw [slope_def_field, hψ0, sub_zero]
  have hB : Tendsto (fun u : ℂ => (ψ (-u) - τ) / u) (𝓝[≠] (0 : ℂ)) (𝓝 (-1)) := by
    have h1' := (hA.comp tendsto_neg_punctured).neg
    refine h1'.congr fun u => ?_
    simp only [Function.comp_apply]
    rw [div_neg, neg_neg]
  have hlim1 : Tendsto (fun u : ℂ => (ψ u - ψ (-u)) / u) (𝓝[≠] (0 : ℂ)) (𝓝 2) := by
    have := hA.sub hB
    rw [show (1 : ℂ) - -1 = 2 by ring] at this
    refine this.congr fun u => ?_
    rw [div_sub_div_same]
    ring_nf
  have hlim2 : Tendsto (fun u : ℂ => deriv ψ u * deriv ψ (-u)) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    have hc : Tendsto (deriv ψ) (𝓝 (0 : ℂ)) (𝓝 1) := by
      have := hψa.deriv.continuousAt.tendsto
      rwa [hψd] at this
    have := (hc.mul (hc.comp hnegt))
    rw [one_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hval : -((2 : ℂ) ^ 2 * 1) / (4 * κ ^ 2) = -4 / iteratedDeriv 2 f τ ^ 2 := by
    rw [hκv]; field_simp; ring
  refine ⟨ψ, hψa, hψ0, hψd, ?_, ?_, ?_⟩
  · filter_upwards [heq, heqN] with u hu huN
    exact ⟨by rw [hu, kappa, hκv], by rw [huN, kappa, hκv]⟩
  · -- Distinctness of the two branches off `u = 0`, from injectivity of `ψ`.
    have hsev : ∀ᶠ v in 𝓝 (0 : ℂ), v ∈ s := hs
    filter_upwards [self_mem_nhdsWithin,
      hsev.filter_mono nhdsWithin_le_nhds,
      (hnegt.eventually hsev).filter_mono nhdsWithin_le_nhds]
      with u hu hus husN
    have hu0 : u ≠ 0 := by simpa using hu
    intro hcon
    exact hu0 (by linear_combination (hinj hus husN hcon) / 2)
  · rw [← hval]
    refine Tendsto.congr' (EventuallyEq.symm hkey) ?_
    exact (((hlim1.pow 2).mul hlim2).neg).div_const _

end QuadraticCancellation

/-! ## `lem:app-confluent-amplitude`

The collision-disk decomposition of `eq:app-A-H`: cross-disk factors are holomorphic units and
each collision disk contributes the finite nonzero limit of `eq:app-quadratic-limit`, so the
whole amplitude is analytic and nonvanishing.  The compactness half is `eq:app-amplitude-bounds`.
-/

section ConfluentAmplitude

variable {ι : Type*} {F : ι → ℂ → ℂ} {z : ℂ}

/-- **Paper `lem:app-confluent-amplitude`.**  Multiplication over the collision disks: a finite
product of factors, each analytic at `z_*`, is analytic at `z_*`. -/
theorem amplitude_prod_analyticAt (s : Finset ι) (hF : ∀ i ∈ s, AnalyticAt ℂ (F i) z) :
    AnalyticAt ℂ (fun ζ => ∏ i ∈ s, F i ζ) z := by
  have h := Finset.analyticAt_prod s hF
  rwa [show (∏ i ∈ s, F i) = fun ζ => ∏ i ∈ s, F i ζ from
    funext fun ζ => Finset.prod_apply ζ s F] at h

/-- **Paper `lem:app-confluent-amplitude`.**  The product over the collision disks is nonzero
when every factor is — each cross-disk Vandermonde difference is a holomorphic unit and each
collision disk contributes the nonzero limit of `eq:app-quadratic-limit`. -/
theorem amplitude_prod_ne_zero (s : Finset ι) (hF0 : ∀ i ∈ s, F i z ≠ 0) :
    (∏ i ∈ s, F i z) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr hF0

/-- **Paper `eq:app-amplitude-bounds`.**  On a compact subset of the finite-sheet locus avoiding a
`k ∣ k+1` switch, an amplitude that is continuous and nonvanishing satisfies
`0 < c_K ≤ |𝒜_k(z)| ≤ C_K < ∞`. -/
theorem amplitude_bounds_of_isCompact {K : Set ℂ} {A : ℂ → ℂ} (hK : IsCompact K)
    (hA : ContinuousOn A K) (hA0 : ∀ z ∈ K, A z ≠ 0) :
    ∃ c C : ℝ, 0 < c ∧ ∀ z ∈ K, c ≤ ‖A z‖ ∧ ‖A z‖ ≤ C := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, 0, one_pos, by simp⟩
  have hcont : ContinuousOn (fun z => ‖A z‖) K := hA.norm
  obtain ⟨zmin, hzmin, hmin⟩ := hK.exists_isMinOn hne hcont
  obtain ⟨zmax, hzmax, hmax⟩ := hK.exists_isMaxOn hne hcont
  refine ⟨‖A zmin‖, ‖A zmax‖, norm_pos_iff.mpr (hA0 _ hzmin), fun z hz => ⟨hmin hz, hmax hz⟩⟩

end ConfluentAmplitude

/-! ## `lem:app-infinity`

In the chart `w = 1/z` the level equation is `h(t) = w`.  The principal branch comes from the
implicit function theorem at `(t,w) = (0,0)`, the selected root product acquires a simple zero
there, and the maximum principle on a disk of the chart transports the cluster estimate to
`w = 0`, which is `eq:app-leading-coefficient`. -/

section Infinity

/-- **Order-one factorization.**  An analytic `F` with `F 0 = 0` and `F' 0 ≠ 0` factors as
`F w = w · S w` near `0`, with `S` analytic and `S 0 = F' 0 ≠ 0`.  This is what turns
`𝔯_k(1/w) = a_k w + O(w²)` into a statement about a nonvanishing analytic `S`. -/
theorem exists_linear_factor {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (h0 : F 0 = 0)
    (h1 : deriv F 0 ≠ 0) :
    ∃ S : ℂ → ℂ, AnalyticAt ℂ S 0 ∧ S 0 = deriv F 0 ∧ S 0 ≠ 0 ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), F w = w * S w := by
  have hord : analyticOrderAt F 0 = (1 : ℕ) := by
    rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hF]
    refine ⟨fun k hk => ?_, ?_⟩
    · interval_cases k
      simpa [iteratedDeriv_zero] using h0
    · rwa [iteratedDeriv_one]
  obtain ⟨g, hg, hg0, hgeq⟩ := hF.analyticOrderAt_eq_natCast.mp hord
  have hFeq : F =ᶠ[𝓝 (0 : ℂ)] fun w => w * g w := by
    filter_upwards [hgeq] with w hw; simpa using hw
  -- `g 0 = F' 0`: differentiate the factorization once at `0`.
  have hderiv : HasDerivAt (fun w : ℂ => w * g w) (1 * g 0 + 0 * deriv g 0) 0 :=
    (hasDerivAt_id (0 : ℂ)).mul hg.differentiableAt.hasDerivAt
  have hkey : deriv F 0 = g 0 := by
    rw [hFeq.deriv_eq, hderiv.deriv]; ring
  exact ⟨g, hg, hkey.symm, hkey ▸ h1, hFeq⟩

/-- A function vanishing at `0` with an analytic linear factor is `a·w + O(w²)`, where
`a` is its derivative at `0`. -/
theorem isBigO_sq_of_linear_factor {F S : ℂ → ℂ} (hS : AnalyticAt ℂ S 0)
    (hFS : ∀ᶠ w in 𝓝 (0 : ℂ), F w = w * S w) :
    (fun w => F w - S 0 * w) =O[𝓝 (0 : ℂ)] fun w => w ^ 2 := by
  have hdiff : (fun w : ℂ => S w - S 0) =O[𝓝 (0 : ℂ)] fun w : ℂ => w := by
    have := hS.differentiableAt.isBigO_sub
    simpa using this
  have hmul : (fun w : ℂ => w * (S w - S 0)) =O[𝓝 (0 : ℂ)] fun w : ℂ => w * w :=
    (isBigO_refl (fun w : ℂ => w) _).mul hdiff
  refine (hmul.congr' ?_ ?_)
  · filter_upwards [hFS] with w hw
    rw [hw]; ring
  · filter_upwards with w
    rw [sq]

/-- **Paper `lem:app-infinity`, first paragraph.**  The implicit function theorem applied to
`h(t) = w` at `(t,w) = (0,0)`: with `h` analytic, `h 0 = 0` and `d₁ = h'(0) ≠ 0`, there is an
analytic principal branch `t₁` with `t₁ 0 = 0`, `h (t₁ w) = w` near `0`, and

  `t₁(w) = w/d₁ + O(w²)`. -/
theorem exists_principal_branch {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (h0 : h 0 = 0)
    (hd : deriv h 0 ≠ 0) :
    ∃ t₁ : ℂ → ℂ, AnalyticAt ℂ t₁ 0 ∧ t₁ 0 = 0 ∧ deriv t₁ 0 = (deriv h 0)⁻¹ ∧
      (∀ᶠ w in 𝓝 (0 : ℂ), h (t₁ w) = w) ∧
      (fun w => t₁ w - w / deriv h 0) =O[𝓝 (0 : ℂ)] fun w => w ^ 2 := by
  set t₁ := hh.hasStrictDerivAt.localInverse _ _ _ hd with ht₁def
  have ha : AnalyticAt ℂ t₁ (h 0) := hh.analyticAt_localInverse hd
  have himg : t₁ (h 0) = 0 := HasStrictFDerivAt.localInverse_apply_image ..
  have hright : ∀ᶠ w in 𝓝 (h 0), h (t₁ w) = w := hh.hasStrictDerivAt.eventually_right_inverse ..
  have hdinv : deriv t₁ (h 0) = (deriv h 0)⁻¹ :=
    (hh.hasStrictDerivAt.to_localInverse (hf' := hd)).hasDerivAt.deriv
  rw [h0] at ha himg hright hdinv
  refine ⟨t₁, ha, himg, hdinv, hright, ?_⟩
  obtain ⟨S, hS, hS0, hSne, hSeq⟩ :=
    exists_linear_factor ha himg (by rw [hdinv]; exact inv_ne_zero hd)
  have := isBigO_sq_of_linear_factor hS hSeq
  refine this.congr' ?_ (by rfl)
  filter_upwards with w
  rw [hS0, hdinv, inv_mul_eq_div]

/-- **Paper `lem:app-infinity`, `eq:app-R-infinity`.**  On the generic bi-infinite stratum the
selected packet at `w = 0` is the principal root together with `k-1` nonzero roots of `h`, so the
packet product is `t₁ · Q` with `Q` analytic and `Q 0 ≠ 0`.  Then

  `𝔯_k(1/w) = a_k w + O(w²)`,  `a_k = Q(0)/d₁ ≠ 0`,

and the removable quotient `S = 𝔯_k(1/·)/·` is analytic and nonvanishing at `0` with `S 0 = a_k`.
-/
theorem rootProduct_linear {R Q t₁ : ℂ → ℂ} {d₁ : ℂ}
    (ht : AnalyticAt ℂ t₁ 0) (ht0 : t₁ 0 = 0) (htd : deriv t₁ 0 = d₁⁻¹) (hd : d₁ ≠ 0)
    (hQ : AnalyticAt ℂ Q 0) (hQ0 : Q 0 ≠ 0)
    (hR : ∀ᶠ w in 𝓝 (0 : ℂ), R w = t₁ w * Q w) :
    ∃ S : ℂ → ℂ, AnalyticAt ℂ S 0 ∧ S 0 = Q 0 / d₁ ∧ S 0 ≠ 0 ∧
      (∀ᶠ w in 𝓝 (0 : ℂ), R w = w * S w) ∧
      (fun w => R w - (Q 0 / d₁) * w) =O[𝓝 (0 : ℂ)] fun w => w ^ 2 := by
  obtain ⟨S₁, hS₁, hS₁0, hS₁ne, hS₁eq⟩ :=
    exists_linear_factor ht ht0 (by rw [htd]; exact inv_ne_zero hd)
  refine ⟨fun w => S₁ w * Q w, hS₁.mul hQ, ?_, ?_, ?_, ?_⟩
  · change S₁ 0 * Q 0 = Q 0 / d₁
    rw [hS₁0, htd, inv_mul_eq_div]
  · change S₁ 0 * Q 0 ≠ 0
    exact mul_ne_zero hS₁ne hQ0
  · filter_upwards [hR, hS₁eq] with w hw hw₁
    rw [hw, hw₁]; ring
  · have hSeq : ∀ᶠ w in 𝓝 (0 : ℂ), R w = w * (S₁ w * Q w) := by
      filter_upwards [hR, hS₁eq] with w hw hw₁
      rw [hw, hw₁]; ring
    have := isBigO_sq_of_linear_factor (hS₁.mul hQ) hSeq
    refine this.congr' ?_ (by rfl)
    filter_upwards with w
    simp only [Pi.mul_apply]
    rw [show S₁ 0 * Q 0 = Q 0 / d₁ by rw [hS₁0, htd, inv_mul_eq_div]]

/-- **The maximum-principle step of `lem:app-infinity`.**  A holomorphic ratio bounded by `C` on
the circle `|w| = ε/2` is bounded by `C` at the center, so the estimate that
Theorem `thm:app-cluster` supplies on a punctured neighborhood of infinity reaches `w = 0`. -/
theorem ratio_bound_at_center {ε C : ℝ} (hε : 0 < ε) {Φ Ψ : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ (ball 0 ε)) (hΨ : DifferentiableOn ℂ Ψ (ball 0 ε))
    (hΨ0 : ∀ w ∈ ball (0 : ℂ) ε, Ψ w ≠ 0)
    (hbd : ∀ w : ℂ, ‖w‖ = ε / 2 → ‖Φ w / Ψ w - 1‖ ≤ C) :
    ‖Φ 0 / Ψ 0 - 1‖ ≤ C := by
  set E : ℂ → ℂ := fun w => Φ w / Ψ w - 1 with hEdef
  have hsub : closure (ball (0 : ℂ) (ε / 2)) ⊆ ball (0 : ℂ) ε := by
    rw [closure_ball _ (by positivity : (ε / 2) ≠ 0)]
    exact closedBall_subset_ball (by linarith)
  have hEdiff : DifferentiableOn ℂ E (closure (ball (0 : ℂ) (ε / 2))) := fun w hw =>
    (((hΦ w (hsub hw)).div (hΨ w (hsub hw)) (hΨ0 w (hsub hw))).sub
      (differentiableWithinAt_const 1)).mono hsub
  have hdc : DiffContOnCl ℂ E (ball (0 : ℂ) (ε / 2)) := hEdiff.diffContOnCl
  have hfr : ∀ w ∈ frontier (ball (0 : ℂ) (ε / 2)), ‖E w‖ ≤ C := by
    intro w hw
    rw [frontier_ball _ (by positivity : (ε / 2) ≠ 0), mem_sphere_iff_norm, sub_zero] at hw
    exact hbd w hw
  have hz : (0 : ℂ) ∈ closure (ball (0 : ℂ) (ε / 2)) :=
    subset_closure (mem_ball_self (by positivity))
  exact Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball) hdc hfr hz

/-- **Paper `lem:app-infinity`, `eq:app-leading-coefficient`.**

`Φ_n(w) = w^n 𝒟_{n,k}(1/w)` is a polynomial in `w` with `Φ_n(0) = L_{n,k}`, and
`Ψ_n(w) = 𝒜_k(1/w) (w^{-1}𝔯_k(1/w))^{-n}` is holomorphic and zero-free on `|w| < ε` by
`eq:app-R-infinity` and `eq:app-A-infinity`.  Theorem `thm:app-cluster` bounds `Φ_n/Ψ_n - 1` by
`C q^n` on `|w| = ε/2`; the maximum principle carries that to `w = 0`, giving

  `L_{n,k} = 𝒜_k(∞) a_k^{-n} (1 + O(q^n))`.

Here `A` is `𝒜_k(1/·)` with `A 0 = 𝒜_k(∞)`, and `S` is the removable quotient of
`rootProduct_linear` with `S 0 = a_k`. -/
theorem leadingCoeff_asymptotic {ε C q : ℝ} {n : ℕ} (hε : 0 < ε) {Φ A S : ℂ → ℂ} {L a Ainf : ℂ}
    (hΦ : DifferentiableOn ℂ Φ (ball 0 ε)) (hΦ0 : Φ 0 = L)
    (hA : DifferentiableOn ℂ A (ball 0 ε)) (hA0 : A 0 = Ainf)
    (hAne : ∀ w ∈ ball (0 : ℂ) ε, A w ≠ 0)
    (hS : DifferentiableOn ℂ S (ball 0 ε)) (hS0 : S 0 = a)
    (hSne : ∀ w ∈ ball (0 : ℂ) ε, S w ≠ 0)
    (hbd : ∀ w : ℂ, ‖w‖ = ε / 2 → ‖Φ w / (A w / S w ^ n) - 1‖ ≤ C * q ^ n) :
    ∃ e : ℂ, L = Ainf / a ^ n * (1 + e) ∧ ‖e‖ ≤ C * q ^ n := by
  have hΨ : DifferentiableOn ℂ (fun w => A w / S w ^ n) (ball 0 ε) := fun w hw =>
    (hA w hw).div ((hS w hw).pow n) (pow_ne_zero n (hSne w hw))
  have hΨ0 : ∀ w ∈ ball (0 : ℂ) ε, A w / S w ^ n ≠ 0 := fun w hw =>
    div_ne_zero (hAne w hw) (pow_ne_zero n (hSne w hw))
  have hcenter := ratio_bound_at_center hε hΦ hΨ hΨ0 hbd
  refine ⟨Φ 0 / (A 0 / S 0 ^ n) - 1, ?_, hcenter⟩
  have hA0ne : A 0 ≠ 0 := hAne 0 (mem_ball_self hε)
  have hS0ne : S 0 ≠ 0 := hSne 0 (mem_ball_self hε)
  have hkey : A 0 / S 0 ^ n * (Φ 0 / (A 0 / S 0 ^ n)) = Φ 0 := by field_simp
  rw [← hA0, ← hS0, ← hΦ0,
    show (1 : ℂ) + (Φ 0 / (A 0 / S 0 ^ n) - 1) = Φ 0 / (A 0 / S 0 ^ n) by ring, hkey]

end Infinity

/-! ## The grid Hankel determinant at a higher confluence

`lem:app-higher-confluence-amplitude` reduces the `m`-fold residue block to `det[Q_{i+j}]`, one
fixed polynomial of degree `m-1` sampled on the arithmetic grid `i + j - n - k`, and evaluates it
to a constant.  The manuscript's "row and column differences reduce `det[Q_{i+j}]` to an
antitriangular determinant" is the factorization `H = B W Bᵀ` below: `B` is the unitriangular
binomial matrix, `W d e = Δ^{d+e}Q(s)` is antitriangular because `Q` has degree `m-1`, and the
value depends on neither the shift `s` nor, therefore, on `n`. -/

section HigherConfluence

open Polynomial
open scoped fwdDiff

/-- Iterated forward differences past an annihilating order stay zero. -/
private theorem fwdDiff_iter_eq_zero_of_le {F : ℂ → ℂ} {m r : ℕ} (hm : m ≤ r)
    (hF : Δ_[(1 : ℂ)] ^[m] F = 0) : Δ_[(1 : ℂ)] ^[r] F = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm, Function.iterate_add_apply, hF]
  exact Function.iterate_fixed (by ext y; simp [fwdDiff]) j

/-- The antitriangular core of `lem:app-higher-confluence-amplitude`.  If `Δ^{m+1}F = 0`, the
matrix `W d e = Δ^{d+e}F(s)` of size `m+1` vanishes below its antidiagonal and its determinant is
`(-1)^{(m+1)m/2}` times the `(m+1)`st power of the single antidiagonal value `Δ^m F(s)`.

Proved by expanding along the last row, where antitriangularity leaves the entry at column `0`
alone; the minor is the same matrix one size down for `Δ F`, and the cofactor exponent `m`
accumulates to `m + m(m-1)/2 = m(m+1)/2`. -/
theorem det_fwdDiff_hankel (m : ℕ) {F : ℂ → ℂ} (hF : Δ_[(1 : ℂ)] ^[m + 1] F = 0) (s : ℂ) :
    (Matrix.of fun i j : Fin (m + 1) => Δ_[(1 : ℂ)] ^[(i : ℕ) + (j : ℕ)] F s).det
      = (-1 : ℂ) ^ (m * (m + 1) / 2) * (Δ_[(1 : ℂ)] ^[m] F s) ^ (m + 1) := by
  induction m generalizing F with
  | zero => simp
  | succ n ih =>
    -- `Δ F` is annihilated one order sooner, so the inductive hypothesis applies to it.
    have hFD : Δ_[(1 : ℂ)] ^[n + 1] (Δ_[(1 : ℂ)] F) = 0 := by
      rw [← Function.iterate_succ_apply]; exact hF
    set A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ :=
      Matrix.of fun i j => Δ_[(1 : ℂ)] ^[(i : ℕ) + (j : ℕ)] F s with hA
    -- Expand along the last row.  Every entry there past column `0` is a difference of order
    -- at least `n + 2`, hence zero.
    rw [Matrix.det_succ_row A (Fin.last (n + 1)),
      Finset.sum_eq_single (0 : Fin (n + 2)) (fun j _ hj => ?_) (fun hj => absurd
        (Finset.mem_univ _) hj)]
    · -- The surviving cofactor.
      have hsub : A.submatrix (Fin.last (n + 1)).succAbove (0 : Fin (n + 2)).succAbove
          = Matrix.of fun i j : Fin (n + 1) =>
              Δ_[(1 : ℂ)] ^[(i : ℕ) + (j : ℕ)] (Δ_[(1 : ℂ)] F) s := by
        ext i j
        simp only [Matrix.submatrix_apply, hA, Matrix.of_apply, Fin.succAbove_last,
          Fin.succAbove_zero, Fin.val_castSucc, Fin.val_succ]
        rw [show (i : ℕ) + ((j : ℕ) + 1) = ((i : ℕ) + (j : ℕ)) + 1 by ring,
          Function.iterate_succ_apply]
      have hentry : A (Fin.last (n + 1)) 0 = Δ_[(1 : ℂ)] ^[n + 1] F s := by
        simp [hA]
      rw [hsub, hentry, ih hFD]
      have hlast : Δ_[(1 : ℂ)] ^[n] (Δ_[(1 : ℂ)] F) s = Δ_[(1 : ℂ)] ^[n + 1] F s := by
        rw [← Function.iterate_succ_apply]
      rw [hlast]
      -- `(-1)^(last + 0)` contributes `(-1)^(n+1)`, and the exponents add up.
      have hexp : (n + 1) + n * (n + 1) / 2 = (n + 1) * (n + 2) / 2 := by
        obtain ⟨t, ht⟩ := Nat.even_mul_succ_self n
        have hb : (n + 1) * (n + 2) = (t + t) + 2 * (n + 1) := by
          rw [show (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) from by ring, ht]
        rw [ht, hb]
        omega
      have hval : (Fin.last (n + 1) : ℕ) + ((0 : Fin (n + 2)) : ℕ) = n + 1 := by simp
      rw [hval, ← hexp, pow_add]
      ring
    · -- Entries of the last row past column `0` vanish.
      have hj0 : 0 < (j : ℕ) := Fin.pos_iff_ne_zero.mpr (by simpa using hj)
      have : Δ_[(1 : ℂ)] ^[(Fin.last (n + 1) : ℕ) + (j : ℕ)] F = 0 :=
        fwdDiff_iter_eq_zero_of_le (by simp; omega) hF
      simp only [hA, Matrix.of_apply, this, Pi.zero_apply, mul_zero, zero_mul]

/-- The Gregory-Newton bridge.  With `B i d = C(i,d)` unitriangular and `W d e = Δ^{d+e}F(s)`, the
matrix of `F` on the arithmetic grid `s + i + j` is `B W Bᵀ`.  Two applications of the
Gregory-Newton formula, one per index. -/
theorem hankel_grid_eq_binom_mul (M : ℕ) (F : ℂ → ℂ) (s : ℂ) :
    (Matrix.of fun i j : Fin M => F (s + (i : ℕ) + (j : ℕ)))
      = (Matrix.of fun i d : Fin M => ((Nat.choose (i : ℕ) (d : ℕ) : ℂ)))
        * (Matrix.of fun d e : Fin M => Δ_[(1 : ℂ)] ^[(d : ℕ) + (e : ℕ)] F s)
        * (Matrix.of fun i d : Fin M => ((Nat.choose (i : ℕ) (d : ℕ) : ℂ))).transpose := by
  ext i j
  -- A Gregory-Newton sum runs over `range (r+1)`; widen it to all of `Fin M`, the added binomial
  -- coefficients being zero.
  have expand : ∀ (r : Fin M) (G : ℕ → ℂ),
      ∑ d ∈ Finset.range ((r : ℕ) + 1), (Nat.choose (r : ℕ) d : ℂ) * G d
        = ∑ d : Fin M, (Nat.choose (r : ℕ) (d : ℕ) : ℂ) * G (d : ℕ) := by
    intro r G
    rw [Fin.sum_univ_eq_sum_range (fun d => (Nat.choose (r : ℕ) d : ℂ) * G d) M]
    have hsub : Finset.range ((r : ℕ) + 1) ⊆ Finset.range M := by
      have hr := r.isLt
      intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega
    refine Finset.sum_subset hsub fun d _ hd => ?_
    rw [Nat.choose_eq_zero_of_lt (by simpa using hd), Nat.cast_zero, zero_mul]
  -- Inner expansion in `j`, at base point `s`.
  have inner : ∀ d : ℕ, Δ_[(1 : ℂ)] ^[d] F (s + (j : ℕ))
      = ∑ e : Fin M, (Nat.choose (j : ℕ) (e : ℕ) : ℂ) * Δ_[(1 : ℂ)] ^[d + (e : ℕ)] F s := by
    intro d
    have hgn := shift_eq_sum_fwdDiff_iter (1 : ℂ) (Δ_[(1 : ℂ)] ^[d] F) (j : ℕ) s
    simp only [nsmul_eq_mul, mul_one] at hgn
    rw [hgn, expand j fun e => Δ_[(1 : ℂ)] ^[e] (Δ_[(1 : ℂ)] ^[d] F) s]
    exact Finset.sum_congr rfl fun e _ => by
      rw [← Function.iterate_add_apply, Nat.add_comm (e : ℕ) d]
  -- Outer expansion in `i`, at base point `s + j`.
  have outer := shift_eq_sum_fwdDiff_iter (1 : ℂ) F (i : ℕ) (s + (j : ℕ))
  simp only [nsmul_eq_mul, mul_one] at outer
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [show s + (i : ℕ) + (j : ℕ) = s + (j : ℕ) + (i : ℕ) by ring, outer,
    expand i fun d => Δ_[(1 : ℂ)] ^[d] F (s + (j : ℕ))]
  simp only [inner, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => by ring

/-- **Paper `lem:app-higher-confluence-amplitude`.**  A function annihilated by `Δ^{m+1}` — in the
lemma, the degree-`m` polynomial `Q` of the residue block — sampled on the arithmetic grid
`s + i + j` has

`det[F(s+i+j)]_{i,j=0}^{m} = (-1)^{m(m+1)/2} (Δ^m F(s))^{m+1}`.

With the manuscript's size `m` this is the displayed `(-1)^{m(m-1)/2}(Δ^{m-1}Q)^m`. -/
theorem det_hankel_grid (m : ℕ) {F : ℂ → ℂ} (hF : Δ_[(1 : ℂ)] ^[m + 1] F = 0) (s : ℂ) :
    (Matrix.of fun i j : Fin (m + 1) => F (s + (i : ℕ) + (j : ℕ))).det
      = (-1 : ℂ) ^ (m * (m + 1) / 2) * (Δ_[(1 : ℂ)] ^[m] F s) ^ (m + 1) := by
  have hlow : (Matrix.of fun i d : Fin (m + 1) =>
      ((Nat.choose (i : ℕ) (d : ℕ) : ℂ))).BlockTriangular OrderDual.toDual := by
    intro i d hid
    have hlt : (i : ℕ) < (d : ℕ) := hid
    simp only [Matrix.of_apply, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
  have hB : (Matrix.of fun i d : Fin (m + 1) => ((Nat.choose (i : ℕ) (d : ℕ) : ℂ))).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ hlow]; simp
  rw [hankel_grid_eq_binom_mul (m + 1) F s, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, hB, one_mul, mul_one, det_fwdDiff_hankel m hF s]

/-- **Paper `lem:app-higher-confluence-amplitude`, the `n`-independence.**  For a polynomial `Q`
of degree exactly `m`, the grid Hankel determinant is `(-1)^{m(m+1)/2}(m! · lead Q)^{m+1}` — the
shift `s`, which in the lemma is `-n-k`, does not appear on the right.  In the manuscript's
indexing this is `(-1)^{m(m-1)/2}((m-1)!\,\mathrm{lead}\,Q)^m`, and `(m-1)!\,\mathrm{lead}\,Q` is
the `τ^{-(m-1)}\widetilde\phi(τ)` printed there. -/
theorem det_hankel_poly_grid {m : ℕ} (Q : Polynomial ℂ) (hQ : Q.natDegree = m) (s : ℂ) :
    (Matrix.of fun i j : Fin (m + 1) => Q.eval (s + (i : ℕ) + (j : ℕ))).det
      = (-1 : ℂ) ^ (m * (m + 1) / 2) * ((Nat.factorial m : ℂ) * Q.leadingCoeff) ^ (m + 1) := by
  have hzero : Δ_[(1 : ℂ)] ^[m + 1] Q.eval = 0 :=
    Q.fwdDiff_iter_eq_zero_of_degree_lt (by omega)
  have hconst : Δ_[(1 : ℂ)] ^[m] Q.eval s = (Nat.factorial m : ℂ) * Q.leadingCoeff := by
    have := Q.fwdDiff_iter_degree_eq_factorial
    rw [hQ] at this
    rw [this]
    simp [mul_comm]
  rw [det_hankel_grid m hzero s, hconst]

end HigherConfluence

end EdreiClass
