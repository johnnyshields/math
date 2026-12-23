import EdreiRecon.Stability
import EdreiRecon.WeakLimit
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The topological embedding of the scalar reconstruction

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §4.4 «Topological stability»
(`subsec:scalar-topology`, `cor:topological-embedding`).

`cor:topological-embedding` states three equivalent conditions on a family of Schoenberg--Edrei
symbols of rank one: (1) `μ_m ⇒ μ` weakly on `[0,1]`; (2) the parameter measures converge weakly
on `[-1,1]`; (3) the reconstructed germs converge uniformly on a disk `‖u‖ ≤ r₀ < 1/12`.  This
file closes `(1) ⟺ (3)`, in both directions and in the paper's own terms.

`EdreiRecon.Stability` proves `(1) ⟹ (3)` against the hypothesis `W₁(μ_m, μ) → 0`, and
`EdreiRecon.WeakLimit` proves that weak convergence on `[0,1]` forces that supremum to zero.
What is added here:

* the two are the same hypothesis (`tendsto_W1_of_tendsto`), and conversely `W₁ → 0` recovers
  weak convergence by testing against `p ↦ p^ℓ / ℓ` (`tendsto_of_tendsto_W1`), so weak convergence
  and `W₁ → 0` are equivalent on `[0,1]` (`tendsto_iff_tendsto_W1`);
* `(1) ⟹ (3)` in the corollary's own hypothesis (`tendstoUniformlyOn_germ_of_tendsto`);
* `(3) ⟹ (1)` (`tendsto_of_tendstoUniformlyOn_germ`): uniform convergence of the germs inverts to
  uniform convergence of the Kerov transforms on a smaller disk, hence of the exponents on a circle
  inside it, and a Cauchy estimate on that circle turns this into convergence of every Taylor
  coefficient of `L_ν(w) = Σ_ℓ m_ℓ(ν) w^ℓ / ℓ`, that is, of every moment; Hausdorff determinacy
  closes it;
* `(3) ⟹ (1)` with no limit presupposed (`exists_tendsto_of_tendstoUniformlyOn_germ`), which is
  the form the corollary states: a sequence of germs converging uniformly to *some* function has a
  weak limit, and the limit function is that limit's germ;
* the equivalence `(1) ⟺ (3)` (`tendsto_iff_tendstoUniformlyOn_germ`).

The exponent of a probability measure on `[0,1]` is exhibited as an honest power series on the
unit disk (`hasFPowerSeriesOnBall_logExp`): its `ℓ`-th Taylor coefficient at the origin is
`m_ℓ(ν)/ℓ`, which is the identity `eq:absolute-radius` reads the two `Exponent` bounds off.  That
is the object the Cauchy estimate is applied to, and it is what makes the moments visible in the
germ.  The estimate itself is proved for arbitrary power series
(`norm_coeff_sub_le_of_norm_le_on_sphere`), since the leg `(2)` needs the same step on `K_μ`.

Three points where the Lean development departs from the paper, none of them silent.

*The route through `(3) ⟹ (1)` is shorter than the paper's.*  The paper reaches (1) from (3) by
way of (2), extracting the moments of `μ_m` from `M_{μ_m} = w χ_m'/χ_m`.  Here the germ is
inverted directly to the exponent — `L_ν(w) = log(Ξ_ν(w)/w)` on the punctured absolute disk — and
the Cauchy estimate is applied to `L_ν`, whose Taylor coefficients are the moments outright.  The
ingredients are the paper's (inversion on the absolute disk, Cauchy estimates, Hausdorff
determinacy); the intermediate object is not.

*The direction `(3) ⟹ (1)` is proved for every radius `0 < r₀ ≤ 1/12`*, where the paper fixes one
`r₀ < 1/12`.  Uniform convergence on the larger disk implies it on the smaller, so the Lean
hypothesis at `r₀ = 1/12` is the weakest of the family, and it is the one `(1) ⟹ (3)` produces;
the equivalence is stated there.  Inside the proof the working radius is `(25/36) r₀`, which is
what `‖Ξ_ν(w)‖ ≤ (36/25)‖w‖` allows the inverse branch to reach.

*Condition (2) is not treated, and cannot be stated in this tree.*  `eq:parameter-measure` does
not define `τ_μ` from `μ` by a formula: it characterizes it, and the existence of a purely atomic
`τ_μ` on `[-1,1]` for a general symbol is the Edrei direction of `thm:spectral-image`.
`EdreiRecon.PickImage` carries `τ` only as a `Finsupp ℝ ℝ` attached to a `FiniteEdrei`, that is on
the rational stratum, so there is no object on `[-1,1]` for a limiting `μ` to converge to.  What
leg `(2)` would consume beyond that is present: the Cauchy step above, and
`EdreiRecon.WeakLimit.tendsto_of_tendsto_integral_pow` on the interval `[-1,1]`.

Sorry-free.
-/

open MeasureTheory Filter Topology Set Metric
open scoped NNReal ENNReal

namespace EdreiRecon

/-! ## Weak convergence and the Kantorovich--Rubinstein distance agree on `[0,1]`

`EdreiRecon.Stability.W1` is the supremum of `∫ f dμ - ∫ f dν` over `Stability.testFunctions`,
which is the class `EdreiRecon.WeakLimit` runs its Bernstein argument over.  The two files meet
here.
-/

/-- **Weak convergence on `[0,1]` implies `W₁ → 0`.**  This is
`tendsto_sSup_integral_sub_of_tendsto` with `W1`'s definition folded back up: `testFunctions` is
by definition the `1`-Lipschitz class vanishing at the origin. -/
theorem tendsto_W1_of_tendsto {ι : Type*} {L : Filter ι}
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hμs : ∀ i, ∀ᵐ p ∂(μs i : Measure ℝ), p ∈ Icc (0 : ℝ) 1)
    (hμ : ∀ᵐ p ∂(μ : Measure ℝ), p ∈ Icc (0 : ℝ) 1)
    (hlim : Tendsto μs L (𝓝 μ)) :
    Tendsto (fun i => W1 (μs i : Measure ℝ) (μ : Measure ℝ)) L (𝓝 0) :=
  tendsto_sSup_integral_sub_of_tendsto hμs hμ hlim

/-- On `[0,1]`, `x ↦ x^n` is `n`-Lipschitz.  Written as a bare inequality rather than through
`LipschitzWith`, since the test function it feeds is the composite with `clamp`.  Mathlib's
`abs_pow_sub_pow_le` carries the extra factor `max |x| |y| ^ (n-1)`, which is at most `1` here. -/
theorem abs_pow_sub_pow_le_of_mem_Icc {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (n : ℕ) : |x ^ n - y ^ n| ≤ n * |x - y| := by
  have hmax : max |x| |y| ^ (n - 1) ≤ 1 := by
    apply pow_le_one₀ (le_max_iff.mpr (Or.inl (abs_nonneg x)))
    rw [max_le_iff, abs_of_nonneg hx.1, abs_of_nonneg hy.1]
    exact ⟨hx.2, hy.2⟩
  calc |x ^ n - y ^ n| ≤ |x - y| * n * max |x| |y| ^ (n - 1) := abs_pow_sub_pow_le x y n
    _ ≤ |x - y| * n * 1 := by gcongr
    _ = n * |x - y| := by ring

/-- The test function that reads off the `ℓ`-th moment: `p ↦ (clamp p)^ℓ / ℓ`, normalized so that
it is `1`-Lipschitz. -/
noncomputable def momentTest (ℓ : ℕ) (p : ℝ) : ℝ := clamp p ^ ℓ / ℓ

theorem momentTest_mem_testFunctions {ℓ : ℕ} (hℓ : ℓ ≠ 0) : momentTest ℓ ∈ testFunctions := by
  constructor
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have hl : (0 : ℝ) < ℓ := by positivity
    have hpow := abs_pow_sub_pow_le_of_mem_Icc (clamp_mem x) (clamp_mem y) ℓ
    have hcl : |clamp x - clamp y| ≤ |x - y| := by
      have h := lipschitzWith_clamp.dist_le_mul x y
      rw [Real.dist_eq, Real.dist_eq] at h
      simpa using h
    have key : |clamp x ^ ℓ / ℓ - clamp y ^ ℓ / ℓ| ≤ |x - y| := by
      rw [div_sub_div_same, abs_div, abs_of_nonneg hl.le, div_le_iff₀ hl]
      calc |clamp x ^ ℓ - clamp y ^ ℓ| ≤ ℓ * |clamp x - clamp y| := hpow
        _ ≤ ℓ * |x - y| := by gcongr
        _ = |x - y| * ℓ := by ring
    simpa [momentTest, Real.dist_eq] using key
  · simp [momentTest, zero_pow hℓ]

theorem integral_momentTest {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ p ∂ρ, p ∈ Icc (0 : ℝ) 1) (ℓ : ℕ) :
    (∫ p, momentTest ℓ p ∂ρ) = (∫ p, p ^ ℓ ∂ρ) / ℓ := by
  have hae : ∀ᵐ p ∂ρ, momentTest ℓ p = p ^ ℓ / ℓ := by
    filter_upwards [hρ] with p hp
    rw [momentTest, clamp_eq_self hp]
  rw [integral_congr_ae hae, integral_div]

/-- Every moment is `ℓ`-Lipschitz in the Kantorovich--Rubinstein distance, since `p ↦ p^ℓ / ℓ` is
a test function of the dual formula. -/
theorem abs_moment_sub_moment_le_W1 {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : ∀ᵐ p ∂μ, p ∈ Icc (0 : ℝ) 1)
    (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    |(∫ p, p ^ ℓ ∂μ) - ∫ p, p ^ ℓ ∂ν| ≤ ℓ * W1 μ ν := by
  have hl : (0 : ℝ) < ℓ := by positivity
  have hmem := momentTest_mem_testFunctions hℓ
  have hneg : (fun p => -momentTest ℓ p) ∈ testFunctions := by
    refine ⟨LipschitzWith.of_dist_le_mul fun x y => ?_, by simp [hmem.2]⟩
    have h := hmem.1.dist_le_mul x y
    simpa [Real.dist_eq, abs_sub_comm] using h
  have h₁ := le_W1 hμ hν hmem
  have h₂ := le_W1 hμ hν hneg
  rw [integral_momentTest hμ, integral_momentTest hν] at h₁
  simp only [integral_neg, integral_momentTest hμ, integral_momentTest hν] at h₂
  have key : ∀ A B : ℝ, A / ℓ - B / ℓ ≤ W1 μ ν → A - B ≤ ℓ * W1 μ ν := by
    intro A B h
    have h' := mul_le_mul_of_nonneg_left h hl.le
    rwa [mul_sub, mul_div_cancel₀ _ hl.ne', mul_div_cancel₀ _ hl.ne'] at h'
  have hd₁ := key _ _ h₁
  have hd₂ := key (∫ p, p ^ ℓ ∂ν) (∫ p, p ^ ℓ ∂μ) (by linarith)
  rw [abs_le]
  exact ⟨by linarith, hd₁⟩

/-- **`W₁ → 0` implies weak convergence on `[0,1]`.**  Each moment is controlled by `W₁`, and
Hausdorff determinacy turns moment convergence into weak convergence. -/
theorem tendsto_of_tendsto_W1 {ι : Type*} {L : Filter ι}
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hμs : ∀ i, ∀ᵐ p ∂(μs i : Measure ℝ), p ∈ Icc (0 : ℝ) 1)
    (hμ : ∀ᵐ p ∂(μ : Measure ℝ), p ∈ Icc (0 : ℝ) 1)
    (hW : Tendsto (fun i => W1 (μs i : Measure ℝ) (μ : Measure ℝ)) L (𝓝 0)) :
    Tendsto μs L (𝓝 μ) := by
  refine tendsto_of_tendsto_moment hμs hμ fun ℓ => ?_
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simpa using tendsto_const_nhds
  have hℓ' : ℓ ≠ 0 := hℓ.ne'
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hl : (0 : ℝ) < ℓ := by positivity
  filter_upwards [hW.eventually (gt_mem_nhds (show (0 : ℝ) < ε / ℓ by positivity))] with i hi
  have hb := abs_moment_sub_moment_le_W1 (hμs i) hμ hℓ'
  have hW0 : 0 ≤ W1 (μs i : Measure ℝ) (μ : Measure ℝ) := W1_nonneg (hμs i) hμ
  rw [Real.dist_eq]
  have hmul : (ℓ : ℝ) * W1 (μs i : Measure ℝ) (μ : Measure ℝ) < ℓ * (ε / ℓ) :=
    mul_lt_mul_of_pos_left hi hl
  rw [mul_div_cancel₀ _ hl.ne'] at hmul
  linarith

/-- On `[0,1]`, weak convergence and convergence in the Kantorovich--Rubinstein distance are the
same thing.  This is the bridge `EdreiRecon.Stability` records as missing. -/
theorem tendsto_iff_tendsto_W1 {ι : Type*} {L : Filter ι}
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hμs : ∀ i, ∀ᵐ p ∂(μs i : Measure ℝ), p ∈ Icc (0 : ℝ) 1)
    (hμ : ∀ᵐ p ∂(μ : Measure ℝ), p ∈ Icc (0 : ℝ) 1) :
    Tendsto μs L (𝓝 μ) ↔
      Tendsto (fun i => W1 (μs i : Measure ℝ) (μ : Measure ℝ)) L (𝓝 0) :=
  ⟨tendsto_W1_of_tendsto hμs hμ, tendsto_of_tendsto_W1 hμs hμ⟩

/-! ## `(1) ⟹ (3)` -/

/-- **The implication `(1) ⟹ (3)` of `cor:topological-embedding`, in the corollary's own
hypothesis.**  Weak convergence of probability measures on `[0,1]` forces the reconstructed germs
to converge uniformly on the absolute disk `‖u‖ ≤ 1/12`. -/
theorem tendstoUniformlyOn_germ_of_tendsto {ι : Type*} {L : Filter ι}
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hμs : ∀ i, ∀ᵐ p ∂(μs i : Measure ℝ), p ∈ Icc (0 : ℝ) 1)
    (hμ : ∀ᵐ p ∂(μ : Measure ℝ), p ∈ Icc (0 : ℝ) 1)
    (hlim : Tendsto μs L (𝓝 μ)) :
    TendstoUniformlyOn (fun i u => (momentExponent (μs i : Measure ℝ) (hμs i)).germ u)
      (fun u => (momentExponent (μ : Measure ℝ) hμ).germ u) L (closedBall (0 : ℂ) (1 / 12)) :=
  tendstoUniformlyOn_germ_of_tendsto_W1 hμs hμ (tendsto_W1_of_tendsto hμs hμ hlim)

/-! ## Inverting the germ

`(3) ⟹ (1)` runs the chain of `EdreiRecon.Stability` backwards.  Two germs uniformly close on
`‖u‖ ≤ r₀` have uniformly close Kerov transforms on `‖w‖ ≤ (25/36) r₀`, because the inverse branch
of one transform is a preimage for the other; the transforms then have uniformly close exponents
on any circle inside that disk, because `Ξ_ν(w)/w = e^{L_ν(w)}` stays in the disk `‖z - 1‖ ≤ 1/5`
where `log` is `5/4`-Lipschitz.
-/

namespace Exponent

variable (E E' : Exponent) {w w₁ w₂ : ℂ}

/-- The Kerov transform is `36/25`-Lipschitz on the absolute disk, the upper counterpart of
`le_norm_Xi_sub_Xi`. -/
theorem norm_Xi_sub_Xi_le_mul (hw₁ : ‖w₁‖ ≤ 1 / 6) (hw₂ : ‖w₂‖ ≤ 1 / 6) :
    ‖E.Xi w₁ - E.Xi w₂‖ ≤ 36 / 25 * ‖w₁ - w₂‖ := by
  have h := E.norm_perturbation_sub_le hw₁ hw₂
  have hrw : E.Xi w₁ - E.Xi w₂ = (w₁ - w₂) + ((E.Xi w₁ - w₁) - (E.Xi w₂ - w₂)) := by ring
  have htri := norm_add_le (w₁ - w₂) ((E.Xi w₁ - w₁) - (E.Xi w₂ - w₂))
  rw [hrw]
  linarith

/-- `‖Ξ_ν(w)‖ ≤ (36/25)‖w‖`: the transform does not leave the disk of radius `(36/25)‖w‖`.  This
is what fixes the working radius of `(3) ⟹ (1)`. -/
theorem norm_Xi_le (hw : ‖w‖ ≤ 1 / 6) : ‖E.Xi w‖ ≤ 36 / 25 * ‖w‖ := by
  have h := E.norm_Xi_sub_Xi_le_mul hw (w₂ := 0) (by norm_num)
  simpa using h

/-- **The germ inverts.**  If two germs are within `S` on `‖u‖ ≤ r₀`, their Kerov transforms are
within `(36/25) S` on `‖w‖ ≤ (25/36) r₀`.  For `w` in that disk `u = Ξ_{ν'}(w)` lies in `‖u‖ ≤ r₀`,
so `w = η_{ν'}(u)`, and `Ξ_ν(w) - Ξ_{ν'}(w) = Ξ_ν(η_{ν'}(u)) - Ξ_ν(η_ν(u))` is the image under a
Lipschitz map of the difference of the two branches. -/
theorem norm_Xi_sub_Xi_le_of_germ {S r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 12)
    (hS : ∀ u : ℂ, ‖u‖ ≤ r₀ → ‖E.germ u - E'.germ u‖ ≤ S)
    (hw : ‖w‖ ≤ 25 / 36 * r₀) : ‖E.Xi w - E'.Xi w‖ ≤ 36 / 25 * S := by
  have hw6 : ‖w‖ ≤ 1 / 6 := by
    have : (25 : ℝ) / 36 * r₀ ≤ 25 / 36 * (1 / 12) := by linarith
    linarith
  set u : ℂ := E'.Xi w with hu_def
  have hur₀ : ‖u‖ ≤ r₀ := by
    have h := E'.norm_Xi_le hw6
    have : (36 : ℝ) / 25 * ‖w‖ ≤ 36 / 25 * (25 / 36 * r₀) := by linarith
    rw [hu_def]; linarith
  have hu12 : ‖u‖ ≤ 1 / 12 := le_trans hur₀ hr₀'
  have hetaw : E'.eta u = w := (E'.eq_eta hu12 hw6 rfl).symm
  have hXieta : E.Xi (E.eta u) = u := E.Xi_eta hu12
  have hrw : E.Xi w - E'.Xi w = E.Xi w - E.Xi (E.eta u) := by rw [hXieta, hu_def]
  have hL := E.norm_Xi_sub_Xi_le_mul hw6 (E.eta_mem hu12)
  have hdiff : ‖w - E.eta u‖ ≤ S := by
    have h := hS u hur₀
    rw [E.norm_germ_sub_germ E' u] at h
    have : w - E.eta u = -(E.eta u - E'.eta u) := by rw [hetaw]; ring
    rw [this, norm_neg]
    exact h
  rw [hrw]
  calc ‖E.Xi w - E.Xi (E.eta u)‖ ≤ 36 / 25 * ‖w - E.eta u‖ := hL
    _ ≤ 36 / 25 * S := by gcongr

end Exponent

/-- `Complex.log` is `5/4`-Lipschitz on the disk `‖z - 1‖ ≤ 1/5`, where the Kerov quotient
`Ξ_ν(w)/w = e^{L_ν(w)}` lives. -/
theorem norm_clog_sub_clog_le {a b : ℂ} (ha : ‖a - 1‖ ≤ 1 / 5) (hb : ‖b - 1‖ ≤ 1 / 5) :
    ‖Complex.log a - Complex.log b‖ ≤ 5 / 4 * ‖a - b‖ := by
  have hmem : ∀ z : ℂ, z ∈ closedBall (1 : ℂ) (1 / 5) → ‖z - 1‖ ≤ 1 / 5 := by
    intro z hz; simpa [dist_eq_norm] using hz
  have hslit : ∀ z : ℂ, ‖z - 1‖ ≤ 1 / 5 → z ∈ Complex.slitPlane := by
    intro z hz
    have h1 : ‖z - 1‖ < 1 := by linarith
    have := Complex.mem_slitPlane_of_norm_lt_one h1
    simpa using this
  have hnorm : ∀ z : ℂ, ‖z - 1‖ ≤ 1 / 5 → ‖z⁻¹‖ ≤ 5 / 4 := by
    intro z hz
    have hge : (4 : ℝ) / 5 ≤ ‖z‖ := by
      have h := norm_sub_norm_le (1 : ℂ) z
      rw [norm_one, norm_sub_rev] at h
      linarith
    have hz0 : ‖z‖ ≠ 0 := by positivity
    rw [norm_inv]
    rw [inv_le_comm₀ (lt_of_lt_of_le (by norm_num) hge) (by norm_num)]
    linarith
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Complex.log) (f' := fun z : ℂ => z⁻¹) (C := 5 / 4)
    (s := closedBall (1 : ℂ) (1 / 5))
    (fun z hz => (Complex.hasDerivAt_log (hslit z (hmem z hz))).hasDerivWithinAt)
    (fun z hz => hnorm z (hmem z hz)) (convex_closedBall _ _)
    (by simpa [dist_eq_norm] using hb) (by simpa [dist_eq_norm] using ha)
  exact key

namespace Exponent

variable (E E' : Exponent) {w : ℂ}

/-- `L_ν(w) = log (Ξ_ν(w)/w)` off the origin: the exponent is the principal logarithm of the
Kerov quotient, since `‖L_ν‖ ≤ log(6/5) < π` keeps it on the principal branch. -/
theorem L_eq_clog (hw : ‖w‖ ≤ 1 / 6) (hw0 : w ≠ 0) : E.L w = Complex.log (E.Xi w / w) := by
  have hq : E.Xi w / w = Complex.exp (E.L w) := by
    rw [Xi, mul_comm, mul_div_assoc, div_self hw0, mul_one]
  have hlog : Real.log (6 / 5) < Real.pi := by
    have h1 : Real.log (6 / 5) ≤ 6 / 5 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h2 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    linarith
  have him : |(E.L w).im| ≤ Real.log (6 / 5) :=
    le_trans (Complex.abs_im_le_norm _) (E.norm_L_le w hw)
  have h1 : -Real.pi < (E.L w).im := by
    have := abs_le.1 him
    linarith [this.1]
  have h2 : (E.L w).im ≤ Real.pi := by
    have := abs_le.1 him
    linarith [this.2]
  rw [hq, Complex.log_exp h1 h2]

/-- The exponents inherit the closeness of the Kerov transforms, with the factor `5/4‖w‖` that
`norm_clog_sub_clog_le` supplies. -/
theorem norm_L_sub_L_le_of_Xi (hw : ‖w‖ ≤ 1 / 6) (hw0 : w ≠ 0) :
    ‖E.L w - E'.L w‖ ≤ 5 / 4 * (‖E.Xi w - E'.Xi w‖ / ‖w‖) := by
  have hq : ∀ F : Exponent, F.Xi w / w = Complex.exp (F.L w) := by
    intro F
    rw [Xi, mul_comm, mul_div_assoc, div_self hw0, mul_one]
  have ha : ‖E.Xi w / w - 1‖ ≤ 1 / 5 := by rw [hq E]; exact E.norm_exp_L_sub_one_le hw
  have hb : ‖E'.Xi w / w - 1‖ ≤ 1 / 5 := by rw [hq E']; exact E'.norm_exp_L_sub_one_le hw
  have hkey := norm_clog_sub_clog_le ha hb
  rw [← E.L_eq_clog hw hw0, ← E'.L_eq_clog hw hw0] at hkey
  have hdiff : E.Xi w / w - E'.Xi w / w = (E.Xi w - E'.Xi w) / w := by rw [div_sub_div_same]
  rw [hdiff, norm_div] at hkey
  exact hkey

end Exponent

/-! ## The exponent is its moment series

`eq:absolute-radius` reads the two `Exponent` bounds off `L_ν(w) = Σ_{ℓ ≥ 1} m_ℓ(ν) w^ℓ / ℓ`.
That identity is proved here as a genuine power series expansion on the unit disk: the Taylor
series of `-log(1 - wp)` in `w` is integrated term by term against `ν`, dominated by the geometric
series.  It is what makes the moments accessible to a Cauchy estimate on `L_ν`.
-/

/-- The formal power series `Σ_ℓ (m_ℓ(ν)/ℓ) w^ℓ`, whose sum is the exponent `L_ν`.  The `ℓ = 0`
coefficient is `m_0/0 = 0`, matching the constant term `L_ν(0) = 0`. -/
noncomputable def momentSeries (ν : Measure ℝ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  fun ℓ => ContinuousMultilinearMap.mkPiRing ℂ (Fin ℓ) (((∫ p, p ^ ℓ ∂ν : ℝ) : ℂ) / ℓ)

@[simp] theorem momentSeries_coeff (ν : Measure ℝ) (ℓ : ℕ) :
    (momentSeries ν).coeff ℓ = ((∫ p, p ^ ℓ ∂ν : ℝ) : ℂ) / ℓ := by
  simp [momentSeries, FormalMultilinearSeries.coeff]

theorem abs_moment_le_one {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) (ℓ : ℕ) : |∫ p, p ^ ℓ ∂ν| ≤ 1 := by
  have hb : ∀ᵐ p ∂ν, ‖p ^ ℓ‖ ≤ 1 := by
    filter_upwards [hν] with p hp
    rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hp.1]
    exact pow_le_one₀ hp.1 hp.2
  have h := norm_integral_le_of_norm_le_const (μ := ν) hb
  rw [Real.norm_eq_abs] at h
  simpa using h

theorem norm_momentSeries_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) (ℓ : ℕ) : ‖momentSeries ν ℓ‖ ≤ 1 := by
  rw [FormalMultilinearSeries.norm_apply_eq_norm_coef, momentSeries_coeff, norm_div,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · norm_num
  have hl : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have := abs_moment_le_one hν ℓ
  rw [div_le_one (by linarith)]
  linarith

theorem le_radius_momentSeries {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) : 1 ≤ (momentSeries ν).radius := by
  have h := (momentSeries ν).le_radius_of_bound (r := 1) 1 fun n => by
    simpa using norm_momentSeries_le hν n
  simpa using h

/-- The exponent is the sum of its moment series on the unit disk.  Term by term this is
`-log(1 - wp) = Σ_ℓ (wp)^ℓ / ℓ`, integrated against `ν`. -/
theorem hasSum_momentSeries {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun ℓ : ℕ => w ^ ℓ * (((∫ p, p ^ ℓ ∂ν : ℝ) : ℂ) / ℓ)) (logExp ν w) := by
  have hgeom : Summable fun ℓ : ℕ => ‖w‖ ^ ℓ / ℓ := by
    refine Summable.of_nonneg_of_le (fun ℓ => by positivity) (fun ℓ => ?_)
      (summable_geometric_of_lt_one (norm_nonneg w) hw)
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · norm_num
    have hl : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    exact div_le_self (by positivity) hl
  have hmain : HasSum (fun ℓ : ℕ => ∫ p, (w * (p : ℂ)) ^ ℓ / ℓ ∂ν) (logExp ν w) := by
    refine hasSum_integral_of_dominated_convergence (fun ℓ _ => ‖w‖ ^ ℓ / ℓ)
      (fun ℓ => ?_) (fun ℓ => ?_) (Filter.Eventually.of_forall fun _ => hgeom)
      (integrable_const _) ?_
    · exact (Continuous.aestronglyMeasurable (by fun_prop))
    · filter_upwards [hν] with p hp
      rw [norm_div, norm_pow, Complex.norm_natCast]
      gcongr
      exact norm_mul_ofReal_le hp
    · filter_upwards [hν] with p hp
      have hz : ‖w * (p : ℂ)‖ < 1 := lt_of_le_of_lt (norm_mul_ofReal_le hp) hw
      simpa [logKernel] using Complex.hasSum_taylorSeries_neg_log hz
  refine hmain.congr_fun fun ℓ => ?_
  have hpow : ∀ p : ℝ, (w * (p : ℂ)) ^ ℓ / ℓ = (w ^ ℓ / ℓ) * ((p : ℂ) ^ ℓ) := by
    intro p; rw [mul_pow]; ring
  have hint : (∫ p, (w * (p : ℂ)) ^ ℓ / ℓ ∂ν) = (w ^ ℓ / ℓ) * ∫ p, ((p : ℝ) : ℂ) ^ ℓ ∂ν := by
    simp_rw [hpow]
    rw [integral_const_mul]
  have hofReal : (∫ p, ((p : ℝ) : ℂ) ^ ℓ ∂ν) = ((∫ p, p ^ ℓ ∂ν : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_pow]
    exact integral_ofReal
  rw [hint, hofReal]
  ring

/-- **`L_ν` is analytic on the unit disk with Taylor coefficients `m_ℓ(ν)/ℓ`.** -/
theorem hasFPowerSeriesOnBall_logExp {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) :
    HasFPowerSeriesOnBall (logExp ν) (momentSeries ν) 0 1 where
  r_le := le_radius_momentSeries hν
  r_pos := by norm_num
  hasSum := by
    intro y hy
    have hy' : ‖y‖ < 1 := by
      have h1 : ‖y‖ₑ < ((1 : ℝ≥0) : ℝ≥0∞) := by simpa using hy
      rw [enorm_lt_coe] at h1
      exact_mod_cast h1
    have h := hasSum_momentSeries hν hy'
    simpa [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul] using h

/-! ## `(3) ⟹ (1)`

The Cauchy estimate on a circle inside the absolute disk: two exponents uniformly close on the
circle `‖w‖ = r` have Taylor coefficients within `ε/r^ℓ`, and those coefficients are the moments.
-/

/-- **Cauchy's estimate, in coefficient form.**  Two functions analytic at the origin whose
difference is analytic on the closed disk of radius `r` and bounded by `ε` on its boundary circle
have `ℓ`-th Taylor coefficients within `ε / r^ℓ`.

Stated for arbitrary power series rather than for `momentSeries`: the same step is what the
parameter-measure leg `(2)` of `cor:topological-embedding` consumes, on `K_μ` in place of `L_μ`. -/
theorem norm_coeff_sub_le_of_norm_le_on_sphere {f g : ℂ → ℂ}
    {p q : FormalMultilinearSeries ℂ ℂ ℂ} (hf : HasFPowerSeriesAt f p 0)
    (hg : HasFPowerSeriesAt g q 0) {r : ℝ} (hr0 : 0 < r)
    (hd : DifferentiableOn ℂ (f - g) (closedBall (0 : ℂ) r)) {ε : ℝ}
    (hsup : ∀ w : ℂ, ‖w‖ = r → ‖f w - g w‖ ≤ ε) (ℓ : ℕ) :
    ‖p.coeff ℓ - q.coeff ℓ‖ ≤ ε / r ^ ℓ := by
  lift r to ℝ≥0 using hr0.le
  have hrpos : (0 : ℝ≥0) < r := by exact_mod_cast hr0
  have hrabs : |(r : ℝ)| = (r : ℝ) := abs_of_nonneg r.coe_nonneg
  have hsphere : ∀ θ : ℝ, ‖circleMap 0 (r : ℝ) θ‖ = (r : ℝ) := by
    intro θ; rw [norm_circleMap_zero, hrabs]
  have hε0 : 0 ≤ ε := le_trans (norm_nonneg _) (hsup _ (hsphere 0))
  have h2 : HasFPowerSeriesOnBall (f - g) (cauchyPowerSeries (f - g) 0 (r : ℝ)) 0 (r : ℝ≥0) :=
    hd.hasFPowerSeriesOnBall hrpos
  have heq : p - q = cauchyPowerSeries (f - g) 0 (r : ℝ) :=
    (hf.sub hg).eq_formalMultilinearSeries h2.hasFPowerSeriesAt
  have hcont : Continuous fun θ : ℝ => (f - g) (circleMap 0 (r : ℝ) θ) := by
    refine hd.continuousOn.comp_continuous (continuous_circleMap 0 _) fun θ => ?_
    simp [mem_closedBall, dist_eq_norm, hsphere θ]
  have hint : (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖(f - g) (circleMap 0 (r : ℝ) θ)‖)
      ≤ 2 * Real.pi * ε := by
    have hmono := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 2 * Real.pi)
      (f := fun θ : ℝ => ‖(f - g) (circleMap 0 (r : ℝ) θ)‖)
      (g := fun _ : ℝ => ε) (by positivity) (hcont.norm.intervalIntegrable _ _)
      (intervalIntegrable_const (μ := MeasureTheory.volume) (c := ε))
      (fun θ _ => hsup _ (hsphere θ))
    simpa using hmono
  have hbound := norm_cauchyPowerSeries_le (f - g) 0 (r : ℝ) ℓ
  rw [← heq] at hbound
  have hcoefeq : ‖(p - q) ℓ‖ = ‖p.coeff ℓ - q.coeff ℓ‖ := by
    rw [FormalMultilinearSeries.norm_apply_eq_norm_coef]
    congr 1
  rw [hcoefeq] at hbound
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hstep : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖(f - g) (circleMap 0 (r : ℝ) θ)‖ ≤ ε := by
    rw [inv_mul_le_iff₀ hpi]
    linarith
  calc ‖p.coeff ℓ - q.coeff ℓ‖
      ≤ ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖(f - g) (circleMap 0 (r : ℝ) θ)‖) * |(r : ℝ)|⁻¹ ^ ℓ := hbound
    _ ≤ ε * |(r : ℝ)|⁻¹ ^ ℓ := by gcongr
    _ = ε / (r : ℝ) ^ ℓ := by rw [hrabs, inv_pow, div_eq_mul_inv]

/-- The Cauchy estimate on the moment series: uniform closeness of two exponents on the circle
`‖w‖ = r` bounds the difference of their `ℓ`-th moments, divided by `ℓ`, by `ε / r^ℓ`. -/
theorem norm_coeff_sub_le_of_sphere {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : ∀ᵐ p ∂μ, p ∈ Icc (0 : ℝ) 1)
    (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 6) {ε : ℝ}
    (hsup : ∀ w : ℂ, ‖w‖ = r → ‖logExp μ w - logExp ν w‖ ≤ ε) (ℓ : ℕ) :
    ‖(momentSeries μ).coeff ℓ - (momentSeries ν).coeff ℓ‖ ≤ ε / r ^ ℓ := by
  refine norm_coeff_sub_le_of_norm_le_on_sphere (hasFPowerSeriesOnBall_logExp hμ).hasFPowerSeriesAt
    (hasFPowerSeriesOnBall_logExp hν).hasFPowerSeriesAt hr0 (fun z hz => ?_) hsup ℓ
  have hz' : ‖z‖ ≤ 1 / 6 := by
    have hzr : ‖z‖ ≤ r := by simpa [dist_eq_norm] using hz
    linarith
  exact ((hasDerivAt_logExp hμ hz').sub
    (hasDerivAt_logExp hν hz')).differentiableAt.differentiableWithinAt

/-- **Uniformly close germs have uniformly close moments.**  The whole chain: invert the germ to
the Kerov transform on `‖w‖ ≤ (25/36) r₀`, pass to the exponent on the circle of that radius, and
apply the Cauchy estimate to the moment series. -/
theorem abs_moment_sub_moment_le_of_germ {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : ∀ᵐ p ∂μ, p ∈ Icc (0 : ℝ) 1)
    (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) {r₀ S : ℝ} (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 12)
    (hgerm : ∀ u : ℂ, ‖u‖ ≤ r₀ →
      ‖(momentExponent μ hμ).germ u - (momentExponent ν hν).germ u‖ ≤ S)
    {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    |(∫ p, p ^ ℓ ∂μ) - ∫ p, p ^ ℓ ∂ν| ≤ ℓ * (9 / 5) * S / (25 / 36 * r₀) ^ (ℓ + 1) := by
  set E := momentExponent μ hμ with hE
  set E' := momentExponent ν hν with hE'
  set r : ℝ := 25 / 36 * r₀ with hrdef
  have hr0 : 0 < r := by rw [hrdef]; linarith
  have hr6 : r ≤ 1 / 6 := by rw [hrdef]; linarith
  have hL : ∀ w : ℂ, ‖w‖ = r → ‖logExp μ w - logExp ν w‖ ≤ 9 / 5 * S / r := by
    intro w hw
    have hw6 : ‖w‖ ≤ 1 / 6 := by rw [hw]; exact hr6
    have hw0 : w ≠ 0 := by
      intro h
      rw [h, norm_zero] at hw
      linarith
    have hXiw : ‖E.Xi w - E'.Xi w‖ ≤ 36 / 25 * S :=
      E.norm_Xi_sub_Xi_le_of_germ E' hr₀ hr₀' hgerm (le_of_eq hw)
    have h := E.norm_L_sub_L_le_of_Xi E' hw6 hw0
    rw [hw] at h
    calc ‖logExp μ w - logExp ν w‖ = ‖E.L w - E'.L w‖ := rfl
      _ ≤ 5 / 4 * (‖E.Xi w - E'.Xi w‖ / r) := h
      _ ≤ 5 / 4 * (36 / 25 * S / r) := by gcongr
      _ = 9 / 5 * S / r := by ring
  have hcoeff := norm_coeff_sub_le_of_sphere hμ hν hr0 hr6 hL ℓ
  rw [momentSeries_coeff, momentSeries_coeff, div_sub_div_same, ← Complex.ofReal_sub, norm_div,
    Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs] at hcoeff
  have hl : (0 : ℝ) < ℓ := by positivity
  rw [div_le_iff₀ hl] at hcoeff
  calc |(∫ p, p ^ ℓ ∂μ) - ∫ p, p ^ ℓ ∂ν| ≤ 9 / 5 * S / r / r ^ ℓ * ℓ := hcoeff
    _ = ℓ * (9 / 5) * S / r ^ (ℓ + 1) := by rw [pow_succ]; field_simp

/-- **The implication `(3) ⟹ (1)` of `cor:topological-embedding`.**  Uniform convergence of the
reconstructed germs on any disk `‖u‖ ≤ r₀ ≤ 1/12` forces the measures to converge weakly on
`[0,1]`: the Cauchy estimate turns it into convergence of every moment, and Hausdorff determinacy
closes it. -/
theorem tendsto_of_tendstoUniformlyOn_germ {ι : Type*} {L : Filter ι}
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hμs : ∀ i, ∀ᵐ p ∂(μs i : Measure ℝ), p ∈ Icc (0 : ℝ) 1)
    (hμ : ∀ᵐ p ∂(μ : Measure ℝ), p ∈ Icc (0 : ℝ) 1) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀' : r₀ ≤ 1 / 12)
    (hunif : TendstoUniformlyOn (fun i u => (momentExponent (μs i : Measure ℝ) (hμs i)).germ u)
      (fun u => (momentExponent (μ : Measure ℝ) hμ).germ u) L (closedBall (0 : ℂ) r₀)) :
    Tendsto μs L (𝓝 μ) := by
  refine tendsto_of_tendsto_moment hμs hμ fun ℓ => ?_
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓpos
  · simpa using tendsto_const_nhds
  have hℓ : ℓ ≠ 0 := hℓpos.ne'
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓpos
  set r : ℝ := 25 / 36 * r₀ with hrdef
  have hr0 : 0 < r := by rw [hrdef]; linarith
  set C : ℝ := ℓ * (9 / 5) / r ^ (ℓ + 1) with hC
  have hC0 : 0 < C := by
    rw [hC]
    exact div_pos (by linarith) (by positivity)
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hS0 : 0 < δ / (2 * C) := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif (δ / (2 * C)) hS0] with i hi
  have hgerm : ∀ u : ℂ, ‖u‖ ≤ r₀ →
      ‖(momentExponent (μs i : Measure ℝ) (hμs i)).germ u
        - (momentExponent (μ : Measure ℝ) hμ).germ u‖ ≤ δ / (2 * C) := by
    intro u hu
    have h := hi u (by simpa [mem_closedBall, dist_eq_norm] using hu)
    rw [dist_eq_norm, norm_sub_rev] at h
    exact h.le
  have hb := abs_moment_sub_moment_le_of_germ (hμs i) hμ hr₀ hr₀' hgerm hℓ
  rw [Real.dist_eq]
  have hval : (ℓ : ℝ) * (9 / 5) * (δ / (2 * C)) / r ^ (ℓ + 1) = δ / 2 := by
    rw [hC]
    field_simp
  rw [← hrdef, hval] at hb
  linarith

/-- **`cor:topological-embedding`, the legs `(1) ⟺ (3)`.**  Weak convergence of probability
measures on `[0,1]` and uniform convergence of their reconstructed germs on the absolute disk
`‖u‖ ≤ 1/12` are the same thing. -/
theorem tendsto_iff_tendstoUniformlyOn_germ {ι : Type*} {L : Filter ι}
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hμs : ∀ i, ∀ᵐ p ∂(μs i : Measure ℝ), p ∈ Icc (0 : ℝ) 1)
    (hμ : ∀ᵐ p ∂(μ : Measure ℝ), p ∈ Icc (0 : ℝ) 1) :
    Tendsto μs L (𝓝 μ) ↔
      TendstoUniformlyOn (fun i u => (momentExponent (μs i : Measure ℝ) (hμs i)).germ u)
        (fun u => (momentExponent (μ : Measure ℝ) hμ).germ u) L (closedBall (0 : ℂ) (1 / 12)) :=
  ⟨tendstoUniformlyOn_germ_of_tendsto hμs hμ,
    tendsto_of_tendstoUniformlyOn_germ hμs hμ (by norm_num) le_rfl⟩

/-- **`(3) ⟹ (1)` with no limit presupposed**, which is the form `cor:topological-embedding`
states: a sequence of reconstructed germs converging uniformly on `‖u‖ ≤ r₀` to *some* function
forces a weak limit to exist, and the limit function is the germ of that limit measure.

The estimate of `abs_moment_sub_moment_le_of_germ` applies to any two members of the family, so
uniform convergence makes each moment sequence Cauchy; completeness of `ℝ` supplies the limits and
`WeakLimit.exists_tendsto_of_forall_exists_moment` the measure. -/
theorem exists_tendsto_of_tendstoUniformlyOn_germ {μs : ℕ → ProbabilityMeasure ℝ}
    (hμs : ∀ n, ∀ᵐ p ∂(μs n : Measure ℝ), p ∈ Icc (0 : ℝ) 1) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀' : r₀ ≤ 1 / 12) {F : ℂ → ℂ}
    (hunif : TendstoUniformlyOn (fun n u => (momentExponent (μs n : Measure ℝ) (hμs n)).germ u)
      F atTop (closedBall (0 : ℂ) r₀)) :
    ∃ (μ : ProbabilityMeasure ℝ) (hμ : ∀ᵐ p ∂(μ : Measure ℝ), p ∈ Icc (0 : ℝ) 1),
      Tendsto μs atTop (𝓝 μ) ∧
        ∀ u : ℂ, ‖u‖ ≤ r₀ → F u = (momentExponent (μ : Measure ℝ) hμ).germ u := by
  set r : ℝ := 25 / 36 * r₀ with hrdef
  have hr0 : 0 < r := by rw [hrdef]; linarith
  have hmom : ∀ ℓ : ℕ, ∃ c : ℝ,
      Tendsto (fun n => ∫ p, p ^ ℓ ∂(μs n : Measure ℝ)) atTop (𝓝 c) := by
    intro ℓ
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓpos
    · exact ⟨1, by simp⟩
    have hℓ : ℓ ≠ 0 := hℓpos.ne'
    have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓpos
    set C : ℝ := ℓ * (9 / 5) / r ^ (ℓ + 1) with hC
    have hC0 : 0 < C := by rw [hC]; exact div_pos (by linarith) (by positivity)
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      (Metric.tendstoUniformlyOn_iff.1 hunif (ε / (4 * C)) (by positivity))
    refine ⟨N, fun m hm n hn => ?_⟩
    have hgerm : ∀ u : ℂ, ‖u‖ ≤ r₀ →
        ‖(momentExponent (μs m : Measure ℝ) (hμs m)).germ u
          - (momentExponent (μs n : Measure ℝ) (hμs n)).germ u‖ ≤ ε / (2 * C) := by
      intro u hu
      have humem : u ∈ closedBall (0 : ℂ) r₀ := by simpa [dist_eq_norm] using hu
      have h1 := hN m hm u humem
      have h2 := hN n hn u humem
      rw [dist_eq_norm, norm_sub_rev] at h1
      rw [dist_eq_norm] at h2
      have hsplit : ε / (4 * C) + ε / (4 * C) = ε / (2 * C) := by field_simp; ring
      calc ‖(momentExponent (μs m : Measure ℝ) (hμs m)).germ u
            - (momentExponent (μs n : Measure ℝ) (hμs n)).germ u‖
          ≤ ‖(momentExponent (μs m : Measure ℝ) (hμs m)).germ u - F u‖
            + ‖F u - (momentExponent (μs n : Measure ℝ) (hμs n)).germ u‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ε / (4 * C) + ε / (4 * C) := by linarith
        _ = ε / (2 * C) := hsplit
    have hb := abs_moment_sub_moment_le_of_germ (hμs m) (hμs n) hr₀ hr₀' hgerm hℓ
    rw [← hrdef] at hb
    have hval : (ℓ : ℝ) * (9 / 5) * (ε / (2 * C)) / r ^ (ℓ + 1) = ε / 2 := by
      rw [hC]; field_simp
    rw [hval] at hb
    rw [Real.dist_eq]
    linarith
  obtain ⟨μ, hμ, hlim⟩ := exists_tendsto_of_forall_exists_moment hμs hmom
  refine ⟨μ, hμ, hlim, fun u hu => ?_⟩
  have humem : u ∈ closedBall (0 : ℂ) r₀ := by simpa [dist_eq_norm] using hu
  have hu12 : u ∈ closedBall (0 : ℂ) (1 / 12) := by
    simp only [mem_closedBall, dist_zero_right]
    linarith
  exact tendsto_nhds_unique (hunif.tendsto_at humem)
    ((tendstoUniformlyOn_germ_of_tendsto hμs hμ hlim).tendsto_at hu12)

/-! ## Axiom-footprint guards

A regression test, not documentation: a `sorry` anywhere in a dependency chain makes
`#print axioms` report `sorryAx`, `#guard_msgs` then errors, and `lake build` fails.
-/

/-- info: 'EdreiRecon.tendsto_iff_tendsto_W1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_iff_tendsto_W1

/-- info: 'EdreiRecon.hasFPowerSeriesOnBall_logExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasFPowerSeriesOnBall_logExp

/-- info: 'EdreiRecon.norm_coeff_sub_le_of_norm_le_on_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_coeff_sub_le_of_norm_le_on_sphere

/-- info: 'EdreiRecon.abs_moment_sub_moment_le_of_germ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms abs_moment_sub_moment_le_of_germ

/-- info: 'EdreiRecon.tendsto_iff_tendstoUniformlyOn_germ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_iff_tendstoUniformlyOn_germ

/-- info: 'EdreiRecon.exists_tendsto_of_tendstoUniformlyOn_germ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_tendsto_of_tendstoUniformlyOn_germ

end EdreiRecon
