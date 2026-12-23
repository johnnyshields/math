/-
# Uniform convergence of the polynomial Edrei approximants

Formalizes `shields-2026-edrei-spectral-classification.tex`, Appendix A «Uniform
meromorphic Andréief and residue estimates» (`app:uniform-asymptotics`,
`lem:app-product-convergence`, `lem:app-root-convergence`, `lem:app-subset-gap`).

The Edrei symbol's numerator and denominator are the entire functions

  `A(t) = exp (-γ t) ∏' i, (1 - αᵢ t)`,   `C(t) = ∏' j, (1 + βⱼ t)`,

and the pencil `H_z(t) = (1 - z) C(t) + z A(t)` of `eq:app-Hz` interpolates them.  The
polynomial approximants of `eq:app-approximants` truncate both products at `N` terms and
replace the exponential by `(1 - γ t / N) ^ N`.

What is proved (`lem:app-product-convergence`):

* **The tail bound.**  For summable `α` and `β` the discarded linear terms
  `∑_{i ≥ N} |αᵢ| ‖t‖ + ∑_{j ≥ N} |βⱼ| ‖t‖` tend to `0` uniformly on `‖t‖ ≤ R`.
* **Truncated products converge.**  `∏_{i < N} (1 + cᵢ t) → ∏' i, (1 + cᵢ t)` uniformly on
  every closed disc, for any `c` with `∑ |cᵢ| < ∞`, and the limit is entire.
* **The exponential factor converges.**  `(1 + w x / N) ^ N → exp (w x)` uniformly on any
  set where `w` is bounded, via the quadratic bound on `log (1 + z) - z`.  This is the one
  step with no counterpart in Mathlib, which carries only the pointwise limit.
* **`A_N → A`, `C_N → C`, `H_{N,z} → H_z`.**  The pencil is affine in `z`, so a bound on
  the spectral parameter makes the convergence uniform in `z` and `t` jointly, on
  `K ×ˢ closedBall 0 R`.
* **`eq:app-Cm-convergence`.**  Cauchy's estimates upgrade locally uniform convergence of
  holomorphic functions to locally uniform convergence of every fixed derivative
  `∂_t^m`, and the affine dependence on `z` again gives joint uniformity.
* **The kernel.**  Where `|H_z| ≥ κ > 0` the approximants satisfy `|H_{N,z}| ≥ κ / 2`
  eventually — the lower-bound clause of `lem:app-subset-gap` — and
  `F_{N,z} = C_N / H_{N,z} → C / H_z = F_z` uniformly there.

`lem:app-root-convergence` (packet polynomials, power sums, Newton's identities) and the
covering half of `lem:app-subset-gap` are not formalized here.

Sorry-free.
-/
import Mathlib
import Shields.Analysis.Calculus.TaylorCoeff

open Filter Topology Set

namespace EdreiClass

/-! ### The tail bound -/

/-- The parameter tail of `lem:app-product-convergence`: the linear terms of the factors
discarded at stage `N` are eventually below any `ε`, uniformly on `‖t‖ ≤ R`.

No summability hypothesis is needed in Lean, because `∑' k, u (k + N)` takes the junk value
`0` when `u` is not summable; the statement carries content exactly under the paper's
hypothesis that `α` and `β` are summable. -/
theorem eventually_paramTail_lt (a b : ℕ → ℝ) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ t : ℂ, ‖t‖ ≤ R →
      ((∑' i, |a (i + N)|) + ∑' j, |b (j + N)|) * ‖t‖ < ε := by
  have ha := tendsto_sum_nat_add fun i ↦ |a i|
  have hb := tendsto_sum_nat_add fun j ↦ |b j|
  have hmul : Tendsto
      (fun N ↦ ((∑' i, |a (i + N)|) + ∑' j, |b (j + N)|) * max R 0) atTop (𝓝 0) := by
    simpa using (ha.add hb).mul_const (max R 0)
  filter_upwards [hmul.eventually_lt_const hε] with N hN t ht
  have hT : 0 ≤ (∑' i, |a (i + N)|) + ∑' j, |b (j + N)| :=
    add_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _) (tsum_nonneg fun _ ↦ abs_nonneg _)
  refine lt_of_le_of_lt ?_ hN
  exact mul_le_mul_of_nonneg_left (le_trans ht (le_max_left _ _)) hT

/-! ### Generic uniform-convergence machinery -/

variable {ι κ : Type*}

/-- A constant family converges uniformly to its value. -/
theorem tendstoUniformlyOn_of_const {α : Type*} {φ : Filter ι} {S : Set α} (u : α → ℂ) :
    TendstoUniformlyOn (fun (_ : ι) x ↦ u x) u φ S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards with n x _
  simpa using hε

/-- Uniform convergence pulled back along the second projection. -/
theorem tendstoUniformlyOn_comp_snd {α : Type*} {φ : Filter ι} {S : Set α} {T : Set κ}
    {F : ι → α → ℂ} {f : α → ℂ} (h : TendstoUniformlyOn F f φ S) :
    TendstoUniformlyOn (fun n (p : κ × α) ↦ F n p.2) (fun p ↦ f p.2) φ (T ×ˢ S) := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with n hn p hp
  exact hn p.2 hp.2

/-- Products of uniformly convergent families with bounded limits converge uniformly. -/
theorem tendstoUniformlyOn_mul {α : Type*} {φ : Filter ι} {S : Set α}
    {F G : ι → α → ℂ} {f g : α → ℂ} {Mf Mg : ℝ}
    (hF : TendstoUniformlyOn F f φ S) (hG : TendstoUniformlyOn G g φ S)
    (hf : ∀ x ∈ S, ‖f x‖ ≤ Mf) (hg : ∀ x ∈ S, ‖g x‖ ≤ Mg) :
    TendstoUniformlyOn (fun n x ↦ F n x * G n x) (fun x ↦ f x * g x) φ S := by
  rw [Metric.tendstoUniformlyOn_iff] at hF hG ⊢
  intro ε hε
  have hA : (0:ℝ) < max Mf 0 + 1 := by positivity
  have hB : (0:ℝ) < max Mg 0 + 1 := by positivity
  have hδ₁ : 0 < min 1 (ε / (4 * (max Mg 0 + 1))) := lt_min one_pos (by positivity)
  have hδ₂ : 0 < ε / (4 * (max Mf 0 + 1)) := by positivity
  filter_upwards [hF _ hδ₁, hG _ hδ₂] with n hh1 hh2 x hx
  have h1 := hh1 x hx
  have h2 := hh2 x hx
  rw [dist_eq_norm] at h1 h2 ⊢
  have hfx : ‖f x‖ ≤ max Mf 0 := (hf x hx).trans (le_max_left _ _)
  have hgx : ‖g x‖ ≤ max Mg 0 + 1 := ((hg x hx).trans (le_max_left _ _)).trans (by linarith)
  have hFx : ‖F n x‖ ≤ max Mf 0 + 1 := by
    have hb : ‖F n x‖ - ‖f x‖ ≤ ‖F n x - f x‖ := norm_sub_norm_le _ _
    have hr : ‖F n x - f x‖ = ‖f x - F n x‖ := norm_sub_rev _ _
    have h1' : ‖f x - F n x‖ ≤ 1 := h1.le.trans (min_le_left _ _)
    linarith
  have e1 : ‖f x - F n x‖ ≤ ε / (4 * (max Mg 0 + 1)) := h1.le.trans (min_le_right _ _)
  have e2 : ‖g x - G n x‖ ≤ ε / (4 * (max Mf 0 + 1)) := h2.le
  have expand : f x * g x - F n x * G n x
      = (f x - F n x) * g x + F n x * (g x - G n x) := by ring
  rw [expand]
  have step : ‖(f x - F n x) * g x + F n x * (g x - G n x)‖
      ≤ ε / (4 * (max Mg 0 + 1)) * (max Mg 0 + 1)
        + (max Mf 0 + 1) * (ε / (4 * (max Mf 0 + 1))) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    gcongr
  refine step.trans_lt ?_
  have r1 : ε / (4 * (max Mg 0 + 1)) * (max Mg 0 + 1) = ε / 4 := by field_simp
  have r2 : (max Mf 0 + 1) * (ε / (4 * (max Mf 0 + 1))) = ε / 4 := by field_simp
  rw [r1, r2]
  linarith

/-- The affine pencil step of `lem:app-product-convergence`: with the spectral parameter
bounded, uniform convergence of the two factors gives uniform convergence of
`(1 - z) C + z A` with no bound on the limits required. -/
theorem tendstoUniformlyOn_affine {α : Type*} {φ : Filter ι} {S : Set α}
    {C A : ι → α → ℂ} {c a z : α → ℂ} {Mz : ℝ}
    (hC : TendstoUniformlyOn C c φ S) (hA : TendstoUniformlyOn A a φ S)
    (hz : ∀ x ∈ S, ‖z x‖ ≤ Mz) :
    TendstoUniformlyOn (fun n x ↦ (1 - z x) * C n x + z x * A n x)
      (fun x ↦ (1 - z x) * c x + z x * a x) φ S := by
  rw [Metric.tendstoUniformlyOn_iff] at hC hA ⊢
  intro ε hε
  have hB : (0:ℝ) < max Mz 0 + 1 := by positivity
  have hδ : 0 < ε / (4 * (max Mz 0 + 1)) := by positivity
  filter_upwards [hC _ hδ, hA _ hδ] with n hh1 hh2 x hx
  have h1 := hh1 x hx
  have h2 := hh2 x hx
  rw [dist_eq_norm] at h1 h2 ⊢
  have hzx : ‖z x‖ ≤ max Mz 0 := (hz x hx).trans (le_max_left _ _)
  have hz1 : ‖1 - z x‖ ≤ max Mz 0 + 1 := by
    refine (norm_sub_le _ _).trans ?_
    simpa [add_comm] using hzx
  have hz2 : ‖z x‖ ≤ max Mz 0 + 1 := by linarith
  have e1 : ‖c x - C n x‖ ≤ ε / (4 * (max Mz 0 + 1)) := h1.le
  have e2 : ‖a x - A n x‖ ≤ ε / (4 * (max Mz 0 + 1)) := h2.le
  have expand : (1 - z x) * c x + z x * a x - ((1 - z x) * C n x + z x * A n x)
      = (1 - z x) * (c x - C n x) + z x * (a x - A n x) := by ring
  rw [expand]
  have step : ‖(1 - z x) * (c x - C n x) + z x * (a x - A n x)‖
      ≤ (max Mz 0 + 1) * (ε / (4 * (max Mz 0 + 1)))
        + (max Mz 0 + 1) * (ε / (4 * (max Mz 0 + 1))) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    gcongr
  refine step.trans_lt ?_
  have r : (max Mz 0 + 1) * (ε / (4 * (max Mz 0 + 1))) = ε / 4 := by field_simp
  rw [r]
  linarith

/-- Lower-bound clause of `lem:app-subset-gap`: a positive lower bound for the limit passes
to half that bound for all sufficiently late members of the family. -/
theorem eventually_half_le_norm {α : Type*} {φ : Filter ι} {S : Set α}
    {F : ι → α → ℂ} {f : α → ℂ} (h : TendstoUniformlyOn F f φ S) {c : ℝ} (hc : 0 < c)
    (hf : ∀ x ∈ S, c ≤ ‖f x‖) : ∀ᶠ n in φ, ∀ x ∈ S, c / 2 ≤ ‖F n x‖ := by
  rw [Metric.tendstoUniformlyOn_iff] at h
  filter_upwards [h (c / 2) (by positivity)] with n hn x hx
  have hd := hn x hx
  rw [dist_eq_norm] at hd
  have h1 : ‖f x‖ - ‖F n x‖ ≤ ‖f x - F n x‖ := norm_sub_norm_le _ _
  have h2 := hf x hx
  linarith

/-- Quotients converge uniformly where the limit denominator is bounded away from zero and
the limit numerator is bounded.  This is the kernel clause of
`lem:app-product-convergence`. -/
theorem tendstoUniformlyOn_div {α : Type*} {φ : Filter ι} {S : Set α}
    {C H : ι → α → ℂ} {c h : α → ℂ} {κ Mc : ℝ}
    (hC : TendstoUniformlyOn C c φ S) (hH : TendstoUniformlyOn H h φ S)
    (hκ : 0 < κ) (hlow : ∀ x ∈ S, κ ≤ ‖h x‖) (hcb : ∀ x ∈ S, ‖c x‖ ≤ Mc) :
    TendstoUniformlyOn (fun n x ↦ C n x / H n x) (fun x ↦ c x / h x) φ S := by
  have hMc : 0 ≤ max Mc 0 := le_max_right _ _
  have hhalf := eventually_half_le_norm hH hκ hlow
  rw [Metric.tendstoUniformlyOn_iff] at hC hH ⊢
  intro ε hε
  have hd1 : 0 < ε * κ / 8 := by positivity
  have hd2 : 0 < ε * κ * κ / (8 * (max Mc 0 + 1)) := by positivity
  filter_upwards [hhalf, hC _ hd1, hH _ hd2] with n hn hh1 hh2 x hx
  have h1 := hh1 x hx
  have h2 := hh2 x hx
  have hHn : κ / 2 ≤ ‖H n x‖ := hn x hx
  have hHnpos : 0 < ‖H n x‖ := lt_of_lt_of_le (by positivity) hHn
  have hhpos : 0 < ‖h x‖ := lt_of_lt_of_le hκ (hlow x hx)
  have hHne : H n x ≠ 0 := by simpa [norm_pos_iff] using hHnpos
  have hhne : h x ≠ 0 := by simpa [norm_pos_iff] using hhpos
  rw [dist_eq_norm] at h1 h2 ⊢
  have expand : c x / h x - C n x / H n x
      = (c x - C n x) / H n x + c x * (H n x - h x) / (h x * H n x) := by
    field_simp
    ring
  rw [expand]
  have e1 : ‖c x - C n x‖ ≤ ε * κ / 8 := h1.le
  have e2 : ‖H n x - h x‖ ≤ ε * κ * κ / (8 * (max Mc 0 + 1)) := by
    rw [← norm_neg]
    simpa using h2.le
  have ecb : ‖c x‖ ≤ max Mc 0 + 1 :=
    ((hcb x hx).trans (le_max_left _ _)).trans (by linarith)
  have elow : κ ≤ ‖h x‖ := hlow x hx
  have hκ2 : (0:ℝ) < κ / 2 := by positivity
  have t1 : ‖(c x - C n x) / H n x‖ ≤ (ε * κ / 8) / (κ / 2) := by
    rw [norm_div]; gcongr
  have t2 : ‖c x * (H n x - h x) / (h x * H n x)‖
      ≤ (max Mc 0 + 1) * (ε * κ * κ / (8 * (max Mc 0 + 1))) / (κ * (κ / 2)) := by
    rw [norm_div, norm_mul, norm_mul]; gcongr
  refine lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add t1 t2)) ?_
  have r1 : (ε * κ / 8) / (κ / 2) = ε / 4 := by field_simp; ring
  have r2 : (max Mc 0 + 1) * (ε * κ * κ / (8 * (max Mc 0 + 1))) / (κ * (κ / 2)) = ε / 4 := by
    field_simp
    ring
  rw [r1, r2]
  linarith

/-! ### Complex-analytic upgrades -/

private theorem norm_le_of_mem_closedBall {R : ℝ} {t : ℂ}
    (ht : t ∈ Metric.closedBall (0 : ℂ) R) : ‖t‖ ≤ R := by simpa using ht

/-- An entire function is analytic at every point, hence `C^n` there. -/
theorem contDiffAt_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) (n : ℕ) (t : ℂ) :
    ContDiffAt ℂ n f t :=
  (hf.differentiableOn.analyticOnNhd isOpen_univ t (mem_univ t)).contDiffAt

/-- Uniform convergence on every closed disc centered at the origin is locally uniform
convergence on the plane. -/
theorem tendstoLocallyUniformly_of_closedBall {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (h : ∀ R : ℝ, TendstoUniformlyOn F f atTop (Metric.closedBall 0 R)) :
    TendstoLocallyUniformly F f atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  exact (h R).mono hR

/-- `eq:app-Cm-convergence`.  Cauchy's estimates upgrade locally uniform convergence of entire
functions to locally uniform convergence of every fixed derivative. -/
theorem tendstoLocallyUniformly_iteratedDeriv {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (h : TendstoLocallyUniformly F f atTop) (hF : ∀ n, Differentiable ℂ (F n)) (m : ℕ) :
    TendstoLocallyUniformly (fun n ↦ iteratedDeriv m (F n)) (iteratedDeriv m f) atTop := by
  induction m with
  | zero => simpa [iteratedDeriv_zero] using h
  | succ m ih =>
      rw [← tendstoLocallyUniformlyOn_univ] at ih ⊢
      have hdiff : ∀ᶠ n in atTop, DifferentiableOn ℂ (iteratedDeriv m (F n)) univ := by
        filter_upwards with n using (Shields.differentiable_iteratedDeriv (hF n) m).differentiableOn
      have hd := ih.deriv hdiff isOpen_univ
      simpa only [iteratedDeriv_succ, Function.comp_def] using hd

/-- The disc-by-disc form of `eq:app-Cm-convergence`. -/
theorem tendstoUniformlyOn_iteratedDeriv {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (h : TendstoLocallyUniformly F f atTop) (hF : ∀ n, Differentiable ℂ (F n)) (m : ℕ) (R : ℝ) :
    TendstoUniformlyOn (fun n ↦ iteratedDeriv m (F n)) (iteratedDeriv m f) atTop
      (Metric.closedBall 0 R) :=
  tendstoLocallyUniformly_iff_forall_isCompact.mp
    (tendstoLocallyUniformly_iteratedDeriv h hF m) _ (isCompact_closedBall _ _)

/-! ### Linear products -/

/-- The infinite product `∏' i, (1 + cᵢ t)`. -/
noncomputable def linTProd (c : ℕ → ℝ) (t : ℂ) : ℂ := ∏' i, (1 + (c i : ℂ) * t)

/-- The truncation of `linTProd` at its first `N` factors. -/
noncomputable def linTProdApprox (c : ℕ → ℝ) (N : ℕ) (t : ℂ) : ℂ :=
  ∏ i ∈ Finset.range N, (1 + (c i : ℂ) * t)

/-- Negating the parameters exhibits the `∏ (1 - αᵢ t)` form of `eq:app-approximants`. -/
theorem linTProdApprox_neg (c : ℕ → ℝ) (N : ℕ) (t : ℂ) :
    linTProdApprox (fun i ↦ -c i) N t = ∏ i ∈ Finset.range N, (1 - (c i : ℂ) * t) := by
  unfold linTProdApprox
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  push_cast
  ring

theorem differentiable_linTProdApprox (c : ℕ → ℝ) (N : ℕ) :
    Differentiable ℂ (linTProdApprox c N) := by
  induction N with
  | zero =>
      have hzero : linTProdApprox c 0 = fun _ : ℂ ↦ (1 : ℂ) := by
        funext t
        simp [linTProdApprox]
      rw [hzero]
      exact differentiable_const _
  | succ N ih =>
      have hstep : linTProdApprox c (N + 1)
          = fun t ↦ linTProdApprox c N t * (1 + (c N : ℂ) * t) := by
        funext t
        simp [linTProdApprox, Finset.prod_range_succ]
      rw [hstep]
      exact ih.mul ((differentiable_const _).add ((differentiable_const _).mul differentiable_id))

/-- The truncated products converge uniformly on every closed disc.  This is the infinite-product
half of `lem:app-product-convergence`. -/
theorem tendstoUniformlyOn_linTProdApprox {c : ℕ → ℝ} (hc : Summable fun i ↦ |c i|) (R : ℝ) :
    TendstoUniformlyOn (linTProdApprox c) (linTProd c) atTop (Metric.closedBall (0 : ℂ) R) := by
  have hu : Summable fun i ↦ |c i| * max R 0 := hc.mul_right _
  have hb : ∀ᶠ n in atTop, ∀ t ∈ Metric.closedBall (0 : ℂ) R,
      ‖(c n : ℂ) * t‖ ≤ |c n| * max R 0 := by
    filter_upwards with n t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have ht' : ‖t‖ ≤ max R 0 := (norm_le_of_mem_closedBall ht).trans (le_max_left _ _)
    gcongr
  have hcts : ∀ n : ℕ, ContinuousOn (fun t : ℂ ↦ (c n : ℂ) * t) (Metric.closedBall (0 : ℂ) R) :=
    fun n ↦ (continuous_const.mul continuous_id).continuousOn
  exact (Summable.hasProdUniformlyOn_nat_one_add (isCompact_closedBall _ _) hu hb
    hcts).tendstoUniformlyOn_finsetRange

theorem tendstoLocallyUniformly_linTProdApprox {c : ℕ → ℝ} (hc : Summable fun i ↦ |c i|) :
    TendstoLocallyUniformly (linTProdApprox c) (linTProd c) atTop :=
  tendstoLocallyUniformly_of_closedBall fun R ↦ tendstoUniformlyOn_linTProdApprox hc R

/-- The limit product is entire. -/
theorem differentiable_linTProd {c : ℕ → ℝ} (hc : Summable fun i ↦ |c i|) :
    Differentiable ℂ (linTProd c) := by
  rw [← differentiableOn_univ]
  refine TendstoLocallyUniformlyOn.differentiableOn (F := fun N ↦ linTProdApprox c N)
    (φ := atTop) ?_ ?_ isOpen_univ
  · rw [tendstoLocallyUniformlyOn_univ]
    exact tendstoLocallyUniformly_linTProdApprox hc
  · filter_upwards with N using (differentiable_linTProdApprox c N).differentiableOn

/-! ### The exponential factor -/

/-- `(1 + w x / N) ^ N → exp (w x)` uniformly on any set where `w` is bounded.  Mathlib carries
only the pointwise limit, so the uniform statement is proved here from the quadratic bound on
`log (1 + z) - z`. -/
theorem tendstoUniformlyOn_one_add_div_pow {α : Type*} {S : Set α} {w : α → ℂ} {M : ℝ}
    (hw : ∀ x ∈ S, ‖w x‖ ≤ M) :
    TendstoUniformlyOn (fun (N : ℕ) x ↦ (1 + w x / N) ^ N) (fun x ↦ Complex.exp (w x)) atTop S := by
  set M' : ℝ := max M 0 with hM'def
  have hM'0 : 0 ≤ M' := le_max_right _ _
  have hwM : ∀ x ∈ S, ‖w x‖ ≤ M' := fun x hx ↦ (hw x hx).trans (le_max_left _ _)
  have hbig : ∀ᶠ N : ℕ in atTop, (2 * M' + 1 : ℝ) ≤ N :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have hsmall : ∀ᶠ N : ℕ in atTop, ∀ x ∈ S, ‖w x / (N : ℂ)‖ ≤ 1 / 2 := by
    filter_upwards [hbig] with N hN x hx
    have hN0 : (0 : ℝ) < N := by linarith
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hN0]
    have hhalf : M' ≤ 1 / 2 * N := by linarith
    exact (hwM x hx).trans hhalf
  have hlog : TendstoUniformlyOn
      (fun (N : ℕ) x ↦ (N : ℂ) * Complex.log (1 + w x / N)) w atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hlim : Tendsto (fun N : ℕ ↦ M' ^ 2 / N) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    filter_upwards [hbig, hsmall, hlim.eventually_lt_const hε] with N hN hs hlt x hx
    have hN0 : (0 : ℝ) < N := by linarith
    have hNpos : 0 < N := by exact_mod_cast hN0
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
    have hz := hs x hx
    have hz1 : ‖w x / (N : ℂ)‖ < 1 := lt_of_le_of_lt hz (by norm_num)
    have hb2 : ‖Complex.log (1 + w x / N) - w x / N‖ ≤ ‖w x / (N : ℂ)‖ ^ 2 := by
      refine (Complex.norm_log_one_add_sub_self_le hz1).trans ?_
      have hinv : (1 - ‖w x / (N : ℂ)‖)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
      have hsq : (0 : ℝ) ≤ ‖w x / (N : ℂ)‖ ^ 2 := sq_nonneg _
      nlinarith
    have hcancel : (N : ℂ) * (w x / (N : ℂ)) = w x := by field_simp
    have hfac : (N : ℂ) * Complex.log (1 + w x / N) - w x
        = (N : ℂ) * (Complex.log (1 + w x / N) - w x / N) := by
      rw [mul_sub, hcancel]
    have hzb : ‖w x / (N : ℂ)‖ ≤ M' / N := by
      rw [norm_div, Complex.norm_natCast]
      have := hwM x hx
      gcongr
    have hdist : ‖(N : ℂ) * Complex.log (1 + w x / N) - w x‖ ≤ M' ^ 2 / N := by
      rw [hfac, norm_mul, Complex.norm_natCast]
      calc (N : ℝ) * ‖Complex.log (1 + w x / N) - w x / N‖
          ≤ (N : ℝ) * ‖w x / (N : ℂ)‖ ^ 2 := by gcongr
        _ ≤ (N : ℝ) * (M' / N) ^ 2 := by gcongr
        _ = M' ^ 2 / N := by field_simp
    rw [dist_eq_norm']
    exact lt_of_le_of_lt hdist hlt
  have hbdd : BddAbove ((fun x ↦ (w x).re) '' S) := by
    refine ⟨M', ?_⟩
    rintro y ⟨x, hx, rfl⟩
    exact (Complex.re_le_norm _).trans (hwM x hx)
  refine (hlog.comp_cexp hbdd).congr ?_
  filter_upwards [hsmall, hbig] with N hs hN x hx
  have hz := hs x hx
  have hne : 1 + w x / (N : ℂ) ≠ 0 := by
    intro hcontra
    have hval : w x / (N : ℂ) = -1 := by linear_combination hcontra
    rw [hval] at hz
    norm_num at hz
  simp only [Function.comp_apply]
  rw [Complex.exp_nat_mul, Complex.exp_log hne]

/-! ### The Edrei factors -/

/-- The numerator `A` of `eq:app-Hz`: `A(t) = exp (-γ t) ∏' i, (1 - αᵢ t)`. -/
noncomputable def edreiA (γ : ℝ) (α : ℕ → ℝ) (t : ℂ) : ℂ :=
  Complex.exp (-(γ : ℂ) * t) * linTProd (fun i ↦ -α i) t

/-- The polynomial approximant `A_N` of `eq:app-approximants`. -/
noncomputable def edreiAApprox (γ : ℝ) (α : ℕ → ℝ) (N : ℕ) (t : ℂ) : ℂ :=
  (1 - (γ : ℂ) * t / N) ^ N * linTProdApprox (fun i ↦ -α i) N t

/-- The denominator `C` of `eq:app-Hz`: `C(t) = ∏' j, (1 + βⱼ t)`. -/
noncomputable def edreiC (β : ℕ → ℝ) : ℂ → ℂ := linTProd β

/-- The polynomial approximant `C_N` of `eq:app-approximants`. -/
noncomputable def edreiCApprox (β : ℕ → ℝ) (N : ℕ) : ℂ → ℂ := linTProdApprox β N

/-- The pencil `H_z(t) = (1 - z) C(t) + z A(t)` of `eq:app-Hz`. -/
noncomputable def edreiH (γ : ℝ) (α β : ℕ → ℝ) (z t : ℂ) : ℂ :=
  (1 - z) * edreiC β t + z * edreiA γ α t

/-- The pencil `H_{N,z}` of `eq:app-HNz` built from the polynomial approximants. -/
noncomputable def edreiHApprox (γ : ℝ) (α β : ℕ → ℝ) (N : ℕ) (z t : ℂ) : ℂ :=
  (1 - z) * edreiCApprox β N t + z * edreiAApprox γ α N t

/-- The kernel `F_z = C / H_z`. -/
noncomputable def edreiF (γ : ℝ) (α β : ℕ → ℝ) (z t : ℂ) : ℂ :=
  edreiC β t / edreiH γ α β z t

/-- The kernel `F_{N,z} = C_N / H_{N,z}`. -/
noncomputable def edreiFApprox (γ : ℝ) (α β : ℕ → ℝ) (N : ℕ) (z t : ℂ) : ℂ :=
  edreiCApprox β N t / edreiHApprox γ α β N z t

/-- `A_N` in the displayed form of `eq:app-approximants`. -/
theorem edreiAApprox_eq (γ : ℝ) (α : ℕ → ℝ) (N : ℕ) (t : ℂ) :
    edreiAApprox γ α N t
      = (1 - (γ : ℂ) * t / N) ^ N * ∏ i ∈ Finset.range N, (1 - (α i : ℂ) * t) := by
  rw [edreiAApprox, linTProdApprox_neg]

theorem summable_neg_abs {α : ℕ → ℝ} (hα : Summable fun i ↦ |α i|) :
    Summable fun i ↦ |(fun i ↦ -α i) i| := by simpa using hα

/-- The exponential factor of `eq:app-approximants` converges uniformly on every closed disc. -/
theorem tendstoUniformlyOn_expFactor (γ R : ℝ) :
    TendstoUniformlyOn (fun (N : ℕ) (t : ℂ) ↦ (1 - (γ : ℂ) * t / N) ^ N)
      (fun t ↦ Complex.exp (-(γ : ℂ) * t)) atTop (Metric.closedBall (0 : ℂ) R) := by
  have hw : ∀ t ∈ Metric.closedBall (0 : ℂ) R, ‖-(γ : ℂ) * t‖ ≤ |γ| * max R 0 := by
    intro t ht
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have ht' : ‖t‖ ≤ max R 0 := (norm_le_of_mem_closedBall ht).trans (le_max_left _ _)
    gcongr
  refine (tendstoUniformlyOn_one_add_div_pow hw).congr ?_
  filter_upwards with N t _
  ring

theorem differentiable_edreiAApprox (γ : ℝ) (α : ℕ → ℝ) (N : ℕ) :
    Differentiable ℂ (edreiAApprox γ α N) := by
  unfold edreiAApprox
  refine Differentiable.mul ?_ (differentiable_linTProdApprox _ N)
  exact (((differentiable_const _).sub
    (((differentiable_const _).mul differentiable_id).div_const _)).pow N)

theorem differentiable_edreiCApprox (β : ℕ → ℝ) (N : ℕ) :
    Differentiable ℂ (edreiCApprox β N) := differentiable_linTProdApprox β N

theorem differentiable_edreiA {α : ℕ → ℝ} (hα : Summable fun i ↦ |α i|) (γ : ℝ) :
    Differentiable ℂ (edreiA γ α) := by
  unfold edreiA
  exact (Complex.differentiable_exp.comp
    ((differentiable_const _).mul differentiable_id)).mul
    (differentiable_linTProd (summable_neg_abs hα))

theorem differentiable_edreiC {β : ℕ → ℝ} (hβ : Summable fun j ↦ |β j|) :
    Differentiable ℂ (edreiC β) := differentiable_linTProd hβ

/-- `C_N → C` uniformly on every closed disc. -/
theorem tendstoUniformlyOn_edreiCApprox {β : ℕ → ℝ} (hβ : Summable fun j ↦ |β j|) (R : ℝ) :
    TendstoUniformlyOn (edreiCApprox β) (edreiC β) atTop (Metric.closedBall (0 : ℂ) R) :=
  tendstoUniformlyOn_linTProdApprox hβ R

/-- `A_N → A` uniformly on every closed disc.  This is `lem:app-product-convergence` for the
numerator: the exponential factor and the truncated product converge separately, and both limits
are bounded on the disc. -/
theorem tendstoUniformlyOn_edreiAApprox {α : ℕ → ℝ} (hα : Summable fun i ↦ |α i|) (γ : ℝ)
    (R : ℝ) :
    TendstoUniformlyOn (edreiAApprox γ α) (edreiA γ α) atTop (Metric.closedBall (0 : ℂ) R) := by
  have hsum := summable_neg_abs hα
  obtain ⟨Mp, hMp⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    ((differentiable_linTProd hsum).continuous.continuousOn)
  have hexpb : ∀ t ∈ Metric.closedBall (0 : ℂ) R,
      ‖Complex.exp (-(γ : ℂ) * t)‖ ≤ Real.exp (|γ| * max R 0) := by
    intro t ht
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have ht' : ‖t‖ ≤ max R 0 := (norm_le_of_mem_closedBall ht).trans (le_max_left _ _)
    gcongr
  have key : TendstoUniformlyOn
      (fun (N : ℕ) (t : ℂ) ↦ (1 - (γ : ℂ) * t / N) ^ N * linTProdApprox (fun i ↦ -α i) N t)
      (fun t ↦ Complex.exp (-(γ : ℂ) * t) * linTProd (fun i ↦ -α i) t) atTop
      (Metric.closedBall (0 : ℂ) R) :=
    tendstoUniformlyOn_mul (tendstoUniformlyOn_expFactor γ R)
      (tendstoUniformlyOn_linTProdApprox hsum R) hexpb hMp
  exact key

/-! ### The pencil and its derivatives -/

/-- `H_{N,z} → H_z` uniformly in `z` and `t` jointly, on `K ×ˢ closedBall 0 R` for any set `K` of
spectral parameters of bounded modulus. -/
theorem tendstoUniformlyOn_edreiHApprox {α β : ℕ → ℝ} (hα : Summable fun i ↦ |α i|)
    (hβ : Summable fun j ↦ |β j|) (γ : ℝ) {K : Set ℂ} {Mz : ℝ} (hK : ∀ z ∈ K, ‖z‖ ≤ Mz)
    (R : ℝ) :
    TendstoUniformlyOn (fun (N : ℕ) (p : ℂ × ℂ) ↦ edreiHApprox γ α β N p.1 p.2)
      (fun p ↦ edreiH γ α β p.1 p.2) atTop (K ×ˢ Metric.closedBall (0 : ℂ) R) := by
  have hC := tendstoUniformlyOn_comp_snd (T := K) (tendstoUniformlyOn_edreiCApprox hβ R)
  have hA := tendstoUniformlyOn_comp_snd (T := K) (tendstoUniformlyOn_edreiAApprox hα γ R)
  have hz : ∀ p ∈ K ×ˢ Metric.closedBall (0 : ℂ) R, ‖(p : ℂ × ℂ).1‖ ≤ Mz :=
    fun p hp ↦ hK p.1 hp.1
  exact tendstoUniformlyOn_affine hC hA hz

/-- The pencil is affine in `z`, so its `t`-derivatives split. -/
theorem iteratedDeriv_edreiHApprox (γ : ℝ) (α β : ℕ → ℝ) (N : ℕ) (z t : ℂ) (m : ℕ) :
    iteratedDeriv m (edreiHApprox γ α β N z) t
      = (1 - z) * iteratedDeriv m (edreiCApprox β N) t
        + z * iteratedDeriv m (edreiAApprox γ α N) t := by
  have h1 : ContDiffAt ℂ m (fun t ↦ (1 - z) * edreiCApprox β N t) t :=
    contDiffAt_of_differentiable ((differentiable_const _).mul
      (differentiable_edreiCApprox β N)) m t
  have h2 : ContDiffAt ℂ m (fun t ↦ z * edreiAApprox γ α N t) t :=
    contDiffAt_of_differentiable ((differentiable_const _).mul
      (differentiable_edreiAApprox γ α N)) m t
  unfold edreiHApprox
  rw [iteratedDeriv_fun_add h1 h2, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]

theorem iteratedDeriv_edreiH {α β : ℕ → ℝ} (hα : Summable fun i ↦ |α i|)
    (hβ : Summable fun j ↦ |β j|) (γ : ℝ) (z t : ℂ) (m : ℕ) :
    iteratedDeriv m (edreiH γ α β z) t
      = (1 - z) * iteratedDeriv m (edreiC β) t + z * iteratedDeriv m (edreiA γ α) t := by
  have h1 : ContDiffAt ℂ m (fun t ↦ (1 - z) * edreiC β t) t :=
    contDiffAt_of_differentiable ((differentiable_const _).mul (differentiable_edreiC hβ)) m t
  have h2 : ContDiffAt ℂ m (fun t ↦ z * edreiA γ α t) t :=
    contDiffAt_of_differentiable ((differentiable_const _).mul (differentiable_edreiA hα γ)) m t
  unfold edreiH
  rw [iteratedDeriv_fun_add h1 h2, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]

/-- `eq:app-Cm-convergence` for the pencil: for every `m`, every bounded set `K` of spectral
parameters and every radius `R`, the `m`-th `t`-derivative of `H_{N,z}` converges to that of `H_z`
uniformly in `z` and `t` jointly. -/
theorem tendstoUniformlyOn_iteratedDeriv_edreiHApprox {α β : ℕ → ℝ}
    (hα : Summable fun i ↦ |α i|) (hβ : Summable fun j ↦ |β j|) (γ : ℝ) {K : Set ℂ} {Mz : ℝ}
    (hK : ∀ z ∈ K, ‖z‖ ≤ Mz) (R : ℝ) (m : ℕ) :
    TendstoUniformlyOn
      (fun (N : ℕ) (p : ℂ × ℂ) ↦ iteratedDeriv m (edreiHApprox γ α β N p.1) p.2)
      (fun p ↦ iteratedDeriv m (edreiH γ α β p.1) p.2) atTop
      (K ×ˢ Metric.closedBall (0 : ℂ) R) := by
  have hCd : TendstoUniformlyOn (fun N ↦ iteratedDeriv m (edreiCApprox β N))
      (iteratedDeriv m (edreiC β)) atTop (Metric.closedBall 0 R) :=
    tendstoUniformlyOn_iteratedDeriv
      (tendstoLocallyUniformly_of_closedBall fun R' ↦ tendstoUniformlyOn_edreiCApprox hβ R')
      (differentiable_edreiCApprox β) m R
  have hAd : TendstoUniformlyOn (fun N ↦ iteratedDeriv m (edreiAApprox γ α N))
      (iteratedDeriv m (edreiA γ α)) atTop (Metric.closedBall 0 R) :=
    tendstoUniformlyOn_iteratedDeriv
      (tendstoLocallyUniformly_of_closedBall fun R' ↦ tendstoUniformlyOn_edreiAApprox hα γ R')
      (differentiable_edreiAApprox γ α) m R
  have hz : ∀ p ∈ K ×ˢ Metric.closedBall (0 : ℂ) R, ‖(p : ℂ × ℂ).1‖ ≤ Mz :=
    fun p hp ↦ hK p.1 hp.1
  have key := tendstoUniformlyOn_affine (tendstoUniformlyOn_comp_snd (T := K) hCd)
    (tendstoUniformlyOn_comp_snd (T := K) hAd) hz
  refine (key.congr ?_).congr_right ?_
  · filter_upwards with N p _
    exact (iteratedDeriv_edreiHApprox γ α β N p.1 p.2 m).symm
  · intro p _
    exact (iteratedDeriv_edreiH hα hβ γ p.1 p.2 m).symm

/-! ### The kernel -/

/-- Lower-bound clause of `lem:app-subset-gap`: where the pencil satisfies `|H_z| ≥ κ`, the
approximants satisfy `|H_{N,z}| ≥ κ / 2` for all large `N`. -/
theorem eventually_half_le_norm_edreiHApprox {α β : ℕ → ℝ} (hα : Summable fun i ↦ |α i|)
    (hβ : Summable fun j ↦ |β j|) (γ : ℝ) {K : Set ℂ} {Mz : ℝ} (hK : ∀ z ∈ K, ‖z‖ ≤ Mz)
    (R : ℝ) {κ : ℝ} (hκ : 0 < κ)
    (hlow : ∀ p ∈ K ×ˢ Metric.closedBall (0 : ℂ) R, κ ≤ ‖edreiH γ α β p.1 p.2‖) :
    ∀ᶠ N in atTop, ∀ p ∈ K ×ˢ Metric.closedBall (0 : ℂ) R,
      κ / 2 ≤ ‖edreiHApprox γ α β N p.1 p.2‖ :=
  eventually_half_le_norm (tendstoUniformlyOn_edreiHApprox hα hβ γ hK R) hκ hlow

/-- `F_{N,z} → F_z` uniformly on any region where the limit pencil is bounded away from zero. -/
theorem tendstoUniformlyOn_edreiFApprox {α β : ℕ → ℝ} (hα : Summable fun i ↦ |α i|)
    (hβ : Summable fun j ↦ |β j|) (γ : ℝ) {K : Set ℂ} {Mz : ℝ} (hK : ∀ z ∈ K, ‖z‖ ≤ Mz)
    (R : ℝ) {κ : ℝ} (hκ : 0 < κ)
    (hlow : ∀ p ∈ K ×ˢ Metric.closedBall (0 : ℂ) R, κ ≤ ‖edreiH γ α β p.1 p.2‖) :
    TendstoUniformlyOn (fun (N : ℕ) (p : ℂ × ℂ) ↦ edreiFApprox γ α β N p.1 p.2)
      (fun p ↦ edreiF γ α β p.1 p.2) atTop (K ×ˢ Metric.closedBall (0 : ℂ) R) := by
  obtain ⟨Mc, hMc⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    ((differentiable_edreiC hβ).continuous.continuousOn)
  have hCs := tendstoUniformlyOn_comp_snd (T := K) (tendstoUniformlyOn_edreiCApprox hβ R)
  have hcb : ∀ p ∈ K ×ˢ Metric.closedBall (0 : ℂ) R, ‖edreiC β (p : ℂ × ℂ).2‖ ≤ Mc :=
    fun p hp ↦ hMc p.2 hp.2
  exact tendstoUniformlyOn_div hCs (tendstoUniformlyOn_edreiHApprox hα hβ γ hK R) hκ hlow hcb

end EdreiClass
