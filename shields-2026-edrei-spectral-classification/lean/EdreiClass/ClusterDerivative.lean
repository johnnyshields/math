import EdreiClass.ClusterRelative

/-!
# `eq:app-cluster-derivative`: the derivative of the relative error

Formalizes `shields-2026-edrei-spectral-classification.tex`, Appendix A «Uniform meromorphic
Andréief and residue estimates» (`thm:app-cluster`, `eq:app-cluster-final`,
`eq:app-cluster-derivative`).

`ClusterRelative.cluster_relative_error_uniform` proves `eq:app-cluster-final`: one `q` and one
constant for a whole compact parameter set.  The derivative clause `eq:app-cluster-derivative`
follows from it by the route `thm:app-cluster`'s proof takes, and by no further analysis —
`E_{n,k}` is holomorphic on the open set carrying the estimate and bounded there by `Cq^n`, so
Cauchy's estimate on discs of a fixed radius bounds its derivative by `Cq^n/r` at every point
of the compact.  The radius is the paper's `dist(K,∂Ω')/2`, produced here by
`IsCompact.exists_cthickening_subset_open`.

Two things the passage needs that the existential form of `eq:app-cluster-final` does not
supply, and that are built here.

* **`E_{n,k}` has to be a function, not an existential.**  `cluster_relative_error_uniform`
  produces, for each `n` and each parameter, *some* `w` with `𝒟 = 𝒜ℜ^{-n}(1+w)`; a derivative
  needs one function of the parameter.  `clusterError` is that function, written
  `𝒟_{n,k}·𝒜_k^{-1}·ℜ_k^{n} - 1` with the *positive* power, so that it is holomorphic wherever
  `𝒜_k` is nonvanishing without any hypothesis on `ℜ_k`.  `clusterError_eq_of_factor` shows the
  existential `w` was this function all along, so nothing is lost in the passage.
* **The enlargement is load-bearing.**  Cauchy's estimate at a point of `K` reads the function
  on a circle around it, so the bound has to hold on a neighborhood of `K` and not only on `K`.
  The hypotheses are therefore stated on an open `Ω ⊇ K`, and the intermediate compact the
  amplitude bound is read on is `cthickening r K`, which is what makes one radius serve every
  point of `K` at once.

The constant grows by `1/r`, which the paper absorbs into `C_K`: the theorems below return a
single `C` bounding both `‖E_{n,k}‖` and `‖∂_z E_{n,k}‖` on `K`, with the same `q`, exactly as
`eq:app-cluster-final` and `eq:app-cluster-derivative` are stated.

`scripts/verify_lean_cluster_derivative.py` checks Cauchy's estimate and its sharpness, that the
error function is the existential the uniform estimate produces, the geometric decay of both
clauses in `n`, and the failure of the derivative bound when the estimate is known on `K` alone.

Sorry-free.
-/

open scoped Real BigOperators
open Set Filter Topology

namespace EdreiClass.ClusterDerivative

/-! ## Cauchy's estimate on discs of a fixed radius -/

/-- A single radius thickens a compact set inside an open one.  This is the
`dist(K,∂Ω')/2` of `thm:app-cluster`'s proof, and the point of taking it uniform is that one
disc radius then serves every point of `K`. -/
theorem exists_radius_cthickening_subset {K Ω : Set ℂ} (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hKΩ : K ⊆ Ω) :
    ∃ r : ℝ, 0 < r ∧ Metric.cthickening r K ⊆ Ω :=
  hK.exists_cthickening_subset_open hΩ hKΩ

/-- **Cauchy's estimate at one point.**  A function holomorphic on an open set and bounded by
`M` on a circle of radius `r` about a point whose closed disc lies in that set has derivative at
most `M/r` there. -/
theorem norm_deriv_le_of_ball {Ω : Set ℂ} {f : ℂ → ℂ} {M r : ℝ} {z : ℂ}
    (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) (hr : 0 < r)
    (hsub : Metric.closedBall z r ⊆ Ω)
    (hM : ∀ w ∈ Metric.sphere z r, ‖f w‖ ≤ M) :
    ‖deriv f z‖ ≤ M / r := by
  rw [← Complex.cderiv_eq_deriv hΩ hf hr hsub]
  exact Complex.norm_cderiv_le hr hM

/-- **Cauchy's estimate, uniform over a compact.**  The bound is read on `cthickening r K`,
which is where the circles about the points of `K` live. -/
theorem norm_deriv_le_of_cthickening {K Ω : Set ℂ} {f : ℂ → ℂ} {M r : ℝ}
    (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) (hr : 0 < r)
    (hsub : Metric.cthickening r K ⊆ Ω)
    (hM : ∀ w ∈ Metric.cthickening r K, ‖f w‖ ≤ M)
    {z : ℂ} (hz : z ∈ K) :
    ‖deriv f z‖ ≤ M / r := by
  have hball : Metric.closedBall z r ⊆ Metric.cthickening r K :=
    Metric.closedBall_subset_cthickening hz r
  exact norm_deriv_le_of_ball hΩ hf hr (hball.trans hsub)
    fun w hw => hM w (hball (Metric.sphere_subset_closedBall hw))

/-! ## The relative error of `eq:app-cluster-final`, as a function -/

/-- The relative error `E_{n,k}` of `eq:app-cluster-final`: `𝒟_{n,k}/(𝒜_k ℜ_k^{-n}) - 1`,
written with the positive power `ℜ_k^{n}` so that holomorphy needs no hypothesis on the
selected product. -/
noncomputable def clusterError {k : ℕ} (D : ℕ → ℂ → ℂ) (A : ℂ → ℂ) (ζ : ℂ → Fin k → ℂ)
    (n : ℕ) (z : ℂ) : ℂ :=
  D n z * (A z)⁻¹ * (∏ ν, ζ z ν) ^ n - 1

/-- `clusterError` is an error of `eq:app-cluster-final`: the factorization holds with it. -/
theorem clusterError_spec {k : ℕ} (D : ℕ → ℂ → ℂ) (A : ℂ → ℂ) (ζ : ℂ → Fin k → ℂ)
    (n : ℕ) {z : ℂ} (hA : A z ≠ 0) (hP : (∏ ν, ζ z ν) ≠ 0) :
    D n z = A z * (∏ ν, ζ z ν) ^ (-(n : ℤ)) * (1 + clusterError D A ζ n z) := by
  have hzp : (∏ ν, ζ z ν) ^ (-(n : ℤ)) = ((∏ ν, ζ z ν) ^ n)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  have hPn : (∏ ν, ζ z ν) ^ n ≠ 0 := pow_ne_zero n hP
  have hkey : (1 : ℂ) + (D n z * (A z)⁻¹ * (∏ ν, ζ z ν) ^ n - 1)
      = D n z * (A z)⁻¹ * (∏ ν, ζ z ν) ^ n := by ring
  rw [clusterError, hzp, hkey]
  field_simp

/-- **It is the only one.**  The `w` the existential of `cluster_relative_error_uniform`
produces is `clusterError`, so the uniform bound on that `w` is a bound on this function and
the passage to a derivative loses nothing. -/
theorem clusterError_eq_of_factor {k : ℕ} {D : ℕ → ℂ → ℂ} {A : ℂ → ℂ} {ζ : ℂ → Fin k → ℂ}
    {n : ℕ} {z w : ℂ} (hA : A z ≠ 0) (hP : (∏ ν, ζ z ν) ≠ 0)
    (h : D n z = A z * (∏ ν, ζ z ν) ^ (-(n : ℤ)) * (1 + w)) :
    clusterError D A ζ n z = w := by
  have hne : A z * (∏ ν, ζ z ν) ^ (-(n : ℤ)) ≠ 0 := mul_ne_zero hA (zpow_ne_zero _ hP)
  have hcancel := mul_left_cancel₀ hne
    (((clusterError_spec D A ζ n hA hP).symm.trans h))
  exact add_left_cancel hcancel

/-- `E_{n,k}` is holomorphic where `𝒟_{n,k}`, `𝒜_k` and the selected roots are, and `𝒜_k` does
not vanish. -/
theorem differentiableOn_clusterError {k : ℕ} {D : ℕ → ℂ → ℂ} {A : ℂ → ℂ} {ζ : ℂ → Fin k → ℂ}
    {Ω : Set ℂ} (n : ℕ) (hD : DifferentiableOn ℂ (D n) Ω) (hA : DifferentiableOn ℂ A Ω)
    (hζ : ∀ ν, DifferentiableOn ℂ (fun z => ζ z ν) Ω) (hAnz : ∀ z ∈ Ω, A z ≠ 0) :
    DifferentiableOn ℂ (clusterError D A ζ n) Ω := by
  have hinv : DifferentiableOn ℂ (fun z => (A z)⁻¹) Ω := hA.fun_inv hAnz
  have hprod : DifferentiableOn ℂ (fun z => ∏ ν, ζ z ν) Ω :=
    DifferentiableOn.fun_finsetProd fun ν _ => hζ ν
  exact ((hD.mul hinv).mul (hprod.fun_pow n)).sub_const 1

/-! ## `eq:app-cluster-derivative` -/

/-- **`eq:app-cluster-derivative` from `eq:app-cluster-final`.**  Given the relative estimate on
an open `Ω` and a compact `K ⊆ Ω`, the derivative of the error obeys the same geometric bound on
`K`, with the same `q` and one constant covering both clauses.

The estimate has to be known on a neighborhood of `K`: Cauchy's estimate at a point reads the
function on a circle about it, and a bound on `K` alone says nothing there. -/
theorem exists_const_norm_deriv_clusterError_le {K Ω : Set ℂ} {k : ℕ}
    {D : ℕ → ℂ → ℂ} {A : ℂ → ℂ} {ζ : ℂ → Fin k → ℂ} {C q : ℝ}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hq : 0 ≤ q)
    (hD : ∀ n, DifferentiableOn ℂ (D n) Ω) (hA : DifferentiableOn ℂ A Ω)
    (hζ : ∀ ν, DifferentiableOn ℂ (fun z => ζ z ν) Ω) (hAnz : ∀ z ∈ Ω, A z ≠ 0)
    (hbd : ∀ n, ∀ w ∈ Ω, ‖clusterError D A ζ n w‖ ≤ C * q ^ n) :
    ∃ C' : ℝ, C ≤ C' ∧ ∀ n : ℕ,
      (∀ z ∈ K, ‖clusterError D A ζ n z‖ ≤ C' * q ^ n) ∧
      (∀ z ∈ K, ‖deriv (clusterError D A ζ n) z‖ ≤ C' * q ^ n) := by
  obtain ⟨r, hr, hsub⟩ := exists_radius_cthickening_subset hK hΩ hKΩ
  refine ⟨max C (C / r), le_max_left _ _, fun n => ⟨fun z hz => ?_, fun z hz => ?_⟩⟩
  · exact (hbd n z (hKΩ hz)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hq n))
  · have hcauchy : ‖deriv (clusterError D A ζ n) z‖ ≤ C * q ^ n / r :=
      norm_deriv_le_of_cthickening hΩ
        (differentiableOn_clusterError n (hD n) hA hζ hAnz) hr hsub
        (fun w hw => hbd n w (hsub hw)) hz
    refine hcauchy.trans ?_
    rw [div_eq_mul_inv, mul_assoc, mul_comm ((q : ℝ) ^ n) r⁻¹, ← mul_assoc, ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hq n)

/-- **`eq:app-cluster-final` and `eq:app-cluster-derivative` together, from the extraction
identity.**  The hypotheses are those of `ClusterRelative.cluster_relative_error_uniform` read
on an open set rather than a compact one, plus holomorphy; the conclusion is both clauses of
`thm:app-cluster` with one constant and one `q`.

The intermediate compact the amplitude lower bound is read on is `cthickening r K`, so the
`q_K` of `eq:app-cluster-final` and the `C_K` of both clauses come from the same place. -/
theorem exists_const_cluster_final_and_derivative {K Ω : Set ℂ} {k : ℕ}
    {D : ℕ → ℂ → ℂ} {A : ℂ → ℂ} {ζ : ℂ → Fin k → ℂ} {err : ℕ → ℂ → ℂ} {Mb q : ℝ}
    (hK : IsCompact K) (hKne : K.Nonempty) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hq : 0 ≤ q)
    (hD : ∀ n, DifferentiableOn ℂ (D n) Ω) (hA : DifferentiableOn ℂ A Ω)
    (hζ : ∀ ν, DifferentiableOn ℂ (fun z => ζ z ν) Ω)
    (hAnz : ∀ z ∈ Ω, A z ≠ 0) (hζ0 : ∀ z ∈ Ω, ∀ ν, ζ z ν ≠ 0)
    (hdec : ∀ n, ∀ z ∈ Ω, D n z = A z * (∏ ν, ζ z ν) ^ (-(n : ℤ)) + err n z)
    (herr : ∀ n, ∀ z ∈ Ω, ‖err n z‖ ≤ Mb * q ^ n / ‖∏ ν, ζ z ν‖ ^ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (∀ z ∈ K, D n z = A z * (∏ ν, ζ z ν) ^ (-(n : ℤ))
        * (1 + clusterError D A ζ n z)) ∧
      (∀ z ∈ K, ‖clusterError D A ζ n z‖ ≤ C * q ^ n) ∧
      (∀ z ∈ K, ‖deriv (clusterError D A ζ n) z‖ ≤ C * q ^ n) := by
  obtain ⟨r, hr, hsub⟩ := exists_radius_cthickening_subset hK hΩ hKΩ
  set K₁ : Set ℂ := Metric.cthickening r K with hK₁def
  have hK₁ : IsCompact K₁ := hK.cthickening
  have hKK₁ : K ⊆ K₁ := Metric.self_subset_cthickening K
  have hK₁ne : K₁.Nonempty := hKne.mono hKK₁
  have hK₁Ω : K₁ ⊆ Ω := hsub
  -- the uniform relative estimate on the thickened compact
  obtain ⟨c, hc, hunif⟩ := cluster_relative_error_uniform hK₁ hK₁ne hq
    ((hA.continuousOn).mono hK₁Ω) (fun z hz => hAnz z (hK₁Ω hz))
    (fun z hz => hζ0 z (hK₁Ω hz))
    (fun n z hz => hdec n z (hK₁Ω hz)) fun n z hz => herr n z (hK₁Ω hz)
  -- read it as a bound on the error function itself
  have hbd : ∀ n : ℕ, ∀ w ∈ K₁, ‖clusterError D A ζ n w‖ ≤ Mb / c * q ^ n := by
    intro n w hw
    obtain ⟨v, hv1, hv2⟩ := hunif n w hw
    have hP : (∏ ν, ζ w ν) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun ν _ => hζ0 w (hK₁Ω hw) ν
    rw [clusterError_eq_of_factor (hAnz w (hK₁Ω hw)) hP hv1]
    exact hv2
  refine ⟨max 1 (max (Mb / c) (Mb / c / r)), lt_of_lt_of_le one_pos (le_max_left _ _),
    fun n => ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩⟩
  · have hP : (∏ ν, ζ z ν) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun ν _ => hζ0 z (hKΩ hz) ν
    exact clusterError_spec D A ζ n (hAnz z (hKΩ hz)) hP
  · exact (hbd n z (hKK₁ hz)).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        (pow_nonneg hq n))
  · have hcauchy : ‖deriv (clusterError D A ζ n) z‖ ≤ Mb / c * q ^ n / r :=
      norm_deriv_le_of_cthickening hΩ
        (differentiableOn_clusterError n (hD n) hA hζ hAnz) hr hsub (hbd n) hz
    refine hcauchy.trans ?_
    rw [div_eq_mul_inv, mul_assoc, mul_comm ((q : ℝ) ^ n) r⁻¹, ← mul_assoc, ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      (pow_nonneg hq n)

/-- The hypothesis bundle is satisfiable with a nonvanishing amplitude, a genuine geometric
rate and a **nonzero** derivative at every `n`, so the derivative clause is not vacuously true.
The witness has `E_{n,k}(z) = 2^{-n-1}z`, whose derivative is `2^{-n-1}` — decaying at the rate
`q^n` the theorem asserts and vanishing at no `n`. -/
theorem exists_const_cluster_final_and_derivative_nonvacuous :
    ∃ (K Ω : Set ℂ) (D : ℕ → ℂ → ℂ) (A : ℂ → ℂ) (ζ : ℂ → Fin 1 → ℂ) (err : ℕ → ℂ → ℂ)
      (Mb q : ℝ), IsCompact K ∧ K.Nonempty ∧ IsOpen Ω ∧ K ⊆ Ω ∧ 0 < q ∧ q < 1 ∧
      (∀ n, DifferentiableOn ℂ (D n) Ω) ∧ DifferentiableOn ℂ A Ω ∧
      (∀ ν, DifferentiableOn ℂ (fun z => ζ z ν) Ω) ∧ (∀ z ∈ Ω, A z ≠ 0) ∧
      (∀ z ∈ Ω, ∀ ν, ζ z ν ≠ 0) ∧
      (∀ n, ∀ z ∈ Ω, D n z = A z * (∏ ν, ζ z ν) ^ (-(n : ℤ)) + err n z) ∧
      (∀ n, ∀ z ∈ Ω, ‖err n z‖ ≤ Mb * q ^ n / ‖∏ ν, ζ z ν‖ ^ n) ∧
      (∀ n : ℕ, deriv (clusterError D A ζ n) 0 ≠ 0) := by
  classical
  set D : ℕ → ℂ → ℂ := fun n z => 1 + (1 / 2 : ℂ) ^ n * z / 2 with hDdef
  set A : ℂ → ℂ := fun _ => 1 with hAdef
  set ζ : ℂ → Fin 1 → ℂ := fun _ _ => 1 with hζdef
  set err : ℕ → ℂ → ℂ := fun n z => (1 / 2 : ℂ) ^ n * z / 2 with herrdef
  have hprod : ∀ z : ℂ, (∏ _ν : Fin 1, (1 : ℂ)) = 1 := fun _ => by simp
  have hE : ∀ n : ℕ, clusterError D A ζ n = fun z : ℂ => ((1 / 2 : ℂ) ^ n / 2) * z := by
    intro n
    funext z
    rw [clusterError, hDdef, hAdef, hζdef]
    simp
    ring
  refine ⟨Metric.closedBall 0 1, Metric.ball 0 2, D, A, ζ, err, 1, 1 / 2,
    isCompact_closedBall 0 1, ⟨0, Metric.mem_closedBall_self zero_le_one⟩,
    Metric.isOpen_ball, Metric.closedBall_subset_ball (by norm_num),
    by norm_num, by norm_num,
    fun n => by rw [hDdef]; fun_prop, by rw [hAdef]; fun_prop,
    fun ν => by rw [hζdef]; fun_prop,
    fun z _ => one_ne_zero, fun z _ ν => one_ne_zero, fun n z _ => ?_, fun n z hz => ?_,
    fun n => ?_⟩
  · rw [hDdef, hAdef, hζdef, herrdef]
    simp
  · have hz2 : ‖z‖ < 2 := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hz
    have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    rw [herrdef, hζdef]
    have hnorm : ‖(1 / 2 : ℂ) ^ n * z / 2‖ = (1 / 2 : ℝ) ^ n * ‖z‖ / 2 := by
      simp [norm_pow]
    rw [hnorm]
    have hrhs : (1 : ℝ) * (1 / 2 : ℝ) ^ n / ‖∏ _ν : Fin 1, (1 : ℂ)‖ ^ n = (1 / 2 : ℝ) ^ n := by
      simp
    rw [hrhs]
    calc (1 / 2 : ℝ) ^ n * ‖z‖ / 2 = (1 / 2 : ℝ) ^ n * (‖z‖ / 2) := by ring
      _ ≤ (1 / 2 : ℝ) ^ n * 1 := mul_le_mul_of_nonneg_left (by linarith) hp.le
      _ = (1 / 2 : ℝ) ^ n := mul_one _
  · rw [hE n]
    have hd : deriv (fun z : ℂ => ((1 / 2 : ℂ) ^ n / 2) * z) 0 = (1 / 2 : ℂ) ^ n / 2 := by
      simp
    rw [hd]
    exact div_ne_zero (pow_ne_zero n (by norm_num)) (by norm_num)

/-! ## The parameter dependence the hypotheses ask for

`exists_const_cluster_final_and_derivative` asks for `𝒟_{n,k}`, `𝒜_k` and the selected roots to
be holomorphic on `Ω`.  Two things about that shape, neither of which the estimate itself
settles.

* The development produces analyticity **at a point** — `Confluence.amplitude_prod_analyticAt`
  for `lem:app-confluent-amplitude`, `LevelSet.exists_branch_at` for a root branch — rather than
  `DifferentiableOn` on a set.  `AnalyticOnNhd.differentiableOn` bridges the two, and
  `exists_const_cluster_final_and_derivative_of_analytic` takes its hypotheses in the shape the
  development supplies.
* The **selected roots as functions of the parameter are available outright**, and no
  two-variable implicit function theorem is needed.  Solving `(1-p)C(t) + pA(t) = 0` for `p` is
  explicit — `p = C(t)/(C(t) - A(t))` — so the root locus of the pencil is the *graph* of a
  rational map `rootParam`, and each root branch is one of its local inverses.  Simplicity of
  the root is exactly non-vanishing of that map's derivative, which is `deriv_rootParam_mul`:
  `∂_t H_p(t) = rootParam'(t)·(C(t) - A(t))`.

What is still not a theorem anywhere is holomorphy of `𝒟_{n,k}` itself in the parameter, and
the composition of `Confluence.amplitude_prod_analyticAt` with the branches below into
holomorphy of `𝒜_k`; both remain hypotheses. -/

/-- The parameter at which `t` is a root of the pencil.  Solving `eq:Hp` for `p` is explicit,
so the root locus is the graph of this rational map. -/
noncomputable def rootParam (A C : Polynomial ℂ) (t : ℂ) : ℂ :=
  C.eval t / (C.eval t - A.eval t)

/-- `t` is a root of the pencil at the parameter `rootParam A C t`. -/
theorem hpPoly_eval_rootParam {A C : Polynomial ℂ} {t : ℂ}
    (h : C.eval t - A.eval t ≠ 0) :
    (hpPoly (rootParam A C t) A C).eval t = 0 := by
  rw [hpPoly_eval, rootParam]
  field_simp
  ring

/-- The root locus map is analytic wherever it is defined. -/
theorem analyticAt_rootParam {A C : Polynomial ℂ} {t : ℂ}
    (h : C.eval t - A.eval t ≠ 0) :
    AnalyticAt ℂ (rootParam A C) t := by
  have hC : AnalyticAt ℂ (fun z : ℂ => C.eval z) t :=
    (Polynomial.differentiable C).analyticAt t
  have hA : AnalyticAt ℂ (fun z : ℂ => A.eval z) t :=
    (Polynomial.differentiable A).analyticAt t
  exact hC.fun_div (hC.fun_sub hA) h

/-- The derivative of the root locus map, by the quotient rule. -/
theorem hasDerivAt_rootParam {A C : Polynomial ℂ} {t : ℂ}
    (h : C.eval t - A.eval t ≠ 0) :
    HasDerivAt (rootParam A C)
      ((C.derivative.eval t * (C.eval t - A.eval t)
        - C.eval t * (C.derivative.eval t - A.derivative.eval t))
        / (C.eval t - A.eval t) ^ 2) t :=
  (C.hasDerivAt t).div ((C.hasDerivAt t).sub (A.hasDerivAt t)) h

/-- **Simplicity of a root is non-vanishing of the root locus map's derivative.**  The two
quantities differ by the factor `C(t) - A(t)`, which is nonzero wherever the map is defined,
so `exists_root_branch` needs no hypothesis beyond the one `prop:app-local-extraction` already
carries. -/
theorem deriv_rootParam_mul {A C : Polynomial ℂ} {t : ℂ}
    (h : C.eval t - A.eval t ≠ 0) :
    deriv (rootParam A C) t * (C.eval t - A.eval t)
      = (hpPoly (rootParam A C t) A C).derivative.eval t := by
  rw [(hasDerivAt_rootParam h).deriv, derivative_hpPoly_eval, rootParam]
  field_simp
  ring

/-- **A selected root is an analytic function of the parameter.**  At a simple root the root
locus map has nonvanishing derivative, so its local inverse is an analytic branch `p ↦ ζ(p)`
through that root, and `ζ(p)` is a root of `H_p` for every nearby `p`.

This is the hypothesis `exists_const_cluster_final_and_derivative` carries about the selected
roots, obtained from the one-variable local inverse alone. -/
theorem exists_root_branch {A C : Polynomial ℂ} {ζ₀ : ℂ}
    (hCA : C.eval ζ₀ - A.eval ζ₀ ≠ 0)
    (hsimple : (hpPoly (rootParam A C ζ₀) A C).derivative.eval ζ₀ ≠ 0) :
    ∃ ζ : ℂ → ℂ, AnalyticAt ℂ ζ (rootParam A C ζ₀) ∧ ζ (rootParam A C ζ₀) = ζ₀ ∧
      ∀ᶠ p in 𝓝 (rootParam A C ζ₀), (hpPoly p A C).eval (ζ p) = 0 := by
  have hana : AnalyticAt ℂ (rootParam A C) ζ₀ := analyticAt_rootParam hCA
  have hd : deriv (rootParam A C) ζ₀ ≠ 0 := by
    intro hzero
    exact hsimple (by rw [← deriv_rootParam_mul hCA, hzero, zero_mul])
  set χ := hana.hasStrictDerivAt.localInverse _ _ _ hd with hχdef
  have ha : AnalyticAt ℂ χ (rootParam A C ζ₀) := hana.analyticAt_localInverse hd
  have himg : χ (rootParam A C ζ₀) = ζ₀ := HasStrictFDerivAt.localInverse_apply_image ..
  have hright : ∀ᶠ p in 𝓝 (rootParam A C ζ₀), rootParam A C (χ p) = p :=
    hana.hasStrictDerivAt.eventually_right_inverse ..
  have hcont : ContinuousAt (fun p => C.eval (χ p) - A.eval (χ p)) (rootParam A C ζ₀) := by
    have hχc : ContinuousAt χ (rootParam A C ζ₀) := ha.continuousAt
    exact ((Polynomial.continuous C).continuousAt.comp hχc).sub
      ((Polynomial.continuous A).continuousAt.comp hχc)
  have hne : ∀ᶠ p in 𝓝 (rootParam A C ζ₀), C.eval (χ p) - A.eval (χ p) ≠ 0 :=
    hcont.eventually_ne (by rw [himg]; exact hCA)
  refine ⟨χ, ha, himg, ?_⟩
  filter_upwards [hright, hne] with p hp hne'
  have hroot := hpPoly_eval_rootParam (A := A) (C := C) (t := χ p) hne'
  rwa [hp] at hroot

/-- **`eq:app-cluster-final` and `eq:app-cluster-derivative` with the holomorphy hypotheses in
the shape the development supplies.**  `Confluence.amplitude_prod_analyticAt` and
`exists_root_branch` produce analyticity at a point; this is the same theorem reading them. -/
theorem exists_const_cluster_final_and_derivative_of_analytic {K Ω : Set ℂ} {k : ℕ}
    {D : ℕ → ℂ → ℂ} {A : ℂ → ℂ} {ζ : ℂ → Fin k → ℂ} {err : ℕ → ℂ → ℂ} {Mb q : ℝ}
    (hK : IsCompact K) (hKne : K.Nonempty) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hq : 0 ≤ q)
    (hD : ∀ n, ∀ z ∈ Ω, AnalyticAt ℂ (D n) z) (hA : ∀ z ∈ Ω, AnalyticAt ℂ A z)
    (hζ : ∀ ν, ∀ z ∈ Ω, AnalyticAt ℂ (fun w => ζ w ν) z)
    (hAnz : ∀ z ∈ Ω, A z ≠ 0) (hζ0 : ∀ z ∈ Ω, ∀ ν, ζ z ν ≠ 0)
    (hdec : ∀ n, ∀ z ∈ Ω, D n z = A z * (∏ ν, ζ z ν) ^ (-(n : ℤ)) + err n z)
    (herr : ∀ n, ∀ z ∈ Ω, ‖err n z‖ ≤ Mb * q ^ n / ‖∏ ν, ζ z ν‖ ^ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (∀ z ∈ K, D n z = A z * (∏ ν, ζ z ν) ^ (-(n : ℤ))
        * (1 + clusterError D A ζ n z)) ∧
      (∀ z ∈ K, ‖clusterError D A ζ n z‖ ≤ C * q ^ n) ∧
      (∀ z ∈ K, ‖deriv (clusterError D A ζ n) z‖ ≤ C * q ^ n) :=
  exists_const_cluster_final_and_derivative hK hKne hΩ hKΩ hq
    (fun n => AnalyticOnNhd.differentiableOn (hD n)) (AnalyticOnNhd.differentiableOn hA)
    (fun ν => AnalyticOnNhd.differentiableOn (hζ ν)) hAnz hζ0 hdec herr

/-! ## Axiom-footprint guards -/

/-- info: 'EdreiClass.ClusterDerivative.norm_deriv_le_of_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_deriv_le_of_ball

/-- info: 'EdreiClass.ClusterDerivative.norm_deriv_le_of_cthickening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_deriv_le_of_cthickening

/-- info: 'EdreiClass.ClusterDerivative.clusterError_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms clusterError_spec

/-- info: 'EdreiClass.ClusterDerivative.clusterError_eq_of_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms clusterError_eq_of_factor

/-- info: 'EdreiClass.ClusterDerivative.differentiableOn_clusterError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms differentiableOn_clusterError

/-- info: 'EdreiClass.ClusterDerivative.exists_const_norm_deriv_clusterError_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_const_norm_deriv_clusterError_le

/-- info: 'EdreiClass.ClusterDerivative.exists_const_cluster_final_and_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_const_cluster_final_and_derivative

/-- info: 'EdreiClass.ClusterDerivative.exists_const_cluster_final_and_derivative_nonvacuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_const_cluster_final_and_derivative_nonvacuous

/-- info: 'EdreiClass.ClusterDerivative.hpPoly_eval_rootParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hpPoly_eval_rootParam

/-- info: 'EdreiClass.ClusterDerivative.deriv_rootParam_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms deriv_rootParam_mul

/-- info: 'EdreiClass.ClusterDerivative.exists_root_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_root_branch

/-- info: 'EdreiClass.ClusterDerivative.exists_const_cluster_final_and_derivative_of_analytic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_const_cluster_final_and_derivative_of_analytic

end EdreiClass.ClusterDerivative
