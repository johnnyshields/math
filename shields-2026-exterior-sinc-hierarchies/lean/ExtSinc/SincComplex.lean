/-
# The complex cardinal sine, and the §7 lattice windows

Formalizes the limiting profile of `eq:staircase-sinc` in
`../shields-2026-exterior-sinc-hierarchies.tex`, §7 (`sec:sinc-hierarchy`,
`thm:hierarchy`), as an object `Hurwitz` can be applied to.

`Sinc.lean` carries the profile over `ℝ`, which is where its zero lattice is
read.  That is not enough for §7: `eq:staircase-sinc` is stated "locally
uniformly for complex `λ`", and the Hurwitz step takes disks in the plane, so the
profile is needed as an *entire* function with *simple* zeros.  Mathlib has
`Real.sinc` and no complex counterpart.

What is here:

* `csinc`, the complex cardinal sine, entire (`differentiable_csinc`) with zero
  set `πℤ ∖ {0}` (`csinc_eq_zero_iff`).  Evenness (`csinc_neg`) is the whole
  content of the branch independence of `sinc(π√(λ/𝒞_r))`: the two square roots of
  `λ/𝒞_r` differ by a sign, so the profile is single-valued in `λ` with no branch
  chosen anywhere.
* **The lattice zeros are simple** — `deriv_csinc_intCast_mul_pi_ne_zero`.  This
  is what §7 asserts when it says "each is a simple zero, since `sinc` has simple
  zeros at the `jπ`", and it is what makes the Hurwitz count in each window
  exactly one rather than merely at least one.
* The §7 windows themselves: `eventually_existsUnique_zero_csinc` puts exactly one
  zero of the approximant in each disk of radius `r < π` about `jπ`, and
  `eventually_zero_free_csinc` puts none on a compact set missing the lattice.
  Together these are the paper's "exactly `N₀` scaled zeros with `0 ≤ λ ≤ M`",
  with the profile no longer a hypothesis.

The change of variable is the paper's own: `λ = s²𝒞_r` carries the `λ`-lattice
`j²𝒞_r` to the `s`-lattice `j`, and `π s` to `jπ`.  Working in `s` is what keeps
the square root out of the statement.

Sorry-free.
-/
import Mathlib
import ExtSinc.Hurwitz
import Shields.Analysis.SpecialFunctions.Complex.Sinc

open Filter Topology Set

namespace ExtSinc

export Shields (analyticOnNhd_csinc cos_intCast_mul_pi_ne_zero csinc csinc_eq_dslope
  csinc_eq_zero_iff csinc_ne_zero_of_mem_closedBall csinc_neg csinc_ofReal csinc_of_ne_zero
  csinc_pi_mul_congr_sq csinc_zero deriv_csinc_intCast_mul_pi_ne_zero differentiable_csinc
  hasDerivAt_csinc)

/-! ## The complex cardinal sine

-- [COPIED] edrei-spectral-classification/lean/EdreiClass/SincEdge.lean, the `csinc`
-- block, verbatim apart from the namespace rename `EdreiClass` → `ExtSinc`.  The
-- derivative and window results below it are new.
-/

/-! ## The lattice zeros are simple

`thm:hierarchy` needs each zero of the limit to be simple, and says so: "each is a
simple zero, since `sinc` has simple zeros at the `jπ`".  Over `ℂ` that is a
derivative computation, and only the *numerator* has to be evaluated. -/

/-! ## The §7 windows

With the profile in hand, the two halves of the paper's zero count are
instantiations of `Hurwitz` rather than statements about a hypothetical limit. -/

/-- **Exactly one zero per lattice window.**  A family analytic on the closed disk
of radius `r < π` about `jπ` and converging uniformly to `csinc` on that circle
eventually has exactly one zero in the disk.

This is the Hurwitz step of `thm:hierarchy`, with the limiting profile of
`eq:staircase-sinc` supplied rather than assumed. -/
theorem eventually_existsUnique_zero_csinc
    {ι : Type*} {L : Filter ι} {F : ι → ℂ → ℂ} {j : ℤ} (hj : j ≠ 0) {r : ℝ}
    (hr : 0 < r) (hrpi : r < Real.pi)
    (hF : ∀ i, AnalyticOnNhd ℂ (F i) (Metric.closedBall ((j : ℂ) * Real.pi) r))
    (hunif : TendstoUniformlyOn F csinc L (Metric.sphere ((j : ℂ) * Real.pi) r)) :
    ∀ᶠ i in L, ∃! w : ℂ,
      w ∈ Metric.closedBall ((j : ℂ) * Real.pi) r ∧ F i w = 0 :=
  eventually_existsUnique_zero_of_simple_zero hr (analyticOnNhd_csinc _) hF
    (csinc_eq_zero_iff.2 ⟨j, hj, rfl⟩) (deriv_csinc_intCast_mul_pi_ne_zero hj)
    (fun _ hz hzj => csinc_ne_zero_of_mem_closedBall hrpi hz hzj) hunif

/-- **No intruding zeros.**  On a compact set missing the lattice the limit is
zero-free, so the approximants eventually are too.  This is the paper's "uniform
zero-freeness on the compact complement in `[0,M]`". -/
theorem eventually_zero_free_csinc
    {ι : Type*} {L : Filter ι} {F : ι → ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hKne : ∀ z ∈ K, ∀ j : ℤ, j ≠ 0 → z ≠ (j : ℂ) * Real.pi)
    (hunif : TendstoUniformlyOn F csinc L K) :
    ∀ᶠ i in L, ∀ z ∈ K, F i z ≠ 0 :=
  eventually_zero_free_of_tendstoUniformlyOn hK
    differentiable_csinc.continuous.continuousOn
    (fun z hz h0 => by
      obtain ⟨j, hj, hzj⟩ := csinc_eq_zero_iff.1 h0
      exact hKne z hz j hj hzj)
    hunif

/-- **The count over the whole observation range.**  Exactly one zero in each of
the `N₀` lattice windows, and none on a compact set missing the lattice — the
paper's "exactly `N₀` scaled zeros with `0 ≤ λ ≤ M`". -/
theorem eventually_zero_count_csinc
    {ι : Type*} {L : Filter ι} {F : ι → ℂ → ℂ} {N₀ : ℕ}
    (j : Fin N₀ → ℤ) (hj : ∀ m, j m ≠ 0) (r : Fin N₀ → ℝ)
    (hr : ∀ m, 0 < r m) (hrpi : ∀ m, r m < Real.pi)
    (hF : ∀ i m, AnalyticOnNhd ℂ (F i) (Metric.closedBall ((j m : ℂ) * Real.pi) (r m)))
    {K : Set ℂ} (hK : IsCompact K)
    (hKne : ∀ z ∈ K, ∀ l : ℤ, l ≠ 0 → z ≠ (l : ℂ) * Real.pi)
    (hunif : ∀ m, TendstoUniformlyOn F csinc L
      (Metric.sphere ((j m : ℂ) * Real.pi) (r m)))
    (hunifK : TendstoUniformlyOn F csinc L K) :
    ∀ᶠ i in L, (∀ m : Fin N₀, ∃! w : ℂ,
        w ∈ Metric.closedBall ((j m : ℂ) * Real.pi) (r m) ∧ F i w = 0) ∧
      (∀ z ∈ K, F i z ≠ 0) := by
  have hwin : ∀ᶠ i in L, ∀ m : Fin N₀, ∃! w : ℂ,
      w ∈ Metric.closedBall ((j m : ℂ) * Real.pi) (r m) ∧ F i w = 0 := by
    rw [eventually_all]
    exact fun m => eventually_existsUnique_zero_csinc (hj m) (hr m) (hrpi m)
      (fun i => hF i m) (hunif m)
  filter_upwards [hwin, eventually_zero_free_csinc hK hKne hunifK] with i h1 h2
  exact ⟨h1, h2⟩

/-! ### Non-vacuity

Taking the constant family, the window statement says that `csinc` itself has
exactly one zero in each disk of radius `r < π` about `jπ`.  That is the content
the Hurwitz step transfers to the approximants, and checking it runs both new
ingredients — the simplicity of the lattice zero and the isolation of the
window. -/

/-- **`csinc` has exactly one zero in each lattice window.**  The neighbors
`(j±1)π` are at distance `π > r`, and so is the origin, where `csinc = 1`. -/
theorem existsUnique_zero_csinc {j : ℤ} (hj : j ≠ 0) {r : ℝ} (hr : 0 < r)
    (hrpi : r < Real.pi) :
    ∃! w : ℂ, w ∈ Metric.closedBall ((j : ℂ) * Real.pi) r ∧ csinc w = 0 := by
  have huc : TendstoUniformlyOn (fun _ : ℕ => csinc) csinc atTop
      (Metric.sphere ((j : ℂ) * Real.pi) r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards with _ x _
    simpa using hε
  obtain ⟨_, hi⟩ := (eventually_existsUnique_zero_csinc hj hr hrpi
    (fun _ => analyticOnNhd_csinc _) huc).exists
  exact hi

end ExtSinc
