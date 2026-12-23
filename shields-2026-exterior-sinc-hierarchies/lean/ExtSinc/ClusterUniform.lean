/-
# One rate for a whole compact set

Formalizes the uniformity clause of `thm:exterior-cluster` (iii) of
`../shields-2026-exterior-sinc-hierarchies.tex`, §6 (`sec:exterior`,
`eq:exterior-determinant-asymptotic`): the expansion
`D_{n,k} = 𝒜_k𝔯_k^{-n}(1 + O(q_K^n))` holds **uniformly on a compact
`K ⊂ Ω_r`, with one constant and one rate `q_K < 1`**.

`ClusterResidue.relative_error_le_geom_fixed_z` proves the bound at a single `z`.
Everything in its constant depends on `z`: the cluster `a(z)`, the residues
`b(z)`, the largest selected modulus `s(z)`, the symbol bound `M(z)`, and the
weight `‖Δ(a(z))‖²∏‖b_i(z)‖` in the denominator.  Passing to a compact set is the
paper's own step — "a finite subcover of a compact `K`, followed by taking the
largest of these finitely many radii, supplies one common disk … consequently
`s_k/s_{k+1}` is a continuous function strictly below one on `K`, and its maximum
is the number `q_K < 1`."

Two halves, and only the second is compactness:

* **The common annulus.**  That the contour radii `ρ < R` can be chosen once for
  all of `K`, with the cluster inside and everything else outside, is Rouché.
  `Hurwitz.eventually_factoredOn_sub_const` is that input in Lean — the number of
  solutions of `h(t) = w` inside a circle is locally constant in `w` — and it is
  what a caller uses to produce the hypotheses below.  It is **not** re-derived
  here: the common `ρ, R` enter as hypotheses.
* **The single rate and the single constant.**  Given the common annulus, this
  module supplies the rest.  `exists_le_lt_of_isCompact` turns the pointwise
  `s(z) < R` into one `s < R`, hence one `q_K = s/R < 1`;
  `exists_pos_le_of_isCompact` bounds the weight away from zero, which is what
  makes the fixed-`z` constants share a bound.  `relative_error_le_geom_uniform`
  is the assembly.

What this does *not* reach is stated where it is claimed: the derivative estimate
`ε_{n,k}' = O(q_K^n)` and the collision case, where two selected roots coalesce
and the poles are no longer simple, are untouched.

Sorry-free.
-/
import Mathlib
import ExtSinc.ClusterResidue

open scoped Real
open Filter Topology Set Metric Complex

namespace ExtSinc

/-! ## Compactness inputs

A continuous function on a compact set attains its bounds.  Both statements below
are that, with the empty set handled so the conclusion carries the strict
inequality a rate needs. -/

/-- **One bound below `R` for the whole set.**  A continuous function everywhere
below `R` on a compact set is bounded by a single value that is itself below `R`.

This is the step that produces `q_K < 1`: applied to `z ↦ max_i ‖a_i(z)‖` it
returns one largest selected modulus `s < R` for all of `K`, and the rate is
`s/R`.  Without compactness the supremum could equal `R` and the bound would stop
being geometric. -/
theorem exists_le_lt_of_isCompact {K : Set ℂ} (hK : IsCompact K) {g : ℂ → ℝ} {R : ℝ}
    (hR : 0 < R) (hg : ContinuousOn g K) (hlt : ∀ z ∈ K, g z < R) :
    ∃ s : ℝ, 0 ≤ s ∧ s < R ∧ ∀ z ∈ K, g z ≤ s := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨R / 2, by positivity, by linarith, by simp⟩
  · obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hne hg
    refine ⟨max 0 (g z₀), le_max_left _ _, max_lt hR (hlt z₀ hz₀), fun z hz => ?_⟩
    exact le_trans (isMaxOn_iff.mp hmax z hz) (le_max_right _ _)

/-- **One positive lower bound for the whole set.**  A continuous strictly
positive function on a compact set is bounded below by a positive constant.

Applied to the weight `‖Δ(a(z))‖²∏‖b_i(z)‖`, which sits in the *denominator* of
the fixed-`z` constant, this is what keeps that constant from blowing up as `z`
ranges over `K`. -/
theorem exists_pos_le_of_isCompact {K : Set ℂ} (hK : IsCompact K) {g : ℂ → ℝ}
    (hg : ContinuousOn g K) (hpos : ∀ z ∈ K, 0 < g z) :
    ∃ m : ℝ, 0 < m ∧ ∀ z ∈ K, m ≤ g z := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne hg
    exact ⟨g z₀, hpos z₀ hz₀, fun z hz => isMinOn_iff.mp hmin z hz⟩

/-! ## The cluster weight

The one `z`-dependent quantity in the fixed-`z` constant that sits in the
denominator, and so needs a bound from *below* rather than above. -/

/-- The weight `‖Δ(a)‖²∏_i‖b_i‖` dividing the constant of
`ClusterResidue.relative_error_le_geom_fixed_z`. -/
noncomputable def clusterWeight {k : ℕ} (a b : Fin k → ℂ) : ℝ :=
  ‖vandermondeProd a‖ ^ 2 * ∏ i, ‖b i‖

/-- The weight is positive exactly when the cluster is simple and no residue
vanishes — the two hypotheses the fixed-`z` bound already carries. -/
theorem clusterWeight_pos {k : ℕ} {a b : Fin k → ℂ} (hinj : Function.Injective a)
    (hbne : ∀ i, b i ≠ 0) : 0 < clusterWeight a b := by
  have hVne : vandermondeProd a ≠ 0 := by
    rw [vandermondeProd_eq_det]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hinj
  have hV : (0 : ℝ) < ‖vandermondeProd a‖ ^ 2 := by positivity
  have hb : (0 : ℝ) < ∏ i, ‖b i‖ := Finset.prod_pos fun i _ => norm_pos_iff.mpr (hbne i)
  exact mul_pos hV hb

/-- The weight varies continuously with the cluster and the residues: it is a
finite product of differences and norms. -/
theorem continuousOn_clusterWeight {k : ℕ} {K : Set ℂ} {a b : ℂ → Fin k → ℂ}
    (ha : ∀ i, ContinuousOn (fun z => a z i) K)
    (hb : ∀ i, ContinuousOn (fun z => b z i) K) :
    ContinuousOn (fun z => clusterWeight (a z) (b z)) K := by
  have hV : ContinuousOn (fun z => vandermondeProd (a z)) K :=
    continuousOn_finsetProd _ fun p _ =>
      continuousOn_finsetProd _ fun q _ => (ha q).sub (ha p)
  exact (hV.norm.pow 2).mul (continuousOn_finsetProd _ fun i _ => (hb i).norm)

/-- **The amplitude is bounded below on a compact set.**  Continuous nodes and residues that stay
simple and nonvanishing give a continuous, strictly positive weight, and a continuous strictly
positive function on a compact set is bounded below by a positive constant.

This is the "amplitude continuous and nonvanishing on a compact set" that the uniform expansion
needs; the continuity of the nodes it takes as input is
`LevelStability.exists_continuousAt_root`. -/
theorem exists_pos_le_clusterWeight {k : ℕ} {K : Set ℂ} (hK : IsCompact K)
    {a b : ℂ → Fin k → ℂ}
    (ha : ∀ i, ContinuousOn (fun z => a z i) K) (hb : ∀ i, ContinuousOn (fun z => b z i) K)
    (hinj : ∀ z ∈ K, Function.Injective (a z)) (hbne : ∀ z ∈ K, ∀ i, b z i ≠ 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ z ∈ K, m ≤ clusterWeight (a z) (b z) :=
  exists_pos_le_of_isCompact hK (continuousOn_clusterWeight ha hb)
    fun z hz => clusterWeight_pos (hinj z hz) (hbne z hz)

/-! ## The uniform expansion

The fixed-`z` bound is `‖D_{n,k}/(𝒜_k𝔯_k^{-n}) − 1‖ ≤ N/W(z)·(s(z)/R)^{n+k}` with
`N` free of `z` once the annulus, the symbol bound and the residue bound are
common, and `W` the cluster weight.  So a single `s < R` and a single positive
lower bound for `W` are the whole of what uniformity costs. -/

/-- **`eq:exterior-determinant-asymptotic`, uniformly on a compact set.**  With
the contour radii `ρ < R`, the symbol bound `M`, the residue bound `Bb` and the
largest selected modulus `s < R` common to all of `K`, and with the cluster and
its residues varying continuously, there is a **single** constant `C` such that
\[
  \Bigl\|\frac{D_{n,k}(z)}{\mathcal A_k(z)\mathfrak R_k(z)^{-n}}-1\Bigr\|
    \le C\,q_K^{\,n+k},\qquad q_K=s/R<1,
\]
for every `z ∈ K` and every `n`.

The rate `q_K` is below one by hypothesis — that is the modulus separation
`eq:uniform-exterior-gap`, which Rouché supplies — and the constant is uniform
because the only `z`-dependence left in it is the cluster weight, which is
continuous and positive on a compact set. -/
theorem relative_error_le_geom_uniform {k : ℕ} {ρ R s M Bb : ℝ} {K : Set ℂ}
    (hK : IsCompact K) (hρ : 0 < ρ) (hρR : ρ ≤ R)
    (a b : ℂ → Fin k → ℂ) (G : ℂ → ℂ → ℂ) (B : ℂ → ℤ → ℂ)
    (hacont : ∀ i, ContinuousOn (fun z => a z i) K)
    (hbcont : ∀ i, ContinuousOn (fun z => b z i) K)
    (hinj : ∀ z ∈ K, Function.Injective (a z))
    (hin : ∀ z ∈ K, ∀ i, ρ < ‖a z i‖ ∧ ‖a z i‖ < R)
    (hGcont : ∀ z ∈ K,
      ContinuousOn (G z) ((closedBall 0 R \ ball 0 ρ) \ Set.range (a z)))
    (hGdiff : ∀ z ∈ K,
      DifferentiableOn ℂ (G z) ((ball 0 R \ closedBall 0 ρ) \ Set.range (a z)))
    (hGres : ∀ z ∈ K, ∀ i,
      Tendsto (fun t => (t - a z i) * G z t) (𝓝[≠] (a z i)) (𝓝 (b z i)))
    (hB : ∀ z ∈ K, ∀ m : ℤ,
      B z m = (2 * π * I)⁻¹ * ∮ t in C(0, ρ), G z t * t ^ (-m - 1))
    (hs0 : 0 < s) (hs : ∀ z ∈ K, ∀ i, ‖a z i‖ ≤ s) (hsR : s ≤ R)
    (hGM : ∀ z ∈ K, ∀ t ∈ Metric.sphere (0 : ℂ) R, ‖G z t‖ ≤ M) (hM : 0 ≤ M)
    (hbne : ∀ z ∈ K, ∀ i, b z i ≠ 0) (hb : ∀ z ∈ K, ∀ i, ‖b z i‖ ≤ Bb) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ n : ℕ,
      ‖(Matrix.of fun i j : Fin k => B z ((n : ℤ) - (i.val : ℤ) + (j.val : ℤ))).det
          / ((-1) ^ (k * (k + 1) / 2)
            * (vandermondeProd (a z) ^ 2 * ∏ i, b z i * a z i ^ (-(n : ℤ) - (k : ℤ)))) - 1‖
        ≤ C * (s / R) ^ (n + k) := by
  have hR : 0 < R := lt_of_lt_of_le hρ hρR
  have hmax : (0 : ℝ) ≤ max M (Bb / R) := le_trans hM (le_max_left _ _)
  have h2piR : (0 : ℝ) ≤ 2 * π * R := by nlinarith [Real.pi_pos]
  have h2R : (0 : ℝ) ≤ 2 * R := by linarith
  -- the part of the constant that is already free of `z`
  have hN0 : (0 : ℝ) ≤ (2 : ℝ) ^ k * ((2 * π * R) ^ k * ((k : ℝ) ^ k
      * ((2 * R) ^ (k * (k - 1)) * max M (Bb / R) ^ k))) :=
    mul_nonneg (by positivity) (mul_nonneg (pow_nonneg h2piR k)
      (mul_nonneg (by positivity)
        (mul_nonneg (pow_nonneg h2R _) (pow_nonneg hmax k))))
  have hfac : (0 : ℝ) < (Nat.factorial k : ℝ) * (2 * π) ^ k := by
    have hk : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    positivity
  -- the one `z`-dependent factor, bounded away from zero by compactness
  obtain ⟨L, hL0, hLle⟩ := exists_pos_le_of_isCompact hK
    (continuousOn_clusterWeight hacont hbcont)
    (fun z hz => clusterWeight_pos (hinj z hz) (hbne z hz))
  have hdenL : (0 : ℝ) < (Nat.factorial k : ℝ) * (2 * π) ^ k * L := mul_pos hfac hL0
  refine ⟨(2 : ℝ) ^ k * ((2 * π * R) ^ k * ((k : ℝ) ^ k * ((2 * R) ^ (k * (k - 1))
      * max M (Bb / R) ^ k))) / ((Nat.factorial k : ℝ) * (2 * π) ^ k * L),
    div_nonneg hN0 hdenL.le, fun z hz n => ?_⟩
  have hfix := relative_error_le_geom_fixed_z hρ hρR (a z) (b z) (hinj z hz)
    (hin z hz) (hGcont z hz) (hGdiff z hz) (hGres z hz) (hB z hz) hs0 (hs z hz) hsR
    (hGM z hz) hM (hbne z hz) (hb z hz) n
  refine hfix.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  -- the fixed-`z` constant is the uniform one with a larger denominator
  have hW : L ≤ ‖vandermondeProd (a z)‖ ^ 2 * ∏ i, ‖b z i‖ := hLle z hz
  have hden : (Nat.factorial k : ℝ) * (2 * π) ^ k * L
      ≤ (Nat.factorial k : ℝ) * (2 * π) ^ k * (‖vandermondeProd (a z)‖ ^ 2 * ∏ i, ‖b z i‖) :=
    mul_le_mul_of_nonneg_left hW hfac.le
  exact div_le_div_of_nonneg_left hN0 hdenL hden

/-- **The rate is produced, not assumed.**  The pointwise separation
`‖a_i(z)‖ < R` on a compact set yields one `s < R` serving all of `K`, which is
the `s` the theorem above consumes and `s/R` the rate `q_K < 1`.

This is the compactness half of `eq:uniform-exterior-gap`: what Rouché supplies
is that each ordered modulus moves continuously and stays below `R`; what
compactness adds is that the supremum is attained and therefore still below
`R`. -/
theorem exists_uniform_cluster_radius {k : ℕ} {R : ℝ} {K : Set ℂ}
    (hK : IsCompact K) (hR : 0 < R) (a : ℂ → Fin k → ℂ)
    (hacont : ∀ i, ContinuousOn (fun z => a z i) K)
    (hlt : ∀ z ∈ K, ∀ i, ‖a z i‖ < R) :
    ∃ s : ℝ, 0 ≤ s ∧ s < R ∧ ∀ z ∈ K, ∀ i, ‖a z i‖ ≤ s := by
  choose sb hsb0 hsbR hsble using fun i : Fin k =>
    exists_le_lt_of_isCompact hK hR (hacont i).norm fun z hz => hlt z hz i
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨R / 2, by positivity, by linarith, fun _ _ i => i.elim0⟩
  · haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    obtain ⟨i₀, hi₀⟩ := Finite.exists_max sb
    exact ⟨sb i₀, hsb0 i₀, hsbR i₀, fun z hz i => le_trans (hsble i z hz) (hi₀ i)⟩

/-! ## From a local annulus to one rate on a compact set

`relative_error_le_geom_uniform` takes the annulus as a hypothesis, and one annulus cannot serve
a large compact set: the selected moduli move with `z`, so the interval `(s_k(z), s_{k+1}(z))` a
contour has to sit inside moves with it, and over a set where `s_k` sweeps a long way no single
pair `ρ < R` is available.  What Rouché supplies is a **local** annulus — one that serves a
neighborhood of each point, the root count of `h(t) = w` being locally constant — and the
paper's finite subcover is exactly what turns that into one constant and one rate for the whole
set.  That step is here.

The rate the subcover produces is `q = max_i s_i/R_i` over the finitely many patches rather than
a single `s/R`; that is the paper's `q_K`, and it is below one because the subcover is finite.

## The derivative estimate

`ε_{n,k}' = O(q_K^n)` needs nothing beyond the bound already obtained: the error is holomorphic
in `z`, so a Cauchy estimate on a disk of fixed radius carries the geometric bound from the
function to its derivative, with the same rate and the constant divided by the radius. -/

/-- **A locally uniform geometric bound is uniform on a compact set.**  Cover `K` by
neighborhoods on each of which some constant and some rate below one work, take a finite
subcover, and keep the largest constant and the largest rate.  The largest rate is still below
one precisely because the subcover is finite. -/
theorem exists_uniform_of_locally_uniform {K : Set ℂ} (hK : IsCompact K) (E : ℂ → ℕ → ℝ)
    (k : ℕ)
    (hloc : ∀ z ∈ K, ∃ U ∈ 𝓝 z, ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ w ∈ U ∩ K, ∀ n : ℕ, E w n ≤ C * q ^ (n + k)) :
    ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ z ∈ K, ∀ n : ℕ, E z n ≤ C * q ^ (n + k) := by
  classical
  have hloc' : ∀ z : ℂ, ∃ (Uz : Set ℂ) (Cz qz : ℝ), (z ∈ K → Uz ∈ 𝓝 z) ∧ 0 ≤ Cz ∧ 0 ≤ qz ∧
      qz < 1 ∧ (z ∈ K → ∀ w ∈ Uz ∩ K, ∀ n : ℕ, E w n ≤ Cz * qz ^ (n + k)) := by
    intro z
    by_cases hz : z ∈ K
    · obtain ⟨U, hU, C, q, hC0, hq0, hq1, hb⟩ := hloc z hz
      exact ⟨U, C, q, fun _ => hU, hC0, hq0, hq1, fun _ => hb⟩
    · exact ⟨Set.univ, 0, 0, fun hc => absurd hc hz, le_rfl, le_rfl, zero_lt_one,
        fun hc => absurd hc hz⟩
  choose U C q hU hC0 hq0 hq1 hb using hloc'
  obtain ⟨t, htK, htcover⟩ := hK.elim_nhds_subcover U fun z hz => hU z hz
  rcases Finset.eq_empty_or_nonempty t with rfl | htne
  · refine ⟨0, 0, le_rfl, le_rfl, zero_lt_one, fun z hz n => ?_⟩
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty] at htcover
    exact absurd (htcover hz) (Set.notMem_empty z)
  · refine ⟨t.sup' htne C, t.sup' htne q, ?_, ?_, (Finset.sup'_lt_iff htne).mpr fun i _ => hq1 i,
      fun z hz n => ?_⟩
    · obtain ⟨i, hi⟩ := htne
      exact le_trans (hC0 i) (Finset.le_sup' C hi)
    · obtain ⟨i, hi⟩ := htne
      exact le_trans (hq0 i) (Finset.le_sup' q hi)
    · obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.mp (htcover hz)
      refine le_trans (hb i (htK i hi) z ⟨hzi, hz⟩ n) ?_
      have h1 : C i ≤ t.sup' htne C := Finset.le_sup' C hi
      have h2 : q i ≤ t.sup' htne q := Finset.le_sup' q hi
      have h3 : (0 : ℝ) ≤ q i := hq0 i
      gcongr
      exact le_trans (hC0 i) h1

/-- **The finite-subcover step, at the relative error itself.**  If every point of `K` has a
neighborhood on which the expansion holds with *some* constant and *some* rate below one — which
is what `relative_error_le_geom_uniform` delivers on a compact neighborhood carrying a common
annulus — then one constant and one rate serve all of `K`. -/
theorem exists_uniform_relative_error_of_local {k : ℕ} {K : Set ℂ} (hK : IsCompact K)
    (a b : ℂ → Fin k → ℂ) (B : ℂ → ℤ → ℂ)
    (hloc : ∀ z ∈ K, ∃ U ∈ 𝓝 z, ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ w ∈ U ∩ K, ∀ n : ℕ,
        ‖(Matrix.of fun i j : Fin k => B w ((n : ℤ) - (i.val : ℤ) + (j.val : ℤ))).det
            / ((-1) ^ (k * (k + 1) / 2)
              * (vandermondeProd (a w) ^ 2 * ∏ i, b w i * a w i ^ (-(n : ℤ) - (k : ℤ)))) - 1‖
          ≤ C * q ^ (n + k)) :
    ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ z ∈ K, ∀ n : ℕ,
      ‖(Matrix.of fun i j : Fin k => B z ((n : ℤ) - (i.val : ℤ) + (j.val : ℤ))).det
          / ((-1) ^ (k * (k + 1) / 2)
            * (vandermondeProd (a z) ^ 2 * ∏ i, b z i * a z i ^ (-(n : ℤ) - (k : ℤ)))) - 1‖
        ≤ C * q ^ (n + k) :=
  exists_uniform_of_locally_uniform hK
    (fun z n => ‖(Matrix.of fun i j : Fin k => B z ((n : ℤ) - (i.val : ℤ) + (j.val : ℤ))).det
        / ((-1) ^ (k * (k + 1) / 2)
          * (vandermondeProd (a z) ^ 2 * ∏ i, b z i * a z i ^ (-(n : ℤ) - (k : ℤ)))) - 1‖)
    k hloc

/-- **`ε_{n,k}' = O(q^n)`.**  The Cauchy estimate on a disk of fixed radius carries a geometric
bound from a holomorphic error term to its derivative, with the same rate.  The constant is the
original divided by the radius, so nothing about the `n`-dependence changes. -/
theorem norm_deriv_le_geom {ε : ℕ → ℂ → ℂ} {C q r : ℝ} {z₀ : ℂ} {k : ℕ}
    (hr : 0 < r)
    (hdiff : ∀ n, DifferentiableOn ℂ (ε n) (Metric.closedBall z₀ r))
    (hbd : ∀ n, ∀ z ∈ Metric.closedBall z₀ r, ‖ε n z‖ ≤ C * q ^ (n + k)) (n : ℕ) :
    ‖deriv (ε n) z₀‖ ≤ (C / r) * q ^ (n + k) := by
  have hcl : closure (Metric.ball z₀ r) = Metric.closedBall z₀ r :=
    closure_ball z₀ (ne_of_gt hr)
  have hdc : DiffContOnCl ℂ (ε n) (Metric.ball z₀ r) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [hcl]
    exact hdiff n
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdc
    (fun z hz => hbd n z (Metric.sphere_subset_closedBall hz))
  calc ‖deriv (ε n) z₀‖ ≤ C * q ^ (n + k) / r := hcauchy
    _ = (C / r) * q ^ (n + k) := by ring

/-! ### Non-vacuity

The uniform theorem carries a long hypothesis list, so it is worth checking that
the list is satisfiable rather than jointly contradictory.  A singleton is
compact and every continuity hypothesis is automatic for constant data, so the
uniform statement specializes back to the fixed-`z` bound it generalizes — with
the whole chain, `continuousOn_clusterWeight` and `exists_pos_le_of_isCompact`
included, actually run. -/

/-- **The uniform bound contains the fixed-`z` one.**  On `K = {z₀}` the
hypotheses reduce exactly to those of
`ClusterResidue.relative_error_le_geom_fixed_z`, so nothing in the bundle is
vacuous. -/
theorem relative_error_le_geom_uniform_singleton {k : ℕ} {ρ R s M Bb : ℝ} (z₀ : ℂ)
    (hρ : 0 < ρ) (hρR : ρ ≤ R) (a b : Fin k → ℂ) (G : ℂ → ℂ) (B : ℤ → ℂ)
    (hinj : Function.Injective a) (hin : ∀ i, ρ < ‖a i‖ ∧ ‖a i‖ < R)
    (hGcont : ContinuousOn G ((closedBall 0 R \ ball 0 ρ) \ Set.range a))
    (hGdiff : DifferentiableOn ℂ G ((ball 0 R \ closedBall 0 ρ) \ Set.range a))
    (hGres : ∀ i, Tendsto (fun t => (t - a i) * G t) (𝓝[≠] (a i)) (𝓝 (b i)))
    (hB : ∀ m : ℤ, B m = (2 * π * I)⁻¹ * ∮ t in C(0, ρ), G t * t ^ (-m - 1))
    (hs0 : 0 < s) (hs : ∀ i, ‖a i‖ ≤ s) (hsR : s ≤ R)
    (hGM : ∀ t ∈ Metric.sphere (0 : ℂ) R, ‖G t‖ ≤ M) (hM : 0 ≤ M)
    (hbne : ∀ i, b i ≠ 0) (hb : ∀ i, ‖b i‖ ≤ Bb) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖(Matrix.of fun i j : Fin k => B ((n : ℤ) - (i.val : ℤ) + (j.val : ℤ))).det
          / ((-1) ^ (k * (k + 1) / 2)
            * (vandermondeProd a ^ 2 * ∏ i, b i * a i ^ (-(n : ℤ) - (k : ℤ)))) - 1‖
        ≤ C * (s / R) ^ (n + k) := by
  obtain ⟨C, hC0, hCle⟩ := relative_error_le_geom_uniform (K := {z₀}) isCompact_singleton
    hρ hρR (fun _ => a) (fun _ => b) (fun _ => G) (fun _ => B)
    (fun _ => continuousOn_const) (fun _ => continuousOn_const) (fun _ _ => hinj)
    (fun _ _ => hin) (fun _ _ => hGcont) (fun _ _ => hGdiff) (fun _ _ => hGres)
    (fun _ _ => hB) hs0 (fun _ _ => hs) hsR (fun _ _ => hGM) hM (fun _ _ => hbne)
    (fun _ _ => hb)
  exact ⟨C, hC0, fun n => hCle z₀ rfl n⟩

/-- The subcover lemma on a concrete instance: a bound holding locally on the closed unit disk
with some rate below one holds globally with one rate below one. -/
theorem exists_uniform_of_locally_uniform_const :
    ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∀ n : ℕ, (0 : ℝ) ≤ C * q ^ (n + 1) :=
  exists_uniform_of_locally_uniform (isCompact_closedBall 0 1) (fun _ _ => 0) 1
    fun z _ => ⟨Set.univ, Filter.univ_mem, 1, 1 / 2, zero_le_one, by norm_num, by norm_num,
      fun w _ n => by positivity⟩

/-- The radius lemma on a concrete instance: the cluster `a(z) = z` on the closed
unit disk stays below `2`, with a single bound below `2` serving the whole
disk. -/
theorem exists_uniform_cluster_radius_id :
    ∃ s : ℝ, 0 ≤ s ∧ s < 2 ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∀ _i : Fin 1, ‖z‖ ≤ s :=
  exists_uniform_cluster_radius (isCompact_closedBall 0 1) two_pos (fun z _ => z)
    (fun _ => continuousOn_id) fun z hz _ => by
      have : ‖z‖ ≤ 1 := by simpa using Metric.mem_closedBall.mp hz
      linarith

/-! ### Axiom footprint -/

/--
info: 'ExtSinc.exists_uniform_of_locally_uniform' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms exists_uniform_of_locally_uniform

/--
info: 'ExtSinc.exists_uniform_relative_error_of_local' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms exists_uniform_relative_error_of_local

/-- info: 'ExtSinc.norm_deriv_le_geom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_deriv_le_geom

end ExtSinc
