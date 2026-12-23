/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.SimpleZeros
import ExtSinc.ArgumentPrinciple

/-!
# The radial level count

Formalizes `../shields-2026-exterior-sinc-hierarchies.tex`, §4 «Critical geometry and modulus
ranks» (`sec:geometry`): `thm:level-count` away from the critical radius, and the boundary
clause that holds at every radius.

The paper proves the count by deforming `f(z) = s f(R)` from `s = 0` to `s = 1` and tracking
where each root crosses the circle.  That tracking is avoided here.  Circular rigidity says
`|f|` on `|z| = σ` is *minimized* at `z = σ`, so the level `|f(R)|` can be compared with `|f|`
on a **nearby circle of a different radius**, where the comparison is strict and Rouché applies
outright:

* for `τ_j < R`, take `r ∈ (τ_j, R)`: `|f|` is strictly decreasing there, so `|f(R)| < |f(r)|`;
* for `R < τ_j`, take `ρ ∈ (R, τ_j]`: `|f|` is strictly increasing there, so `|f(R)| < |f(ρ)|`.

The same monotonicity then empties the annulus between the two radii, so the count at radius `R`
is the count Rouché delivered — with, in the second case, the single boundary root at `z = R`
subtracted.  Nothing moves; only the radius of the contour changes.

## Main results

* `abs_lpReal_lt_left`, `abs_lpReal_lt_right` — `|f|` is strictly monotone on each half of a
  gap.
* `eq_of_norm_eq_radius` — **`thm:level-count`, the boundary clause**: the only solution of
  `f(z) = f(R)` on `|z| = R` is `z = R`.  This is `eq:equal-level-equal-radius` with `R` real,
  so the conjugate alternative collapses.
* `exists_level_count_upper`, `exists_level_count_lower` — Rouché at the auxiliary radius: the
  level set and the zero set are equinumerous there.
* `no_level_in_annulus_upper`, `no_level_in_annulus_lower` — the annulus carries no solution.
* `level_simple_at_radius` — the boundary root is simple away from `τ_j`;
  `level_double_at_critical` — it is double at `τ_j`.
* `exists_straddling_roots` — the deformed level `s f(τ_j)`, `0 < s < 1`, is attained once in
  each half of the gap.

## The critical radius, and what closing it would take

`R = τ_j` is **not** covered here, and neither is `thm:modulus-ranks` nor
`cor:first-level-isolation`, both of which are that case.  The obstruction is exact: `|f(τ_j)|`
is the *maximum* of `|f|` over the gap, so it exceeds `|f|` on every nearby circle of either
radius, and no comparison of the kind used above exists at any radius.  That is why the paper
deforms in `s` rather than moving the contour.

Three of the four ingredients of that deformation are proved here:

* `|s f(τ_j)| < |f(τ_j)| ≤ |f(z)|` on `|z| = τ_j` for `0 < s < 1`, so Rouché applies at the
  critical radius itself and `f - s f(τ_j)` has the same count `N` there as `f`;
* the boundary root of the limit is double (`level_double_at_critical`);
* the deformed level has one real root in each half of the gap
  (`exists_straddling_roots`), so the two roots straddle the critical circle.

What remains is the passage `s ↑ 1`, and it needs API that `ArgumentPrinciple` does not yet
carry: **counts at nested radii.**  `FactoredOn` gives the count for a disk, and the argument
needs to split one across an annulus — given `FactoredOn F 0 R n a G` and `FactoredOn F 0 r m b H`
with `r < R`, that `n - m` is the number of displayed roots with `r ≤ ‖a j‖`.  With that in hand
the proof closes: `F = f - f(τ_j)` has finitely many zeros in `|z| ≤ τ_j`, and by
`eq_of_level_on_sphere` the only one on the sphere is `τ_j`, so an `r < τ_j` above all the
others exists; Rouché at radius `r` transfers the count from `F_s` to `F` for `s` near `1`;
Hurwitz on a small disk about `τ_j` gives `F_s` exactly two roots there, which are the two real
straddling roots, one inside the critical circle and one outside; and the compact remainder of
the annulus is zero-free for `s` near `1`.  Hence `#(F, |z| < τ_j) = N - 1`.

`lem:infinite-levels` is a separate gap and a harder one.  Its proof runs on Hadamard
factorization for an entire function of order at most one with finitely many zeros, and the
pinned Mathlib has **no** Hadamard factorization, no order of growth for entire functions, and
no open pull request for either.  The alternative route — writing `f - a = P e^h` from a
zero-free entire function and bounding `h` — needs Borel--Carathéodory, also absent.  Neither
gap is about this paper: both are missing pieces of complex function theory upstream.

Sorry-free.
-/

open Complex Filter Metric Set Topology

namespace ExtSinc

variable {γ : ℝ} {x : ℕ → ℝ}

/-- The critical point of the `j`-th gap, as data. -/
structure GapCritical (γ : ℝ) (x : ℕ → ℝ) (j : ℕ) (τ : ℝ) : Prop where
  mem : τ ∈ Ioo (x j) (x (j + 1))
  crit : deriv (lpReal γ x) τ = 0

/-! ### Sign constancy and monotonicity on a half-gap -/

/-- A continuous function without zeros on an open interval has constant sign there. -/
private theorem sign_const_of_ne_zero {a b : ℝ} (hab : a < b) {F : ℝ → ℝ}
    (hcont : ContinuousOn F (Icc a b)) (hne : ∀ t ∈ Ioo a b, F t ≠ 0) :
    (∀ t ∈ Ioo a b, 0 < F t) ∨ (∀ t ∈ Ioo a b, F t < 0) := by
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have key : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, 0 < F s → 0 < F t := by
    intro s hs t ht hFs
    rcases lt_trichotomy (F t) 0 with hlt | heq | hgt
    · exfalso
      rcases lt_or_gt_of_ne (fun hst : t = s => by rw [hst] at hlt; linarith) with hts | hst
      · have hsub : Icc t s ⊆ Icc a b := Icc_subset_Icc ht.1.le hs.2.le
        obtain ⟨c, hc, hc0⟩ := intermediate_value_Ioo hts.le (hcont.mono hsub) ⟨hlt, hFs⟩
        exact hne c ⟨lt_trans ht.1 hc.1, lt_trans hc.2 hs.2⟩ hc0
      · have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1.le ht.2.le
        obtain ⟨c, hc, hc0⟩ := intermediate_value_Ioo' hst.le (hcont.mono hsub) ⟨hlt, hFs⟩
        exact hne c ⟨lt_trans hs.1 hc.1, lt_trans hc.2 ht.2⟩ hc0
    · exact absurd heq (hne t ht)
    · exact hgt
  rcases lt_trichotomy (F ((a + b) / 2)) 0 with hlt | heq | hgt
  · refine Or.inr fun t ht => ?_
    by_contra hcon
    have hpos : 0 < F t := lt_of_le_of_ne (not_lt.mp hcon) (Ne.symm (hne t ht))
    exact absurd (key t ht _ hm hpos) (not_lt.mpr hlt.le)
  · exact absurd heq (hne _ hm)
  · exact Or.inl fun t ht => key _ hm t ht hgt

/-- On the left half of a gap the derivative has no zero: the gap's only critical point is `τ`. -/
theorem deriv_ne_zero_left (h : IsLPOrdered γ x) {j : ℕ} {τ : ℝ} (hg : GapCritical γ x j τ)
    {t : ℝ} (ht : t ∈ Ioo (x j) τ) : deriv (lpReal γ x) t ≠ 0 := by
  intro h0
  have hmem : t ∈ Ioo (x j) (x (j + 1)) := ⟨ht.1, lt_trans ht.2 hg.mem.2⟩
  obtain ⟨σ, -, huniq⟩ := exists_unique_critical_gap h j
  have := huniq t ⟨hmem, h0⟩
  have hτ := huniq τ ⟨hg.mem, hg.crit⟩
  rw [this, hτ] at ht
  exact absurd ht.2 (lt_irrefl _)

/-- On the right half of a gap the derivative has no zero. -/
theorem deriv_ne_zero_right (h : IsLPOrdered γ x) {j : ℕ} {τ : ℝ} (hg : GapCritical γ x j τ)
    {t : ℝ} (ht : t ∈ Ioo τ (x (j + 1))) : deriv (lpReal γ x) t ≠ 0 := by
  intro h0
  have hmem : t ∈ Ioo (x j) (x (j + 1)) := ⟨lt_trans hg.mem.1 ht.1, ht.2⟩
  obtain ⟨σ, -, huniq⟩ := exists_unique_critical_gap h j
  have := huniq t ⟨hmem, h0⟩
  have hτ := huniq τ ⟨hg.mem, hg.crit⟩
  rw [this, hτ] at ht
  exact absurd ht.1 (lt_irrefl _)

/-- `deriv (lpReal)` is continuous, being itself differentiable. -/
theorem continuous_deriv_lpReal (h : IsLPData γ x) : Continuous (deriv (lpReal γ x)) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_deriv_lpReal h t).continuousAt

/-- `|f|` is strictly increasing on the closed left half `[x_j, τ]` of a gap: `f` is strictly
monotone there (the derivative keeps its sign) and vanishes at `x_j`. -/
theorem abs_lpReal_lt_left (h : IsLPOrdered γ x) {j : ℕ} {τ : ℝ} (hg : GapCritical γ x j τ)
    {s t : ℝ} (hs : s ∈ Icc (x j) τ) (ht : t ∈ Icc (x j) τ) (hst : s < t) :
    |lpReal γ x s| < |lpReal γ x t| := by
  have hzero : lpReal γ x (x j) = 0 := (lpReal_eq_zero_iff h.toIsLPData (x j)).mpr ⟨j, rfl⟩
  have hcont : ContinuousOn (lpReal γ x) (Icc (x j) τ) :=
    (continuous_lpReal h.toIsLPData).continuousOn
  have hsign := sign_const_of_ne_zero hg.mem.1
    (continuous_deriv_lpReal h.toIsLPData).continuousOn (fun u hu => deriv_ne_zero_left h hg hu)
  have hint : interior (Icc (x j) τ) = Ioo (x j) τ := interior_Icc
  rcases hsign with hpos | hneg
  · have hmono : StrictMonoOn (lpReal γ x) (Icc (x j) τ) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont (by rw [hint]; exact hpos)
    have h1 : 0 ≤ lpReal γ x s := by
      rcases eq_or_lt_of_le hs.1 with heq | hlt
      · rw [← heq, hzero]
      · exact le_of_lt (hzero ▸ hmono ⟨le_rfl, le_trans hs.1 hs.2⟩ hs hlt)
    have h2 : lpReal γ x s < lpReal γ x t := hmono hs ht hst
    rw [abs_of_nonneg h1, abs_of_nonneg (le_trans h1 h2.le)]
    exact h2
  · have hanti : StrictAntiOn (lpReal γ x) (Icc (x j) τ) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont (by rw [hint]; exact hneg)
    have h1 : lpReal γ x s ≤ 0 := by
      rcases eq_or_lt_of_le hs.1 with heq | hlt
      · rw [← heq, hzero]
      · exact le_of_lt (hzero ▸ hanti ⟨le_rfl, le_trans hs.1 hs.2⟩ hs hlt)
    have h2 : lpReal γ x t < lpReal γ x s := hanti hs ht hst
    rw [abs_of_nonpos h1, abs_of_nonpos (le_trans h2.le h1)]
    linarith

/-- `|f|` is strictly decreasing on the closed right half `[τ, x_{j+1}]` of a gap. -/
theorem abs_lpReal_lt_right (h : IsLPOrdered γ x) {j : ℕ} {τ : ℝ} (hg : GapCritical γ x j τ)
    {s t : ℝ} (hs : s ∈ Icc τ (x (j + 1))) (ht : t ∈ Icc τ (x (j + 1))) (hst : s < t) :
    |lpReal γ x t| < |lpReal γ x s| := by
  have hzero : lpReal γ x (x (j + 1)) = 0 :=
    (lpReal_eq_zero_iff h.toIsLPData (x (j + 1))).mpr ⟨j + 1, rfl⟩
  have hcont : ContinuousOn (lpReal γ x) (Icc τ (x (j + 1))) :=
    (continuous_lpReal h.toIsLPData).continuousOn
  have hsign := sign_const_of_ne_zero hg.mem.2
    (continuous_deriv_lpReal h.toIsLPData).continuousOn (fun u hu => deriv_ne_zero_right h hg hu)
  have hint : interior (Icc τ (x (j + 1))) = Ioo τ (x (j + 1)) := interior_Icc
  rcases hsign with hpos | hneg
  · have hmono : StrictMonoOn (lpReal γ x) (Icc τ (x (j + 1))) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont (by rw [hint]; exact hpos)
    have h1 : lpReal γ x t ≤ 0 := by
      rcases eq_or_lt_of_le ht.2 with heq | hlt
      · rw [heq, hzero]
      · exact le_of_lt (hzero ▸ hmono ht ⟨le_trans ht.1 ht.2, le_rfl⟩ hlt)
    have h2 : lpReal γ x s < lpReal γ x t := hmono hs ht hst
    rw [abs_of_nonpos h1, abs_of_nonpos (le_trans h2.le h1)]
    linarith
  · have hanti : StrictAntiOn (lpReal γ x) (Icc τ (x (j + 1))) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont (by rw [hint]; exact hneg)
    have h1 : 0 ≤ lpReal γ x t := by
      rcases eq_or_lt_of_le ht.2 with heq | hlt
      · rw [heq, hzero]
      · exact le_of_lt (hzero ▸ hanti ht ⟨le_trans ht.1 ht.2, le_rfl⟩ hlt)
    have h2 : lpReal γ x t < lpReal γ x s := hanti hs ht hst
    rw [abs_of_nonneg h1, abs_of_nonneg (le_trans h1 h2.le)]
    exact h2

/-! ### The modulus floor on a circle -/

/-- On `|z| = σ` the modulus of the symbol is at least its value at the real point `σ`.  This is
`cor:radial-min` with the equality case folded in. -/
theorem abs_lpReal_le_norm (h : IsLPData γ x) {σ : ℝ} (hσ : 0 < σ) {z : ℂ} (hz : ‖z‖ = σ) :
    |lpReal γ x σ| ≤ ‖lpSymbol γ x z‖ := by
  have hval : ‖lpSymbol γ x (σ : ℂ)‖ = |lpReal γ x σ| := by
    rw [← ofReal_lpReal h σ, Complex.norm_real, Real.norm_eq_abs]
  rcases eq_or_ne z (σ : ℂ) with rfl | hne
  · rw [hval]
  · rw [← hval]
    exact le_of_lt (norm_lpSymbol_radial_min h hσ hz hne)

/-! ### The boundary clause

`eq:equal-level-equal-radius` says two points of a circle with equal `|f|` are equal or
conjugate.  At the real point `R` the conjugate alternative collapses, so the level is attained
exactly once on the circle. -/

/-- **Paper §4 `thm:level-count`, boundary clause.**  The only solution of `f(z) = f(R)` on
`|z| = R` is `z = R`. -/
theorem eq_of_level_on_sphere (h : IsLPData γ x) {R : ℝ} (hR : 0 < R) {z : ℂ}
    (hz : ‖z‖ = R) (hval : lpSymbol γ x z = lpSymbol γ x (R : ℂ)) : z = (R : ℂ) := by
  have hnorm : ‖((R : ℂ))‖ = ‖z‖ := by
    rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  have hv : ‖lpSymbol γ x (R : ℂ)‖ = ‖lpSymbol γ x z‖ := by rw [hval]
  rcases eq_or_eq_conj_of_norm_eq h hnorm hv with h1 | h1
  · exact h1
  · rw [h1, Complex.conj_ofReal]

/-! ### Rouché at the auxiliary radius -/

/-- The symbol is analytic on every closed ball. -/
theorem analyticOnNhd_lpSymbol (h : IsLPData γ x) (S : Set ℂ) :
    AnalyticOnNhd ℂ (lpSymbol γ x) S :=
  fun z _ => (differentiable_lpSymbol h).analyticAt z

/-- **Paper §4 `thm:level-count`, upper branch.**  For `τ_j < r < R < x_{j+1}`, the level set of
`f(R)` and the zero set of `f` have the same count inside `|z| < r`.  The comparison is strict
because `|f|` strictly decreases on the right half of the gap, so `|f(R)| < |f(r)|`. -/
theorem exists_level_count_upper (h : IsLPOrdered γ x) {j : ℕ} {τ : ℝ} (hg : GapCritical γ x j τ)
    {R r : ℝ} (hR : R ∈ Ioo τ (x (j + 1))) (hr : r ∈ Ioo τ R) :
    ∃ (n : ℕ) (a a' : ℕ → ℂ) (G G' : ℂ → ℂ),
      FactoredOn (lpSymbol γ x) 0 r n a G ∧
      FactoredOn (fun z => lpSymbol γ x z + -((lpReal γ x R : ℝ) : ℂ)) 0 r n a' G' := by
  have hτpos : 0 < τ := lt_trans (h.pos j) hg.mem.1
  have hrpos : 0 < r := lt_trans hτpos hr.1
  refine rouche_of_analytic hrpos (analyticOnNhd_lpSymbol h.toIsLPData _)
    (analyticOnNhd_const) ?_
  intro z hz
  rw [mem_sphere_iff_norm, sub_zero] at hz
  have hlt : |lpReal γ x R| < |lpReal γ x r| :=
    abs_lpReal_lt_right h hg ⟨hr.1.le, le_trans hr.2.le hR.2.le⟩ ⟨hR.1.le, hR.2.le⟩ hr.2
  have hge : |lpReal γ x r| ≤ ‖lpSymbol γ x z‖ := abs_lpReal_le_norm h.toIsLPData hrpos hz
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
  linarith

/-- **Paper §4 `thm:level-count`, lower branch.**  For `x_j < R < ρ ≤ τ_j`, the same, with `|f|`
strictly increasing on the left half of the gap. -/
theorem exists_level_count_lower (h : IsLPOrdered γ x) {j : ℕ} {τ : ℝ} (hg : GapCritical γ x j τ)
    {R ρ : ℝ} (hR : R ∈ Ioo (x j) τ) (hρ : ρ ∈ Ioc R τ) :
    ∃ (n : ℕ) (a a' : ℕ → ℂ) (G G' : ℂ → ℂ),
      FactoredOn (lpSymbol γ x) 0 ρ n a G ∧
      FactoredOn (fun z => lpSymbol γ x z + -((lpReal γ x R : ℝ) : ℂ)) 0 ρ n a' G' := by
  have hρpos : 0 < ρ := lt_trans (lt_trans (h.pos j) hR.1) hρ.1
  refine rouche_of_analytic hρpos (analyticOnNhd_lpSymbol h.toIsLPData _)
    (analyticOnNhd_const) ?_
  intro z hz
  rw [mem_sphere_iff_norm, sub_zero] at hz
  have hlt : |lpReal γ x R| < |lpReal γ x ρ| :=
    abs_lpReal_lt_left h hg ⟨hR.1.le, hR.2.le⟩ ⟨le_trans hR.1.le hρ.1.le, hρ.2⟩ hρ.1
  have hge : |lpReal γ x ρ| ≤ ‖lpSymbol γ x z‖ := abs_lpReal_le_norm h.toIsLPData hρpos hz
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
  linarith

/-! ### The annulus is empty

Between the auxiliary radius and `R` the modulus floor still exceeds `|f(R)|`, so the count
Rouché delivered at the auxiliary radius is already the count at `R`. -/

/-- No solution of `f(z) = f(R)` with `r ≤ |z| < R`, for `τ_j < r < R < x_{j+1}`. -/
theorem no_level_in_annulus_upper (h : IsLPOrdered γ x) {j : ℕ} {τ : ℝ}
    (hg : GapCritical γ x j τ) {R r : ℝ} (hR : R ∈ Ioo τ (x (j + 1))) (hr : r ∈ Ioo τ R)
    {z : ℂ} (hz1 : r ≤ ‖z‖) (hz2 : ‖z‖ < R) :
    lpSymbol γ x z ≠ lpSymbol γ x (R : ℂ) := by
  intro hcon
  have hτpos : 0 < τ := lt_trans (h.pos j) hg.mem.1
  have hσpos : 0 < ‖z‖ := lt_of_lt_of_le (lt_trans hτpos hr.1) hz1
  have hlt : |lpReal γ x R| < |lpReal γ x ‖z‖| :=
    abs_lpReal_lt_right h hg ⟨le_trans hr.1.le hz1, le_trans hz2.le hR.2.le⟩
      ⟨hR.1.le, hR.2.le⟩ hz2
  have hge : |lpReal γ x ‖z‖| ≤ ‖lpSymbol γ x z‖ := abs_lpReal_le_norm h.toIsLPData hσpos rfl
  have hval : ‖lpSymbol γ x (R : ℂ)‖ = |lpReal γ x R| := by
    rw [← ofReal_lpReal h.toIsLPData R, Complex.norm_real, Real.norm_eq_abs]
  rw [hcon, hval] at hge
  linarith

/-- No solution of `f(z) = f(R)` with `R < |z| ≤ ρ`, for `x_j < R < ρ ≤ τ_j`. -/
theorem no_level_in_annulus_lower (h : IsLPOrdered γ x) {j : ℕ} {τ : ℝ}
    (hg : GapCritical γ x j τ) {R ρ : ℝ} (hR : R ∈ Ioo (x j) τ) (hρ : ρ ∈ Ioc R τ)
    {z : ℂ} (hz1 : R < ‖z‖) (hz2 : ‖z‖ ≤ ρ) :
    lpSymbol γ x z ≠ lpSymbol γ x (R : ℂ) := by
  intro hcon
  have hσpos : 0 < ‖z‖ := lt_trans (lt_trans (h.pos j) hR.1) hz1
  have hlt : |lpReal γ x R| < |lpReal γ x ‖z‖| :=
    abs_lpReal_lt_left h hg ⟨hR.1.le, hR.2.le⟩
      ⟨le_trans hR.1.le hz1.le, le_trans hz2 hρ.2⟩ hz1
  have hge : |lpReal γ x ‖z‖| ≤ ‖lpSymbol γ x z‖ := abs_lpReal_le_norm h.toIsLPData hσpos rfl
  have hval : ‖lpSymbol γ x (R : ℂ)‖ = |lpReal γ x R| := by
    rw [← ofReal_lpReal h.toIsLPData R, Complex.norm_real, Real.norm_eq_abs]
  rw [hcon, hval] at hge
  linarith

/-! ### The boundary root -/

/-- **Paper §4 `thm:level-count`.**  Away from the critical radius the boundary root `z = R` is
simple. -/
theorem level_simple_at_radius (h : IsLPOrdered γ x) {j : ℕ} {τ : ℝ} (hg : GapCritical γ x j τ)
    {R : ℝ} (hR : R ∈ Ioo (x j) (x (j + 1))) (hne : R ≠ τ) :
    deriv (lpReal γ x) R ≠ 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact deriv_ne_zero_left h hg ⟨hR.1, hlt⟩
  · exact deriv_ne_zero_right h hg ⟨hgt, hR.2⟩

/-- **Paper §4 `thm:level-count`.**  At the critical radius the boundary root is double: the
value and the first derivative vanish, the second does not. -/
theorem level_double_at_critical (h : IsLPOrdered γ x) {j : ℕ} {τ : ℝ}
    (hg : GapCritical γ x j τ) :
    lpReal γ x τ - lpReal γ x τ = 0 ∧ deriv (lpReal γ x) τ = 0 ∧
      deriv (deriv (lpReal γ x)) τ ≠ 0 :=
  ⟨sub_self _, hg.crit, second_deriv_ne_zero h hg.mem hg.crit⟩

/-! ### The straddling pair at the critical level

For `0 < s < 1` the deformed level `s f(τ_j)` lies strictly between `0` and `f(τ_j)`, so the
intermediate value theorem places one root in each half of the gap.  These are the two roots the
paper's deformation tracks; that they lie on opposite sides of the critical circle is what makes
one of them leave the disk. -/

/-- **Paper §4, proof of `thm:level-count`.**  For `0 < s < 1` the level `s f(τ_j)` is attained
once strictly inside each half of the gap — so the two roots straddle the critical circle. -/
theorem exists_straddling_roots (h : IsLPOrdered γ x) {j : ℕ} {τ : ℝ}
    (hg : GapCritical γ x j τ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (∃ t ∈ Ioo (x j) τ, lpReal γ x t = s * lpReal γ x τ) ∧
      ∃ t ∈ Ioo τ (x (j + 1)), lpReal γ x t = s * lpReal γ x τ := by
  have hzl : lpReal γ x (x j) = 0 := (lpReal_eq_zero_iff h.toIsLPData (x j)).mpr ⟨j, rfl⟩
  have hzr : lpReal γ x (x (j + 1)) = 0 :=
    (lpReal_eq_zero_iff h.toIsLPData (x (j + 1))).mpr ⟨j + 1, rfl⟩
  have hτne : lpReal γ x τ ≠ 0 :=
    lpReal_ne_zero h.toIsLPData (h.not_mem_of_mem_gap hg.mem)
  have hcont : ContinuousOn (lpReal γ x) (Icc (x j) τ) :=
    (continuous_lpReal h.toIsLPData).continuousOn
  have hcont' : ContinuousOn (lpReal γ x) (Icc τ (x (j + 1))) :=
    (continuous_lpReal h.toIsLPData).continuousOn
  constructor
  · rcases lt_or_gt_of_ne hτne with hneg | hpos
    · have hmem : s * lpReal γ x τ ∈ Ioo (lpReal γ x τ) (lpReal γ x (x j)) := by
        rw [hzl]
        exact ⟨by nlinarith, by nlinarith⟩
      obtain ⟨t, ht, hval⟩ := intermediate_value_Ioo' hg.mem.1.le hcont hmem
      exact ⟨t, ht, hval⟩
    · have hmem : s * lpReal γ x τ ∈ Ioo (lpReal γ x (x j)) (lpReal γ x τ) := by
        rw [hzl]
        exact ⟨by nlinarith, by nlinarith⟩
      obtain ⟨t, ht, hval⟩ := intermediate_value_Ioo hg.mem.1.le hcont hmem
      exact ⟨t, ht, hval⟩
  · rcases lt_or_gt_of_ne hτne with hneg | hpos
    · have hmem : s * lpReal γ x τ ∈ Ioo (lpReal γ x τ) (lpReal γ x (x (j + 1))) := by
        rw [hzr]
        exact ⟨by nlinarith, by nlinarith⟩
      obtain ⟨t, ht, hval⟩ := intermediate_value_Ioo hg.mem.2.le hcont' hmem
      exact ⟨t, ht, hval⟩
    · have hmem : s * lpReal γ x τ ∈ Ioo (lpReal γ x (x (j + 1))) (lpReal γ x τ) := by
        rw [hzr]
        exact ⟨by nlinarith, by nlinarith⟩
      obtain ⟨t, ht, hval⟩ := intermediate_value_Ioo' hg.mem.2.le hcont' hmem
      exact ⟨t, ht, hval⟩

/-! ### Axiom footprint -/

/-- info: 'ExtSinc.abs_lpReal_lt_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms abs_lpReal_lt_left

/-- info: 'ExtSinc.abs_lpReal_lt_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms abs_lpReal_lt_right

/-- info: 'ExtSinc.eq_of_level_on_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_of_level_on_sphere

/-- info: 'ExtSinc.exists_level_count_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_level_count_upper

/-- info: 'ExtSinc.exists_level_count_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_level_count_lower

/-- info: 'ExtSinc.no_level_in_annulus_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_level_in_annulus_upper

/-- info: 'ExtSinc.no_level_in_annulus_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_level_in_annulus_lower

/-- info: 'ExtSinc.exists_straddling_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_straddling_roots

end ExtSinc
