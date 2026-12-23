/-
# The deformation hypothesis of `eq:app-packet-extraction`, discharged

Formalizes `shields-2026-edrei-spectral-classification.tex`, Appendix A «Uniform meromorphic
Andréief and residue estimates» (`prop:app-local-extraction`, `eq:app-packet-extraction`) and
§7 (`prop:root-subset`, `eq:root-subset`).

`ResidueEval.torusIntegral_deform_andreief` moves one contour of the `k`-fold Andréief
integral out past the packet, with the other `k - 1` frozen on circles meeting no pole.  What
it needs of the frozen contours is `ResidueEval.GoodOff`; what the expansion supplies is
`Closures.MixedConfig`, the statement that each frozen contour is one of the three circles
`eq:app-packet-extraction` puts a variable on — `|t| = ρ`, `|t| = R`, or `|t - ζ i| = ε`.
Under the hypotheses of `prop:app-local-extraction` those three all meet no pole:

* `|t| = ρ` and `|t| = R` are the two boundary circles of the annulus, and the packet lists
  every zero of `H_p` in it;
* `|t - ζ i| = ε` lies inside the punctured disc isolating `ζ i`.

So `goodOff_of_mixedConfig` converts one to the other and `deformStep_andreief` discharges the
whole of `Closures.DeformStep` for the integrand of `eq:app-andreief` — not one field of it.

The outer radius is then quantified `∀ᶠ R in atTop` rather than `∀ R`, which is all the
`atTop` limit of `LocalFactor.circleIntegralPow_eq_rootTerm_sum` consumes and all that is
true: below the packet the enlarged contour separates no root from the origin and
`eq:app-packet-extraction` asserts nothing there.  Passing to `atTop` costs one strengthening
of the annulus hypothesis, from «no zero of `H_p` in the closed annulus but the packet» to
«no zero of `H_p` of modulus at least `ρ` but the packet» — which is what letting `R` grow
without bound means, and which a polynomial pencil satisfies as soon as `ζ` lists the finitely
many zeros outside the disc of radius `ρ`.

`exists_radius_circleIntegralPow_eq_rootTerm_sum` and
`exists_radius_det_staircase_eq_root_subset` are the consequences: the isolation radius is
produced rather than assumed, the small-circle evaluation and the deformation are both
theorems, and `eq:root-subset` at general rank now rests on the tail hypothesis alone.

`scripts/verify_lean_deform_andreief.py` checks the mixed configurations against the poles of
the integrand, the deformation identity at `k = 1, 2` for one and two roots, its failure at a
configuration outside `MixedConfig`, and the growth of the outer radius.

Sorry-free.
-/
import Mathlib
import EdreiClass.AndreiefRep
import EdreiClass.Closures
import EdreiClass.LocalFactor
import EdreiClass.ResidueEval

open Filter Topology Set MeasureTheory Complex
open scoped Real

namespace EdreiClass.DeformAndreief

open EdreiClass.ResidueEval

/-! ### A mixed configuration meets no pole

The three circles of `Closures.MixedConfig` are checked one at a time against the two
singularities of the Andréief integrand in a single variable: the origin, and a zero of the
pencil `H_p`. -/

/-- The starting circle `|t| = ρ` carries no pole: it misses the origin because `ρ > 0`, and
it misses the zeros of `H_p` because the packet lies strictly outside it and the annulus
carries no other zero. -/
theorem sphere_rho_no_pole {N : ℕ} {p : ℂ} {A C : Polynomial ℂ} {ζ : Fin N → ℂ} {ρ R : ℝ}
    (hρ : 0 < ρ) (hρR : ρ ≤ R) (hin : ∀ i, ρ < ‖ζ i‖ ∧ ‖ζ i‖ < R)
    (hann : ∀ z : ℂ, ρ ≤ ‖z‖ → ‖z‖ ≤ R → z ∉ Set.range ζ → (hpPoly p A C).eval z ≠ 0) :
    ∀ z ∈ Metric.sphere (0 : ℂ) |ρ|, z ≠ 0 ∧ (hpPoly p A C).eval z ≠ 0 := by
  intro z hz
  rw [Metric.mem_sphere, dist_zero_right, abs_of_pos hρ] at hz
  refine ⟨fun h => by rw [h, norm_zero] at hz; exact hρ.ne hz, hann z hz.ge ?_ ?_⟩
  · rw [hz]; exact hρR
  · rintro ⟨i, hi⟩
    rw [← hi] at hz
    exact absurd hz (hin i).1.ne'

/-- The enlarged circle `|t| = R` carries no pole, for the same two reasons read at the outer
boundary of the annulus. -/
theorem sphere_R_no_pole {N : ℕ} {p : ℂ} {A C : Polynomial ℂ} {ζ : Fin N → ℂ} {ρ R : ℝ}
    (hρ : 0 < ρ) (hρR : ρ ≤ R) (hin : ∀ i, ρ < ‖ζ i‖ ∧ ‖ζ i‖ < R)
    (hann : ∀ z : ℂ, ρ ≤ ‖z‖ → ‖z‖ ≤ R → z ∉ Set.range ζ → (hpPoly p A C).eval z ≠ 0) :
    ∀ z ∈ Metric.sphere (0 : ℂ) |R|, z ≠ 0 ∧ (hpPoly p A C).eval z ≠ 0 := by
  have hR : 0 < R := hρ.trans_le hρR
  intro z hz
  rw [Metric.mem_sphere, dist_zero_right, abs_of_pos hR] at hz
  refine ⟨fun h => by rw [h, norm_zero] at hz; exact hR.ne hz, hann z ?_ hz.le ?_⟩
  · rw [hz]; exact hρR
  · rintro ⟨i, hi⟩
    rw [← hi] at hz
    exact absurd hz (hin i).2.ne

/-- A small circle about a root carries no pole: it sits inside the punctured disc isolating
that root, and misses the root itself because `ε > 0`. -/
theorem sphere_eps_no_pole {N : ℕ} {p : ℂ} {A C : Polynomial ℂ} {ζ : Fin N → ℂ} {ε δ : ℝ}
    (hε : 0 < ε) (hεδ : ε < δ)
    (hiso : ∀ i : Fin N, ∀ z ∈ Metric.ball (ζ i) δ, z ≠ ζ i →
      z ≠ 0 ∧ (hpPoly p A C).eval z ≠ 0) (i : Fin N) :
    ∀ z ∈ Metric.sphere (ζ i) |ε|, z ≠ 0 ∧ (hpPoly p A C).eval z ≠ 0 := by
  intro z hz
  rw [Metric.mem_sphere, abs_of_pos hε] at hz
  refine hiso i z (Metric.mem_ball.mpr (hz.trans_lt hεδ)) ?_
  intro h; rw [h, dist_self] at hz; exact hε.ne hz

/-- **The frozen contours of the expansion meet no pole.**  A `Closures.MixedConfig` puts every
contour on one of the three circles above, so the `k - 1` contours a one-variable deformation
holds fixed satisfy `ResidueEval.GoodOff` whichever variable is moving. -/
theorem goodOff_of_mixedConfig {k N : ℕ} {p : ℂ} {A C : Polynomial ℂ} {ζ : Fin N → ℂ}
    {ρ R ε δ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) (hε : 0 < ε) (hεδ : ε < δ)
    (hin : ∀ i, ρ < ‖ζ i‖ ∧ ‖ζ i‖ < R)
    (hann : ∀ z : ℂ, ρ ≤ ‖z‖ → ‖z‖ ≤ R → z ∉ Set.range ζ → (hpPoly p A C).eval z ≠ 0)
    (hiso : ∀ i : Fin N, ∀ z ∈ Metric.ball (ζ i) δ, z ≠ ζ i →
      z ≠ 0 ∧ (hpPoly p A C).eval z ≠ 0)
    {a : Fin k} {c : Fin k → ℂ} {r : Fin k → ℝ}
    (hmix : Closures.MixedConfig ζ ρ R ε c r) :
    GoodOff p A C a c r := by
  intro b _ z hz
  rcases hmix b with ⟨hcb, hrb⟩ | ⟨hcb, hrb⟩ | ⟨i, hcb, hrb⟩
  · rw [hcb, hrb] at hz; exact sphere_rho_no_pole hρ hρR hin hann z hz
  · rw [hcb, hrb] at hz; exact sphere_R_no_pole hρ hρR hin hann z hz
  · rw [hcb, hrb] at hz; exact sphere_eps_no_pole hε hεδ hiso i z hz

/-! ### `Closures.DeformStep`, discharged -/

/-- **`eq:app-packet-extraction` at every configuration the expansion reaches.**  The whole of
`Closures.DeformStep` for the integrand of `eq:app-andreief`, under the hypotheses of
`prop:app-local-extraction`: the packet `ζ` lists distinct simple zeros of `H_p` lying strictly
between the two contours, `H_p` has no other zero in the closed annulus, and each root is
isolated in a disc of radius above `ε`.

Nonvanishing of the roots is not a hypothesis: `hin` places them outside the circle of radius
`ρ > 0`. -/
theorem deformStep_andreief {k N : ℕ} {p : ℂ} {A C : Polynomial ℂ} (m : ℤ) {ζ : Fin N → ℂ}
    {ρ R ε δ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) (hε : 0 < ε) (hεδ : ε < δ)
    (hζinj : Function.Injective ζ) (hin : ∀ i, ρ < ‖ζ i‖ ∧ ‖ζ i‖ < R)
    (hroot : ∀ i, (hpPoly p A C).eval (ζ i) = 0)
    (hd0 : ∀ i, (hpPoly p A C).derivative.eval (ζ i) ≠ 0)
    (hann : ∀ z : ℂ, ρ ≤ ‖z‖ → ‖z‖ ≤ R → z ∉ Set.range ζ → (hpPoly p A C).eval z ≠ 0)
    (hiso : ∀ i : Fin N, ∀ z ∈ Metric.ball (ζ i) δ, z ≠ ζ i →
      z ≠ 0 ∧ (hpPoly p A C).eval z ≠ 0) :
    Closures.DeformStep (fun t : Fin k → ℂ => vandermondeProd t ^ 2
      * ∏ b, t b ^ m * pencilSymbol p A C (t b)) ζ ρ R ε := by
  have hζ0 : ∀ i, ζ i ≠ 0 := by
    intro i h
    have := (hin i).1
    rw [h, norm_zero] at this
    exact absurd this (not_lt.mpr hρ.le)
  cases k with
  | zero => intro a; exact a.elim0
  | succ n =>
    intro a c r hmix hc hr
    exact torusIntegral_deform_andreief m a hρ hρR hε hεδ hc hr
      (goodOff_of_mixedConfig hρ hρR hε hεδ hin hann hiso hmix)
      hζinj hin hζ0 hroot hd0 hann hiso

/-- **The deformation at all large enough outer radii.**  `hann` is now read over the whole
region `‖z‖ ≥ ρ` rather than over one annulus, which is the hypothesis that lets `R` grow:
`ζ` lists every zero of `H_p` outside the disc of radius `ρ`. -/
theorem eventually_deformStep_andreief {k N : ℕ} {p : ℂ} {A C : Polynomial ℂ} (m : ℤ)
    {ζ : Fin N → ℂ} {ρ ε δ : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) (hεδ : ε < δ)
    (hζinj : Function.Injective ζ) (hout : ∀ i, ρ < ‖ζ i‖)
    (hroot : ∀ i, (hpPoly p A C).eval (ζ i) = 0)
    (hd0 : ∀ i, (hpPoly p A C).derivative.eval (ζ i) ≠ 0)
    (hann : ∀ z : ℂ, ρ ≤ ‖z‖ → z ∉ Set.range ζ → (hpPoly p A C).eval z ≠ 0)
    (hiso : ∀ i : Fin N, ∀ z ∈ Metric.ball (ζ i) δ, z ≠ ζ i →
      z ≠ 0 ∧ (hpPoly p A C).eval z ≠ 0) :
    ∀ᶠ R : ℝ in atTop, Closures.DeformStep (fun t : Fin k → ℂ => vandermondeProd t ^ 2
      * ∏ b, t b ^ m * pencilSymbol p A C (t b)) ζ ρ R ε := by
  have hlarge : ∀ᶠ R : ℝ in atTop, ∀ i : Fin N, ‖ζ i‖ < R :=
    Filter.eventually_all.mpr fun i => eventually_gt_atTop _
  filter_upwards [eventually_ge_atTop ρ, hlarge] with R hρR hlt
  exact deformStep_andreief m hρ hρR hε hεδ hζinj (fun i => ⟨hout i, hlt i⟩) hroot hd0
    (fun z hz _ hzr => hann z hz hzr) hiso

/-- **The isolation radius is produced, not assumed.**  For a nonzero polynomial pencil the
zeros are finite in number, so `ResidueEval.exists_uniform_isolation_radius` supplies one
radius serving the whole packet, and every small circle below it carries the deformation. -/
theorem exists_radius_eventually_deformStep {k N : ℕ} {p : ℂ} {A C : Polynomial ℂ} (m : ℤ)
    {ζ : Fin N → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hH0 : hpPoly p A C ≠ 0)
    (hζinj : Function.Injective ζ) (hout : ∀ i, ρ < ‖ζ i‖)
    (hroot : ∀ i, (hpPoly p A C).eval (ζ i) = 0)
    (hd0 : ∀ i, (hpPoly p A C).derivative.eval (ζ i) ≠ 0)
    (hann : ∀ z : ℂ, ρ ≤ ‖z‖ → z ∉ Set.range ζ → (hpPoly p A C).eval z ≠ 0) :
    ∃ δ₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < δ₀ →
      ∀ᶠ R : ℝ in atTop, Closures.DeformStep (fun t : Fin k → ℂ => vandermondeProd t ^ 2
        * ∏ b, t b ^ m * pencilSymbol p A C (t b)) ζ ρ R ε := by
  obtain ⟨δ₀, hδ₀, hiso⟩ := exists_uniform_isolation_radius hH0 ζ
  exact ⟨δ₀, hδ₀, fun ε hε hεδ =>
    eventually_deformStep_andreief m hρ hε hεδ hζinj hout hroot hd0 hann fun i => hiso i⟩

/-! ### `hres` of `eq:root-subset`, resting on the tail alone

`LocalFactor.circleIntegralPow_eq_rootTerm_sum` reduced the residue evaluation of
`AndreiefRep.det_staircase_eq_root_subset` to three inputs.  `ResidueEval` discharged the
small-circle evaluation, and the deformation is discharged above, so the tail is the only one
left. -/

/-- **The residue evaluation, from the tail alone.**  Every small enough radius `ε` serves,
and at each of them the outer terms vanishing as the contour grows is the last hypothesis. -/
theorem exists_radius_circleIntegralPow_eq_rootTerm_sum {k N : ℕ} (n : ℤ) {p : ℂ}
    {A C : Polynomial ℂ} {ρ : ℝ} {ζ : Fin N → ℂ}
    (hρ : 0 < ρ) (hH0 : hpPoly p A C ≠ 0) (hζinj : Function.Injective ζ)
    (hout : ∀ i, ρ < ‖ζ i‖) (hroot : ∀ i, (hpPoly p A C).eval (ζ i) = 0)
    (hCne : ∀ i, C.eval (ζ i) ≠ 0)
    (hd0 : ∀ i, (hpPoly p A C).derivative.eval (ζ i) ≠ 0)
    (hann : ∀ z : ℂ, ρ ≤ ‖z‖ → z ∉ Set.range ζ → (hpPoly p A C).eval z ≠ 0) :
    ∃ δ₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < δ₀ →
      Tendsto (fun R : ℝ =>
          ∑ s ∈ Finset.univ \ Finset.univ.map (Closures.allResidueEmbedding k N),
            Closures.mixSign s * ∯ t in T((Closures.mixCentre ζ s : Fin k → ℂ),
                (Closures.mixRadius ρ R ε s : Fin k → ℝ)),
              vandermondeProd t ^ 2 * ∏ a, t a ^ (-n - (k : ℤ)) * pencilSymbol p A C (t a))
        atTop (𝓝 0) →
      circleIntegralPow k ρ (fun t => vandermondeProd t ^ 2
          * ∏ a, t a ^ (-n - (k : ℤ)) * pencilSymbol p A C (t a))
        = (-1) ^ k * (2 * π * I) ^ k * (Nat.factorial k : ℂ)
          * ∑ s ∈ increasingSelections k N, LocalFactor.rootTerm n p A C ζ s := by
  have hζ0 : ∀ i, ζ i ≠ 0 := by
    intro i h
    have := hout i
    rw [h, norm_zero] at this
    exact absurd this (not_lt.mpr hρ.le)
  obtain ⟨δ₀, hδ₀, hiso⟩ := exists_uniform_isolation_radius hH0 ζ
  refine ⟨δ₀, hδ₀, fun ε hε hεδ htail => ?_⟩
  exact circleIntegralPow_eq_rootTerm_sum_of_isolated (δ := fun _ => δ₀) hε (fun _ => hεδ)
    hζ0 hroot hCne hd0 (fun i => hiso i)
    (eventually_deformStep_andreief _ hρ hε hεδ hζinj hout hroot hd0 hann fun i => hiso i)
    htail

/-- **`eq:root-subset` at general rank, from the tail alone.**  `prop:root-subset` with its
residue hypothesis replaced by the single contour input that is still open: the terms leaving
at least one variable on the outer contour vanish as that contour grows. -/
theorem exists_radius_det_staircase_eq_root_subset {k N : ℕ} (n : ℤ) {p : ℂ}
    {A C : Polynomial ℂ} {ρ : ℝ} {ζ : Fin N → ℂ} {D : ℂ}
    (hρ : 0 < ρ) (hH0 : hpPoly p A C ≠ 0) (hζinj : Function.Injective ζ)
    (hout : ∀ i, ρ < ‖ζ i‖) (hroot : ∀ i, (hpPoly p A C).eval (ζ i) = 0)
    (hCne : ∀ i, C.eval (ζ i) ≠ 0)
    (hd0 : ∀ i, (hpPoly p A C).derivative.eval (ζ i) ≠ 0)
    (hann : ∀ z : ℂ, ρ ≤ ‖z‖ → z ∉ Set.range ζ → (hpPoly p A C).eval z ≠ 0)
    (hand : D = (-1) ^ (k * (k - 1) / 2) / ((Nat.factorial k : ℂ) * (2 * π * I) ^ k)
        * circleIntegralPow k ρ (fun t => vandermondeProd t ^ 2
            * ∏ a, t a ^ (-n - (k : ℤ)) * pencilSymbol p A C (t a))) :
    ∃ δ₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < δ₀ →
      Tendsto (fun R : ℝ =>
          ∑ s ∈ Finset.univ \ Finset.univ.map (Closures.allResidueEmbedding k N),
            Closures.mixSign s * ∯ t in T((Closures.mixCentre ζ s : Fin k → ℂ),
                (Closures.mixRadius ρ R ε s : Fin k → ℝ)),
              vandermondeProd t ^ 2 * ∏ a, t a ^ (-n - (k : ℤ)) * pencilSymbol p A C (t a))
        atTop (𝓝 0) →
      D = ∑ s ∈ increasingSelections k N,
            amplitude p A C (ζ ∘ s) * packetProduct (ζ ∘ s) ^ (-n) := by
  have hζ0 : ∀ i, ζ i ≠ 0 := by
    intro i h
    have := hout i
    rw [h, norm_zero] at this
    exact absurd this (not_lt.mpr hρ.le)
  obtain ⟨δ₀, hδ₀, hiso⟩ := exists_uniform_isolation_radius hH0 ζ
  refine ⟨δ₀, hδ₀, fun ε hε hεδ htail => ?_⟩
  exact det_staircase_eq_root_subset_of_isolated n (δ := fun _ => δ₀) hε (fun _ => hεδ)
    hζ0 hroot hCne hd0 (fun i => hiso i) hand
    (eventually_deformStep_andreief _ hρ hε hεδ hζinj hout hroot hd0 hann fun i => hiso i)
    htail

/-! ### The tail of `eq:app-packet-extraction`

The last contour input `LocalFactor.circleIntegralPow_eq_rootTerm_sum` carries is `htail`: the
selections leaving at least one variable on the enlarged contour contribute nothing as that
contour grows.  The estimate below is the crude one — the enlarged contour has length `2πR`,
every coordinate on the mixed torus has modulus at most `R`, so the Vandermonde square is at
most `(2R)^{k(k-1)}` there, and each variable left outside carries `‖t^m‖ = R^m` against a
bounded symbol.  The terms are then `O(R^{k(k-1)+1+m})`, and the hypothesis is the strict
inequality on that exponent.

The strict inequality cannot be dropped.  At `k = 1`, `A = C` and `m = -1` the symbol is
identically `1` and the single tail term is `∮_{|t|=R} t^{-1} dt = 2πi` at every `R`, so the
tail does not vanish; the exponent there is `0 + 1 + (-1) = 0`, exactly the boundary the
hypothesis excludes.  The *threshold* is another matter: `(2R)^{k(k-1)}` bounds the Vandermonde
square by treating every pair of coordinates as if both sat on the outer contour, where a
selection leaving `ℓ` of them there gains only `R^{ℓ(2k-ℓ-1)}`.  So the hypothesis is tight at
`k = 1` and merely sufficient beyond it. -/

/-- The number of factors of `Δ(t) = ∏_{a<b}(t_b - t_a)`, one per pair `a < b`. -/
def vandermondeExponent (k : ℕ) : ℕ := ∑ a : Fin k, (Finset.Ioi a).card

theorem two_mul_vandermondeExponent (k : ℕ) :
    2 * vandermondeExponent k = k * (k - 1) := by
  have hrefl : ∑ j ∈ Finset.range k, (k - 1 - j) = ∑ j ∈ Finset.range k, j :=
    Finset.sum_range_reflect (fun i => i) k
  rw [vandermondeExponent]
  simp only [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => k - 1 - i) k, hrefl, mul_comm,
    Finset.sum_range_id_mul_two k]

/-- **The Andréief integrand on the torus of a selection.**  Every coordinate has modulus at
most `R`, which bounds the Vandermonde square; the coordinates left on the outer contour carry
`R^m` against the symbol bound `M`, and each coordinate on a small circle carries the bound
`K` the circle itself supplies. -/
theorem norm_andreief_le_on_mixTorus {k N : ℕ} {m : ℤ} {p : ℂ} {A C : Polynomial ℂ}
    {ζ : Fin N → ℂ} {ε R R₁ K M : ℝ} {s : Closures.Selection k N} {t : Fin k → ℂ}
    (hR : 0 ≤ R) (hRR₁ : R₁ ≤ R) (hζ : ∀ i, ‖ζ i‖ + ε ≤ R)
    (hK : ∀ i : Fin N, ∀ z ∈ Metric.sphere (ζ i) ε, ‖z ^ m * pencilSymbol p A C z‖ ≤ K)
    (hM : ∀ z : ℂ, R₁ ≤ ‖z‖ → ‖pencilSymbol p A C z‖ ≤ M)
    (hmem : ∀ a, t a ∈ Metric.sphere ((s a).elim 0 ζ) ((s a).elim R fun _ => ε)) :
    ‖vandermondeProd t ^ 2 * ∏ a, t a ^ m * pencilSymbol p A C (t a)‖
      ≤ (2 * R) ^ (2 * vandermondeExponent k)
        * ∏ a, (s a).elim (R ^ m * M) fun _ => K := by
  have hnorm : ∀ a, ‖t a‖ ≤ R := by
    intro a
    have hm := hmem a
    cases hsa : s a with
    | none =>
      rw [hsa] at hm
      have : dist (t a) (0 : ℂ) = R := hm
      rw [dist_zero_right] at this
      exact this.le
    | some i =>
      rw [hsa] at hm
      have hd : dist (t a) (ζ i) = ε := hm
      rw [dist_eq_norm] at hd
      have := norm_sub_norm_le (t a) (ζ i)
      rw [hd] at this
      linarith [hζ i]
  have hvand : ‖vandermondeProd t‖ ≤ (2 * R) ^ vandermondeExponent k := by
    rw [vandermondeProd, norm_prod]
    calc ∏ a : Fin k, ‖∏ b ∈ Finset.Ioi a, (t b - t a)‖
        ≤ ∏ a : Fin k, (2 * R) ^ (Finset.Ioi a).card := by
          refine Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) fun a _ => ?_
          rw [norm_prod, ← Finset.prod_const]
          refine Finset.prod_le_prod₀ (fun b _ => norm_nonneg _) fun b _ => ?_
          calc ‖t b - t a‖ ≤ ‖t b‖ + ‖t a‖ := norm_sub_le _ _
            _ ≤ R + R := add_le_add (hnorm b) (hnorm a)
            _ = 2 * R := by ring
      _ = (2 * R) ^ vandermondeExponent k :=
          Finset.prod_pow_eq_pow_sum _ _ _
  have hsq : ‖vandermondeProd t‖ ^ 2 ≤ (2 * R) ^ (2 * vandermondeExponent k) := by
    calc ‖vandermondeProd t‖ ^ 2
        ≤ ((2 * R) ^ vandermondeExponent k) ^ 2 := by
          exact pow_le_pow_left₀ (norm_nonneg _) hvand 2
      _ = (2 * R) ^ (2 * vandermondeExponent k) := by
          rw [← pow_mul, Nat.mul_comm]
  have hprod : (∏ a, ‖t a ^ m * pencilSymbol p A C (t a)‖)
      ≤ ∏ a, (s a).elim (R ^ m * M) fun _ => K := by
    refine Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) fun a _ => ?_
    have hm := hmem a
    cases hsa : s a with
    | none =>
      rw [hsa] at hm
      have hta : ‖t a‖ = R := by
        have : dist (t a) (0 : ℂ) = R := hm
        rwa [dist_zero_right] at this
      change ‖t a ^ m * pencilSymbol p A C (t a)‖ ≤ R ^ m * M
      rw [norm_mul, norm_zpow, hta]
      exact mul_le_mul_of_nonneg_left (hM _ (by rw [hta]; exact hRR₁)) (zpow_nonneg hR _)
    | some i =>
      rw [hsa] at hm
      exact hK i (t a) hm
  rw [norm_mul, norm_pow, norm_prod]
  exact mul_le_mul hsq hprod (Finset.prod_nonneg fun a _ => norm_nonneg _)
    (pow_nonneg (by linarith) _)

/-- **`htail` at general rank.**  Every selection outside the all-residue image leaves a
variable on the circle of radius `R`, and `Closures.exists_none_of_not_allResidue` names one;
that variable alone supplies the decay, the remaining `k - 1` being bounded uniformly in `R`.

The two symbol bounds are the ones the two kinds of contour need: `hM`, that the symbol is
bounded outside a disc — which holds exactly when `deg C ≤ deg H_p` — and `hK`, that the
integrand's one-variable factor is bounded on each small circle, which holds because the circle
is compact and misses the poles. -/
theorem tendsto_tail_andreief {k N : ℕ} {m : ℤ} {p : ℂ} {A C : Polynomial ℂ} {ρ ε : ℝ}
    {ζ : Fin N → ℂ} {K M R₁ : ℝ} (hε : 0 < ε) (hR₁ : 0 < R₁) (hK0 : 0 ≤ K)
    (hK : ∀ i : Fin N, ∀ z ∈ Metric.sphere (ζ i) ε, ‖z ^ m * pencilSymbol p A C z‖ ≤ K)
    (hM : ∀ z : ℂ, R₁ ≤ ‖z‖ → ‖pencilSymbol p A C z‖ ≤ M)
    (hdeg : ((k * (k - 1) : ℕ) : ℤ) + 1 + m < 0) :
    Tendsto (fun R : ℝ =>
        ∑ s ∈ Finset.univ \ Finset.univ.map (Closures.allResidueEmbedding k N),
          Closures.mixSign s * ∯ t in T((Closures.mixCentre ζ s : Fin k → ℂ),
              (Closures.mixRadius ρ R ε s : Fin k → ℝ)),
            vandermondeProd t ^ 2 * ∏ a, t a ^ m * pencilSymbol p A C (t a))
      atTop (𝓝 0) := by
  classical
  set P : ℕ := vandermondeExponent k with hPdef
  have h2P : ((2 * P : ℕ) : ℤ) + 1 + m < 0 := by
    rw [hPdef, two_mul_vandermondeExponent k]; exact hdeg
  have h1m : (1 : ℤ) + m < 0 := by
    have : (0 : ℤ) ≤ ((2 * P : ℕ) : ℤ) := Int.natCast_nonneg _
    linarith
  have hM0 : 0 ≤ M := by
    refine le_trans (norm_nonneg _) (hM (R₁ : ℂ) ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg hR₁.le]
  set V : ℝ := max 1 (ε * K) with hVdef
  have hV1 : (1 : ℝ) ≤ V := le_max_left _ _
  have hVmax : ε * K ≤ V := le_max_right _ _
  have hV0 : (0 : ℝ) ≤ V := le_trans zero_le_one hV1
  set Cst : ℝ := (2 * π) ^ k * 2 ^ (2 * P) * M * V ^ (k - 1) with hCstdef
  have hCst0 : 0 ≤ Cst := by
    refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) hM0) (pow_nonneg hV0 _)
    · positivity
    · positivity
  have he1 : ∀ᶠ R : ℝ in atTop, R ^ (1 + m) * M ≤ 1 := by
    have ht : Tendsto (fun R : ℝ => R ^ (1 + m) * M) atTop (𝓝 (0 * M)) :=
      (tendsto_zpow_atTop_zero h1m).mul_const M
    rw [zero_mul] at ht
    exact (Filter.Tendsto.eventually_lt_const (by norm_num : (0 : ℝ) < 1) ht).mono
      fun R h => h.le
  have he2 : ∀ᶠ R : ℝ in atTop, ∀ i : Fin N, ‖ζ i‖ + ε ≤ R :=
    Filter.eventually_all.mpr fun i => eventually_ge_atTop _
  have key : ∀ s ∈ Finset.univ \ Finset.univ.map (Closures.allResidueEmbedding k N),
      Tendsto (fun R : ℝ => Closures.mixSign s * ∯ t in T((Closures.mixCentre ζ s : Fin k → ℂ),
          (Closures.mixRadius ρ R ε s : Fin k → ℝ)),
        vandermondeProd t ^ 2 * ∏ a, t a ^ m * pencilSymbol p A C (t a)) atTop (𝓝 0) := by
    intro s hs
    obtain ⟨a₀, ha₀⟩ := Closures.exists_none_of_not_allResidue (Finset.mem_sdiff.mp hs).2
    have hcore : Tendsto (fun R : ℝ => ∯ t in T((Closures.mixCentre ζ s : Fin k → ℂ),
        (Closures.mixRadius ρ R ε s : Fin k → ℝ)),
          vandermondeProd t ^ 2 * ∏ a, t a ^ m * pencilSymbol p A C (t a))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm'
        (a := fun R : ℝ => Cst * R ^ (((2 * P : ℕ) : ℤ) + 1 + m)) ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop R₁, he2, he1]
          with R hR0 hRR₁ hRζ hR1
        rw [Closures.mixCentre_full, Closures.mixRadius_full]
        -- the radii are their own absolute values
        have hrabs : ∀ a : Fin k, |(s a).elim R fun _ => ε| = (s a).elim R fun _ => ε := by
          intro a
          cases s a with
          | none => exact abs_of_nonneg hR0.le
          | some i => exact abs_of_nonneg hε.le
        have hbound : ∀ θ : Fin k → ℝ,
            ‖(fun t : Fin k → ℂ => vandermondeProd t ^ 2
                * ∏ a, t a ^ m * pencilSymbol p A C (t a))
              (torusMap (fun a => (s a).elim 0 ζ) (fun a => (s a).elim R fun _ => ε) θ)‖
              ≤ (2 * R) ^ (2 * P) * ∏ a, (s a).elim (R ^ m * M) fun _ => K := by
          intro θ
          refine norm_andreief_le_on_mixTorus hR0.le hRR₁ hRζ hK hM fun a => ?_
          have hsph := circleMap_mem_sphere' ((s a).elim 0 ζ)
            ((s a).elim R fun _ => ε) (θ a)
          rw [hrabs a] at hsph
          rw [torusMap_apply']
          exact hsph
        refine (norm_torusIntegral_le_of_norm_le_const hbound).trans ?_
        -- collect the two products into one, then split off the outer variable `a₀`
        set w : Fin k → ℝ := fun a =>
          ((s a).elim R fun _ => ε) * ((s a).elim (R ^ m * M) fun _ => K) with hwdef
        have hwval : ∀ a : Fin k,
            w a = ((s a).elim R fun _ => ε) * ((s a).elim (R ^ m * M) fun _ => K) := by
          intro a; rw [hwdef]
        have hRm : R * (R ^ m * M) = R ^ (1 + m) * M := by
          rw [zpow_add₀ hR0.ne' 1 m, zpow_one]; ring
        have hwprod : (∏ a, |(s a).elim R fun _ => ε|)
            * ∏ a, ((s a).elim (R ^ m * M) fun _ => K) = ∏ a, w a := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun a _ => by rw [hrabs a, hwval a]
        have hw0 : ∀ a, 0 ≤ w a := by
          intro a
          rw [hwval a]
          cases s a with
          | none => exact mul_nonneg hR0.le (mul_nonneg (zpow_nonneg hR0.le _) hM0)
          | some i => exact mul_nonneg hε.le hK0
        have hwV : ∀ a, w a ≤ V := by
          intro a
          rw [hwval a]
          cases s a with
          | none =>
            change R * (R ^ m * M) ≤ V
            rw [hRm]; exact le_trans hR1 hV1
          | some i => exact hVmax
        have hwa₀ : w a₀ = R ^ (1 + m) * M := by
          rw [hwval a₀, ha₀]; exact hRm
        have hsplit : (∏ a, w a) ≤ (R ^ (1 + m) * M) * V ^ (k - 1) := by
          rw [← Finset.mul_prod_erase Finset.univ w (Finset.mem_univ a₀), hwa₀]
          refine mul_le_mul_of_nonneg_left ?_ (by rw [← hwa₀]; exact hw0 a₀)
          have hcard : (Finset.univ.erase a₀).card = k - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ,
              Fintype.card_fin]
          calc ∏ a ∈ Finset.univ.erase a₀, w a
              ≤ ∏ _a ∈ Finset.univ.erase a₀, V :=
                Finset.prod_le_prod₀ (fun a _ => hw0 a) fun a _ => hwV a
            _ = V ^ (k - 1) := by rw [Finset.prod_const, hcard]
        -- assemble
        have hstep : ((2 * π) ^ k * ∏ a, |(s a).elim R fun _ => ε|)
              * ((2 * R) ^ (2 * P) * ∏ a, ((s a).elim (R ^ m * M) fun _ => K))
            = (2 * π) ^ k * (2 * R) ^ (2 * P) * ∏ a, w a := by
          rw [← hwprod]; ring
        rw [hstep]
        have hpos : (0 : ℝ) ≤ (2 * π) ^ k * (2 * R) ^ (2 * P) := by positivity
        refine le_trans (mul_le_mul_of_nonneg_left hsplit hpos) ?_
        have hRz : (R : ℝ) ^ (2 * P) = R ^ ((2 * P : ℕ) : ℤ) := (zpow_natCast R (2 * P)).symm
        have hcomb : R ^ ((2 * P : ℕ) : ℤ) * R ^ (1 + m) = R ^ (((2 * P : ℕ) : ℤ) + 1 + m) := by
          rw [← zpow_add₀ hR0.ne', add_assoc]
        have hmulpow : (2 * R) ^ (2 * P) = 2 ^ (2 * P) * R ^ (2 * P) := mul_pow 2 R (2 * P)
        refine le_of_eq ?_
        calc (2 * π) ^ k * (2 * R) ^ (2 * P) * (R ^ (1 + m) * M * V ^ (k - 1))
            = ((2 * π) ^ k * 2 ^ (2 * P) * M * V ^ (k - 1))
                * (R ^ ((2 * P : ℕ) : ℤ) * R ^ (1 + m)) := by rw [hmulpow, hRz]; ring
          _ = Cst * R ^ (((2 * P : ℕ) : ℤ) + 1 + m) := by rw [hcomb]
      · simpa using (tendsto_zpow_atTop_zero h2P).const_mul Cst
    simpa using hcore.const_mul (Closures.mixSign s)
  simpa using tendsto_finsetSum _ key

/-- **The small-circle bound is a theorem.**  A circle about an isolated root is compact and
misses both the origin and every zero of `H_p`, so the one-variable factor of the Andréief
integrand is continuous on it and therefore bounded.  One constant serves the whole packet. -/
theorem exists_bound_smallCircle {N : ℕ} {p : ℂ} {A C : Polynomial ℂ} {ζ : Fin N → ℂ}
    {ε δ : ℝ} (m : ℤ) (hε : 0 < ε) (hεδ : ε < δ)
    (hiso : ∀ i : Fin N, ∀ z ∈ Metric.ball (ζ i) δ, z ≠ ζ i →
      z ≠ 0 ∧ (hpPoly p A C).eval z ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i : Fin N, ∀ z ∈ Metric.sphere (ζ i) ε,
      ‖z ^ m * pencilSymbol p A C z‖ ≤ K := by
  classical
  have hcont : ∀ i : Fin N, ContinuousOn (fun z : ℂ => z ^ m * pencilSymbol p A C z)
      (Metric.sphere (ζ i) |ε|) := by
    intro i
    refine (continuousOn_kernelFactor 0 m hε hεδ (hiso i)).congr fun z _ => ?_
    rw [kernelFactor, pow_zero, one_mul]
  have hb : ∀ i : Fin N, ∃ b : ℝ, ∀ z ∈ Metric.sphere (ζ i) |ε|,
      ‖z ^ m * pencilSymbol p A C z‖ ≤ b := fun i =>
    (isCompact_sphere (ζ i) |ε|).exists_bound_of_continuousOn (hcont i)
  choose b hbb using hb
  refine ⟨∑ i : Fin N, max (b i) 0, Finset.sum_nonneg fun i _ => le_max_right _ _, ?_⟩
  intro i z hz
  rw [← abs_of_pos hε] at hz
  refine le_trans (hbb i z hz) (le_trans (le_max_left (b i) (0 : ℝ)) ?_)
  exact Finset.single_le_sum (f := fun j => max (b j) (0 : ℝ))
    (fun j _ => le_max_right _ _) (Finset.mem_univ i)

/-- **`eq:root-subset` at general rank, with no contour hypothesis left in the type.**  The
deformation, the per-assignment small-circle evaluation and the tail are all theorems now, and
what remains are hypotheses about the pencil and about the order.

`hM` says the symbol is bounded outside a disc, which holds exactly when `deg C ≤ deg H_p`;
`horder` is the tail exponent condition, which reads `n > (k-1)^2`.  The inequality is strict
for a reason — at `k = 1` and `n = 0` with `A = C` the tail is `2πi` at every outer radius — but
the threshold itself is sufficient rather than sharp for `k ≥ 2`. -/
theorem exists_radius_det_staircase_eq_root_subset_of_order {k N : ℕ} (n : ℤ) {p : ℂ}
    {A C : Polynomial ℂ} {ρ M R₁ : ℝ} {ζ : Fin N → ℂ} {D : ℂ}
    (hρ : 0 < ρ) (hR₁ : 0 < R₁) (hH0 : hpPoly p A C ≠ 0) (hζinj : Function.Injective ζ)
    (hout : ∀ i, ρ < ‖ζ i‖) (hroot : ∀ i, (hpPoly p A C).eval (ζ i) = 0)
    (hCne : ∀ i, C.eval (ζ i) ≠ 0)
    (hd0 : ∀ i, (hpPoly p A C).derivative.eval (ζ i) ≠ 0)
    (hann : ∀ z : ℂ, ρ ≤ ‖z‖ → z ∉ Set.range ζ → (hpPoly p A C).eval z ≠ 0)
    (hM : ∀ z : ℂ, R₁ ≤ ‖z‖ → ‖pencilSymbol p A C z‖ ≤ M)
    (horder : ((k * (k - 1) : ℕ) : ℤ) + 1 + (-n - (k : ℤ)) < 0)
    (hand : D = (-1) ^ (k * (k - 1) / 2) / ((Nat.factorial k : ℂ) * (2 * π * I) ^ k)
        * circleIntegralPow k ρ (fun t => vandermondeProd t ^ 2
            * ∏ a, t a ^ (-n - (k : ℤ)) * pencilSymbol p A C (t a))) :
    ∃ δ₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < δ₀ →
      D = ∑ s ∈ increasingSelections k N,
            amplitude p A C (ζ ∘ s) * packetProduct (ζ ∘ s) ^ (-n) := by
  obtain ⟨δ₀, hδ₀, hmain⟩ := exists_radius_det_staircase_eq_root_subset n hρ hH0 hζinj hout
    hroot hCne hd0 hann hand
  obtain ⟨δ₁, hδ₁, hiso⟩ := exists_uniform_isolation_radius hH0 ζ
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun ε hε hεmin => ?_⟩
  obtain ⟨K, hK0, hK⟩ := exists_bound_smallCircle (-n - (k : ℤ)) hε
    (lt_of_lt_of_le hεmin (min_le_right _ _)) fun i => hiso i
  exact hmain ε hε (lt_of_lt_of_le hεmin (min_le_left _ _))
    (tendsto_tail_andreief hε hR₁ hK0 hK hM horder)

/-- **The same with `hM` discharged.**  The symbol bound is a theorem rather than a hypothesis, so
the degree comparison `deg C ≤ deg H_p` stands in its place — and both `M` and `R₁` leave the type
altogether, since neither appears in the conclusion and the exterior can be chosen beyond every
root.

`exists_bound_pencilSymbol_on_exterior` supplies the bound, whose non-vanishing input
is `hann` read on an exterior placed past the whole root set; the degree hypothesis is what a
single circle cannot give and is proved sharp at
`Shields.not_bddAbove_norm_eval_div_of_degree_lt`.  `degree_le_degree_hpPoly` and its
two specializations discharge it from one coefficient of `H_p`. -/
theorem exists_radius_det_staircase_eq_root_subset_of_degree {k N : ℕ} (n : ℤ) {p : ℂ}
    {A C : Polynomial ℂ} {ρ : ℝ} {ζ : Fin N → ℂ} {D : ℂ}
    (hρ : 0 < ρ) (hH0 : hpPoly p A C ≠ 0) (hζinj : Function.Injective ζ)
    (hout : ∀ i, ρ < ‖ζ i‖) (hroot : ∀ i, (hpPoly p A C).eval (ζ i) = 0)
    (hCne : ∀ i, C.eval (ζ i) ≠ 0)
    (hd0 : ∀ i, (hpPoly p A C).derivative.eval (ζ i) ≠ 0)
    (hann : ∀ z : ℂ, ρ ≤ ‖z‖ → z ∉ Set.range ζ → (hpPoly p A C).eval z ≠ 0)
    (hdeg : C.degree ≤ (hpPoly p A C).degree)
    (horder : ((k * (k - 1) : ℕ) : ℤ) + 1 + (-n - (k : ℤ)) < 0)
    (hand : D = (-1) ^ (k * (k - 1) / 2) / ((Nat.factorial k : ℂ) * (2 * π * I) ^ k)
        * circleIntegralPow k ρ (fun t => vandermondeProd t ^ 2
            * ∏ a, t a ^ (-n - (k : ℤ)) * pencilSymbol p A C (t a))) :
    ∃ δ₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < δ₀ →
      D = ∑ s ∈ increasingSelections k N,
            amplitude p A C (ζ ∘ s) * packetProduct (ζ ∘ s) ^ (-n) := by
  -- Place the exterior beyond every root, so `hann` applies on the whole of it.
  obtain ⟨B, hB⟩ := Finite.exists_le fun i => ‖ζ i‖
  have hR₁ : 0 < max ρ (B + 1) := lt_of_lt_of_le hρ (le_max_left _ _)
  have hne : ∀ z : ℂ, max ρ (B + 1) ≤ ‖z‖ → (hpPoly p A C).eval z ≠ 0 := by
    intro z hz
    refine hann z ((le_max_left _ _).trans hz) ?_
    rintro ⟨i, rfl⟩
    exact absurd ((le_max_right ρ (B + 1)).trans hz) (by linarith [hB i])
  obtain ⟨M, -, hM⟩ := exists_bound_pencilSymbol_on_exterior hdeg hne
  exact exists_radius_det_staircase_eq_root_subset_of_order n hρ hR₁ hH0 hζinj hout hroot hCne
    hd0 hann hM horder hand

/-! ### Axiom-footprint guards -/

/-- info: 'EdreiClass.DeformAndreief.goodOff_of_mixedConfig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms goodOff_of_mixedConfig

/-- info: 'EdreiClass.DeformAndreief.deformStep_andreief' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms deformStep_andreief

/-- info: 'EdreiClass.DeformAndreief.eventually_deformStep_andreief' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eventually_deformStep_andreief

/-- info: 'EdreiClass.DeformAndreief.exists_radius_eventually_deformStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_radius_eventually_deformStep

/-- info: 'EdreiClass.DeformAndreief.exists_radius_circleIntegralPow_eq_rootTerm_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_radius_circleIntegralPow_eq_rootTerm_sum

/-- info: 'EdreiClass.DeformAndreief.exists_radius_det_staircase_eq_root_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_radius_det_staircase_eq_root_subset

/-- info: 'EdreiClass.DeformAndreief.norm_andreief_le_on_mixTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_andreief_le_on_mixTorus

/-- info: 'EdreiClass.DeformAndreief.tendsto_tail_andreief' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_tail_andreief

/-- info: 'EdreiClass.DeformAndreief.exists_bound_smallCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_bound_smallCircle

/-- info: 'EdreiClass.DeformAndreief.exists_radius_det_staircase_eq_root_subset_of_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_radius_det_staircase_eq_root_subset_of_order

/-- info: 'EdreiClass.DeformAndreief.exists_radius_det_staircase_eq_root_subset_of_degree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_radius_det_staircase_eq_root_subset_of_degree

end EdreiClass.DeformAndreief
