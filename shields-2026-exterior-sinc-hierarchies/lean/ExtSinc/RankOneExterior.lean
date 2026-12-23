/-
# The exterior expansion at rank one

Assembles §6 `eq:exterior-determinant-asymptotic` of
`../shields-2026-exterior-sinc-hierarchies.tex` in the case `k = 1`, where the
staircase minor is the scalar coefficient `D_{n,1} = B_n` and the selected
cluster is a single simple pole.

The route is the paper's, with each step of the bound proved rather than assumed:
`ContourAndreief` puts `B_n` on the small circle as a coefficient integral,
`ResidueDeform` moves that circle out past the pole, and the ML bound of
`ContourTail` — here in its one-variable Mathlib form — measures what is left on
the outer contour.  The conclusion is
\[
  B_n=\mathcal A_1\mathfrak R_1^{-n}\bigl(1+O(q^n)\bigr),
  \qquad q=\frac{s}{R}<1,
\]
with `𝔯₁ = w` the selected root, `𝒜₁ 𝔯₁^{-n} = -b w^{-n-1}` for `b` the residue
of the symbol there, and an *explicit* constant: the relative error is at most
`(M s / ‖b‖) q^n`, `M` a bound for the symbol on the outer circle.

The hypotheses are the ones a caller has in hand: `G` regular on the closed
annulus apart from a simple pole at `w`, the pole given as
`b = lim_{t → w} (t - w) G(t)`.  No decomposition of `G` is supplied — the
regular part is constructed inside `ResidueDeform`.

The decay is geometric because two moduli are separated, `s < R`.  No saddle
point, no steepest descent, no Laplace method enters at any step.

What keeps this at rank one is the `k`-fold residue decomposition: deforming
`k` coupled contours produces a sum over subsets of the cluster, and that
combinatorial step is not formalized.  The rank-one case needs no such sum.

**What is proved here is the bound at one `z`, for a hypothesized `G`.**  Three
clauses of the paper's (iii) at `k = 1` are not: uniformity over a compact
`K ⊂ Ω_r` with a single `q_K`; the derivative estimate `ε_{n,k}' = O(q_K^n)`,
which the paper obtains from `lem:packet-regularization` (iii); and the
identification `b = 1/(zf'(w))` that connects the residue to
`eq:exterior-amplitude`, which is prose here and not a lemma.  `MathlibGaps`
records the coefficient-integral interface these sit behind.

Sorry-free and axiom-clean.
-/
import ExtSinc.ResidueDeform

open scoped Real
open Complex Metric Set Filter Topology

namespace ExtSinc

/-! ### The rank-one expansion -/

/-- **The exterior expansion at rank one.**  Paper §6,
`eq:exterior-determinant-asymptotic` with `k = 1`.  `G` is the generating
function `(1 - z h)^{-1}` of the pencil, `w` the selected root — the unique
solution of `h(t) = 1/z` in the annulus `ρ < |t| < R`, simple — and `b` its
residue there.  The coefficient `B_n`, read off the small circle, equals its
residue term up to an error bounded on the outer circle:
\[
  \Bigl|B_n+b\,w^{-n-1}\Bigr|\le M R^{-n},
\]
`M` a bound for `G` on `|t| = R`.  The residue term is
`𝒜₁(z)𝔯₁(z)^{-n}` of `eq:exterior-amplitude`, since `b = 1/(z f'(w))` and
`𝔯₁ = w`. -/
theorem rankOne_residue_bound {ρ s R M : ℝ} (hρ : 0 < ρ) (hρs : ρ < s) (hsR : s < R)
    {G : ℂ → ℂ} {w b : ℂ} (n : ℕ) (hw : ‖w‖ = s)
    (hGcont : ContinuousOn G ((closedBall 0 R \ ball 0 ρ) \ {w}))
    (hGdiff : DifferentiableOn ℂ G ((ball 0 R \ closedBall 0 ρ) \ {w}))
    (hGres : Tendsto (fun t => (t - w) * G t) (𝓝[≠] w) (𝓝 b))
    (hM : ∀ t ∈ sphere (0 : ℂ) R, ‖G t‖ ≤ M) :
    ‖(2 * π * I : ℂ)⁻¹ * (∮ t in C(0, ρ), G t * t ^ (-(n : ℤ) - 1))
        + b * w ^ (-(n : ℤ) - 1)‖
      ≤ M * R ^ (-(n : ℤ)) := by
  classical
  have hR0 : (0 : ℝ) < R := (hρ.trans hρs).trans hsR
  have hs0 : (0 : ℝ) < s := hρ.trans hρs
  have hwne : w ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hw
    exact hs0.ne hw
  -- every point of the closed annulus is off the origin, so `t ^ (-n-1)` is regular there
  have hzero : ∀ t ∈ closedBall (0 : ℂ) R \ ball 0 ρ, t ≠ 0 := by
    intro t ht hz
    have hb := ht.2
    rw [mem_ball, dist_zero_right, hz, norm_zero] at hb
    exact hb hρ
  -- the single pole, packaged as a one-element family
  set a : Unit → ℂ := fun _ => w with ha
  set c : Unit → ℂ := fun _ => b * w ^ (-(n : ℤ) - 1) with hc
  have hPeq : a '' ((Finset.univ : Finset Unit) : Set Unit) = ({w} : Set ℂ) := by
    simp [ha]
  have hinj : Set.InjOn a ((Finset.univ : Finset Unit) : Set Unit) := by
    intro x _ y _ _
    exact Subsingleton.elim x y
  have hin : ∀ i ∈ (Finset.univ : Finset Unit), ρ < ‖a i‖ ∧ ‖a i‖ < R := by
    intro i _
    rw [ha]
    exact ⟨by rw [hw]; exact hρs, by rw [hw]; exact hsR⟩
  -- the integrand inherits regularity and the pole from `G`
  have hcont : ContinuousOn (fun t : ℂ => G t * t ^ (-(n : ℤ) - 1))
      ((closedBall 0 R \ ball 0 ρ) \ a '' ((Finset.univ : Finset Unit) : Set Unit)) := by
    rw [hPeq]
    refine hGcont.mul (ContinuousOn.zpow₀ continuousOn_id _ ?_)
    exact fun t ht => Or.inl (hzero t ht.1)
  have hdiff : DifferentiableOn ℂ (fun t : ℂ => G t * t ^ (-(n : ℤ) - 1))
      ((ball 0 R \ closedBall 0 ρ) \ a '' ((Finset.univ : Finset Unit) : Set Unit)) := by
    rw [hPeq]
    refine hGdiff.mul fun t ht => ?_
    have htne : t ≠ 0 :=
      hzero t ⟨ball_subset_closedBall ht.1.1, fun hb => ht.1.2 (ball_subset_closedBall hb)⟩
    exact (differentiableAt_id.zpow (Or.inl htne)).differentiableWithinAt
  have hres : ∀ i ∈ (Finset.univ : Finset Unit),
      Tendsto (fun t => (t - a i) * (G t * t ^ (-(n : ℤ) - 1))) (𝓝[≠] (a i)) (𝓝 (c i)) := by
    intro i _
    have hzp : Tendsto (fun t : ℂ => t ^ (-(n : ℤ) - 1)) (𝓝[≠] w)
        (𝓝 (w ^ (-(n : ℤ) - 1))) :=
      (ContinuousAt.zpow₀ continuousAt_id _ (Or.inl hwne)).tendsto.mono_left nhdsWithin_le_nhds
    have hmul := hGres.mul hzp
    rw [ha, hc]
    exact hmul.congr fun t => by ring
  -- deform, with the regular part constructed rather than supplied
  have hdef := circleIntegral_deform_of_simplePoles (g := fun t => G t * t ^ (-(n : ℤ) - 1))
    hρ (le_of_lt (hρs.trans hsR)) (Finset.univ : Finset Unit) a c hinj hin hcont hdiff hres
  have hsum : (∑ i ∈ (Finset.univ : Finset Unit), c i) = b * w ^ (-(n : ℤ) - 1) := by
    simp [hc]
  rw [hsum] at hdef
  -- what remains on the outer circle is bounded by ML
  have hbound : ∀ t ∈ sphere (0 : ℂ) R, ‖G t * t ^ (-(n : ℤ) - 1)‖ ≤ M * R ^ (-(n : ℤ) - 1) := by
    intro t ht
    have htn : ‖t‖ = R := by simpa [Complex.dist_eq] using ht
    rw [norm_mul, norm_zpow, htn]
    exact mul_le_mul_of_nonneg_right (hM t ht) (zpow_nonneg hR0.le _)
  have hML := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (f := fun t => G t * t ^ (-(n : ℤ) - 1)) (c := 0) (R := R) hR0.le hbound
  rw [smul_eq_mul] at hML
  have hcalc : (2 * π * I : ℂ)⁻¹ * (∮ t in C(0, ρ), G t * t ^ (-(n : ℤ) - 1))
      + b * w ^ (-(n : ℤ) - 1)
      = (2 * π * I : ℂ)⁻¹ * (∮ t in C(0, R), G t * t ^ (-(n : ℤ) - 1)) := by
    have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    rw [hdef]
    field_simp
  rw [hcalc]
  refine hML.trans (le_of_eq ?_)
  rw [show (-(n : ℤ) - 1) = -(n : ℤ) + (-1) by ring, zpow_add₀ hR0.ne', zpow_neg_one]
  field_simp

/-- **The relative form.**  Dividing by the residue term turns the bound into the
paper's `1 + O(q^n)` with `q = s/R < 1` and an explicit constant `M s / ‖b‖`.
This is `eq:exterior-determinant-asymptotic` at `k = 1`: the error is geometric
because the two moduli are separated, and for no other reason. -/
theorem rankOne_relative_bound {ρ s R M : ℝ} (hρ : 0 < ρ) (hρs : ρ < s) (hsR : s < R)
    {G : ℂ → ℂ} {w b : ℂ} (n : ℕ) (hw : ‖w‖ = s) (hb : b ≠ 0)
    (hGcont : ContinuousOn G ((closedBall 0 R \ ball 0 ρ) \ {w}))
    (hGdiff : DifferentiableOn ℂ G ((ball 0 R \ closedBall 0 ρ) \ {w}))
    (hGres : Tendsto (fun t => (t - w) * G t) (𝓝[≠] w) (𝓝 b))
    (hM : ∀ t ∈ sphere (0 : ℂ) R, ‖G t‖ ≤ M) :
    ‖(2 * π * I : ℂ)⁻¹ * (∮ t in C(0, ρ), G t * t ^ (-(n : ℤ) - 1))
          / (-(b * w ^ (-(n : ℤ) - 1))) - 1‖
      ≤ M * s / ‖b‖ * (s / R) ^ n := by
  have hR0 : (0 : ℝ) < R := (hρ.trans hρs).trans hsR
  have hs0 : (0 : ℝ) < s := hρ.trans hρs
  have hwne : w ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hw
    exact hs0.ne hw
  have hden : ‖-(b * w ^ (-(n : ℤ) - 1))‖ = ‖b‖ * s ^ (-(n : ℤ) - 1) := by
    rw [norm_neg, norm_mul, norm_zpow, hw]
  have hdne : -(b * w ^ (-(n : ℤ) - 1)) ≠ 0 := by
    simp only [neg_ne_zero, ne_eq, mul_eq_zero, not_or]
    exact ⟨hb, zpow_ne_zero _ hwne⟩
  have habs := rankOne_residue_bound hρ hρs hsR n hw hGcont hGdiff hGres hM
  rw [div_sub_one hdne, sub_neg_eq_add, norm_div, hden, div_le_iff₀ (by positivity)]
  refine habs.trans (le_of_eq ?_)
  -- `M R^{-n} = (M s / ‖b‖)(s/R)^n · ‖b‖ s^{-n-1}`.
  have hbn : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  have hzs : s ^ (-(n : ℤ) - 1) = (s ^ (n + 1))⁻¹ := by
    rw [show (-(n : ℤ) - 1) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  have hzR : R ^ (-(n : ℤ)) = (R ^ n)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  rw [hzs, hzR, div_pow]
  field_simp
  ring

end ExtSinc
