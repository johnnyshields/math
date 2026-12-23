/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.PacketPolynomial

/-!
# The packet weight extends holomorphically and without zeros

Closes the last step of `lem:packet-regularization` (i) of
`../shields-2026-exterior-sinc-hierarchies.tex`, §6: that
\(\mathcal V(c)=\Delta(S(c))^2/\prod_{t\in S(c)}f'(t)\) extends holomorphically and **without
zeros** across the collision level, where numerator and denominator both vanish.

`PacketPolynomial` makes both halves holomorphic in `c`.  What is added here is that they vanish
to the same order, and the mechanism is a *two-sided* bound rather than an order computation.
Differentiating the packet factorization gives, with no hypothesis that the two solutions are
distinct,
\[
  f'(\xi_+)f'(\xi_-) \;=\; -\,u(\xi_+)u(\xi_-)\,(\xi_+-\xi_-)^2 ,
\]
so the two halves differ exactly by the cofactor product.  On the bounding circle the cofactor
is `|f - c|` divided by the two distances to the solutions, so if the solutions stay in a
smaller disk of radius `r < R` and `|f - c|` is trapped between `δ` and `M_f` there, then
`δ/(R+r)² ≤ |u| ≤ M_f/(R-r)²` on the circle — and the maximum modulus principle, applied to `u`
and to `1/u`, carries both bounds to the solutions themselves.

A ratio of two holomorphic functions pinned between two positive multiples of each other has a
removable singularity, and the extension inherits the lower bound by continuity.  So the
extension is holomorphic and zero-free, which is what (i) asserts.

## Main results

* `packetDerivProd_eq_neg_mul` — the two halves differ by the cofactor product, collisions
  included.
* `norm_packetDerivProd_le`, `le_norm_packetDerivProd` — the two-sided bound.
* `exists_extension_of_norm_bounds` — the removable singularity, with the lower bound carried
  to the filled-in value.
* `exists_packet_weight_extension` — **`lem:packet-regularization` (i)**, assembled.

Sorry-free.
-/

open Complex Filter Metric Set Topology

namespace ExtSinc

/-! ### The two halves differ by the cofactor product -/

variable {z₀ : ℂ} {R : ℝ} {f : ℂ → ℂ} {c : ℂ} {a : ℕ → ℂ} {G : ℂ → ℂ}

/-- **The two halves of `𝒱` differ by the cofactor product**, with no hypothesis that the two
solutions are distinct: at a collision both sides are zero. -/
theorem packetDerivProd_eq_neg_mul (hR : 0 < R)
    (hf' : AnalyticOnNhd ℂ (deriv f) (Metric.closedBall z₀ R)) (hG : Differentiable ℂ G)
    (hfac : FactoredOn (fun t => f t - c) z₀ R 2 a G) :
    packetDerivProd z₀ R f c = -(G (a 0) * G (a 1)) * packetDisc z₀ R f c := by
  have h0 := deriv_eq_cofactor_mul_sub hfac hG
  have h1 := deriv_eq_cofactor_mul_sub' hfac hG
  simp only [deriv_sub_const] at h0 h1
  rw [packetDerivProd_eq hR hf' hfac, packetDisc_eq hR hfac, h0, h1]
  ring

/-! ### The cofactor on the circle, and at the solutions -/

/-- On the bounding circle the cofactor is `|f - c|` over the two distances to the solutions. -/
theorem norm_cofactor_sphere (hfac : FactoredOn (fun t => f t - c) z₀ R 2 a G) {t : ℂ}
    (_ht : t ∈ Metric.sphere z₀ R) (h0 : t - a 0 ≠ 0) (h1 : t - a 1 ≠ 0) :
    ‖G t‖ = ‖f t - c‖ / (‖t - a 0‖ * ‖t - a 1‖) := by
  have heq := hfac.eq t
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at heq
  have hne : ‖t - a 0‖ * ‖t - a 1‖ ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.mpr h0) (norm_ne_zero_iff.mpr h1)
  rw [eq_div_iff hne, ← norm_mul, ← norm_mul, heq]
  ring_nf

/-- The cofactor is differentiable up to the boundary, which is what the maximum principle
consumes. -/
theorem diffContOnCl_cofactor (hR : 0 < R)
    (hfac : FactoredOn (fun t => f t - c) z₀ R 2 a G) :
    DiffContOnCl ℂ G (Metric.ball z₀ R) := by
  refine DifferentiableOn.diffContOnCl ?_
  rw [closure_ball z₀ (ne_of_gt hR)]
  exact fun t ht => (hfac.analytic t ht).differentiableAt.differentiableWithinAt

theorem diffContOnCl_cofactor_inv (hR : 0 < R)
    (hfac : FactoredOn (fun t => f t - c) z₀ R 2 a G) :
    DiffContOnCl ℂ (fun t => (G t)⁻¹) (Metric.ball z₀ R) := by
  refine DifferentiableOn.diffContOnCl ?_
  rw [closure_ball z₀ (ne_of_gt hR)]
  exact fun t ht =>
    (((hfac.analytic t ht).differentiableAt).inv (hfac.ne_zero t ht)).differentiableWithinAt

/-! ### The two-sided bound -/

section Bounds

variable {r Mf δ : ℝ}

/-- Distances from the circle to a solution confined to the smaller disk. -/
private theorem norm_sub_bounds (_hr0 : 0 ≤ r) (_hrR : r ≤ R) {j : ℕ}
    (hj : ‖a j - z₀‖ ≤ r) {t : ℂ} (ht : t ∈ Metric.sphere z₀ R) :
    R - r ≤ ‖t - a j‖ ∧ ‖t - a j‖ ≤ R + r := by
  have htz : ‖t - z₀‖ = R := by rw [← Complex.dist_eq]; exact Metric.mem_sphere.mp ht
  constructor
  · have h1 : ‖t - z₀‖ - ‖a j - z₀‖ ≤ ‖(t - z₀) - (a j - z₀)‖ := norm_sub_norm_le _ _
    have h2 : (t - z₀) - (a j - z₀) = t - a j := by ring
    rw [h2, htz] at h1
    linarith
  · have h1 : ‖(t - z₀) - (a j - z₀)‖ ≤ ‖t - z₀‖ + ‖a j - z₀‖ := norm_sub_le _ _
    have h2 : (t - z₀) - (a j - z₀) = t - a j := by ring
    rw [h2, htz] at h1
    linarith

/-- **The cofactor is bounded above at the solutions**, by the maximum principle. -/
theorem norm_cofactor_le (hR : 0 < R) (hr0 : 0 ≤ r) (hrR : r < R)
    (hfac : FactoredOn (fun t => f t - c) z₀ R 2 a G)
    (ha : ∀ j < 2, ‖a j - z₀‖ ≤ r) (hMf : ∀ t ∈ Metric.sphere z₀ R, ‖f t - c‖ ≤ Mf)
    {j : ℕ} (hj : j < 2) : ‖G (a j)‖ ≤ Mf / (R - r) ^ 2 := by
  have hRr : 0 < R - r := by linarith
  refine norm_le_of_norm_le_on_sphere hR (diffContOnCl_cofactor hR hfac) ?_ ?_
  · intro t ht
    have hb0 := norm_sub_bounds hr0 hrR.le (ha 0 (by omega)) ht
    have hb1 := norm_sub_bounds hr0 hrR.le (ha 1 (by omega)) ht
    have hn0 : t - a 0 ≠ 0 := norm_pos_iff.mp (by linarith [hb0.1])
    have hn1 : t - a 1 ≠ 0 := norm_pos_iff.mp (by linarith [hb1.1])
    have hprod : (R - r) ^ 2 ≤ ‖t - a 0‖ * ‖t - a 1‖ := by nlinarith [hb0.1, hb1.1]
    have hMf0' : 0 ≤ Mf := le_trans (norm_nonneg _) (hMf t ht)
    rw [norm_cofactor_sphere hfac ht hn0 hn1,
      div_le_div_iff₀ (by nlinarith) (by positivity)]
    nlinarith [hMf t ht, hprod, hMf0', norm_nonneg (f t - c)]
  · exact Metric.ball_subset_closedBall (hfac.mem_ball j hj)

/-- **The cofactor is bounded below at the solutions**, by the maximum principle applied to its
reciprocal — legitimate because the cofactor is zero-free on the closed disk. -/
theorem le_norm_cofactor (hR : 0 < R) (hr0 : 0 ≤ r) (hrR : r < R) (hδ : 0 < δ)
    (hfac : FactoredOn (fun t => f t - c) z₀ R 2 a G)
    (ha : ∀ j < 2, ‖a j - z₀‖ ≤ r) (hδle : ∀ t ∈ Metric.sphere z₀ R, δ ≤ ‖f t - c‖)
    {j : ℕ} (hj : j < 2) : δ / (R + r) ^ 2 ≤ ‖G (a j)‖ := by
  have hRr : 0 < R + r := by linarith
  have hinv : ‖(G (a j))⁻¹‖ ≤ (R + r) ^ 2 / δ := by
    refine norm_le_of_norm_le_on_sphere hR (diffContOnCl_cofactor_inv hR hfac) ?_ ?_
    · intro t ht
      have hb0 := norm_sub_bounds hr0 hrR.le (ha 0 (by omega)) ht
      have hb1 := norm_sub_bounds hr0 hrR.le (ha 1 (by omega)) ht
      have hRr' : 0 < R - r := by linarith
      have hn0 : t - a 0 ≠ 0 := norm_pos_iff.mp (by linarith [hb0.1])
      have hn1 : t - a 1 ≠ 0 := norm_pos_iff.mp (by linarith [hb1.1])
      have hprod : ‖t - a 0‖ * ‖t - a 1‖ ≤ (R + r) ^ 2 := by nlinarith [hb0.2, hb1.2]
      have hprodpos : 0 < ‖t - a 0‖ * ‖t - a 1‖ := by nlinarith [hb0.1, hb1.1]
      have hGpos : 0 < ‖G t‖ :=
        norm_pos_iff.mpr (hfac.ne_zero t (Metric.sphere_subset_closedBall ht))
      have hGlow : δ / (R + r) ^ 2 ≤ ‖G t‖ := by
        rw [norm_cofactor_sphere hfac ht hn0 hn1, div_le_div_iff₀ (by positivity) hprodpos]
        nlinarith [hδle t ht, hprod, hδ]
      rw [norm_inv, inv_le_comm₀ hGpos (by positivity), inv_div]
      exact hGlow
    · exact Metric.ball_subset_closedBall (hfac.mem_ball j hj)
  have hGne : G (a j) ≠ 0 :=
    hfac.ne_zero _ (Metric.ball_subset_closedBall (hfac.mem_ball j hj))
  have hGpos : 0 < ‖G (a j)‖ := norm_pos_iff.mpr hGne
  rw [norm_inv, inv_le_comm₀ hGpos (by positivity), inv_div] at hinv
  exact hinv

/-- **The upper half of the two-sided bound.** -/
theorem norm_packetDerivProd_le (hR : 0 < R) (hr0 : 0 ≤ r) (hrR : r < R) (hMf0 : 0 ≤ Mf)
    (hf' : AnalyticOnNhd ℂ (deriv f) (Metric.closedBall z₀ R)) (hG : Differentiable ℂ G)
    (hfac : FactoredOn (fun t => f t - c) z₀ R 2 a G)
    (ha : ∀ j < 2, ‖a j - z₀‖ ≤ r) (hMf : ∀ t ∈ Metric.sphere z₀ R, ‖f t - c‖ ≤ Mf) :
    ‖packetDerivProd z₀ R f c‖ ≤ (Mf / (R - r) ^ 2) ^ 2 * ‖packetDisc z₀ R f c‖ := by
  rw [packetDerivProd_eq_neg_mul hR hf' hG hfac, norm_mul, norm_neg, norm_mul]
  have h0 := norm_cofactor_le hR hr0 hrR hfac ha hMf (j := 0) (by omega)
  have h1 := norm_cofactor_le hR hr0 hrR hfac ha hMf (j := 1) (by omega)
  have hRr : 0 < R - r := by linarith
  have hq : 0 ≤ Mf / (R - r) ^ 2 := by positivity
  have hprod : ‖G (a 0)‖ * ‖G (a 1)‖ ≤ (Mf / (R - r) ^ 2) ^ 2 := by
    nlinarith [norm_nonneg (G (a 0)), norm_nonneg (G (a 1))]
  exact mul_le_mul_of_nonneg_right hprod (norm_nonneg _)

/-- **The lower half of the two-sided bound.** -/
theorem le_norm_packetDerivProd (hR : 0 < R) (hr0 : 0 ≤ r) (hrR : r < R) (hδ : 0 < δ)
    (hf' : AnalyticOnNhd ℂ (deriv f) (Metric.closedBall z₀ R)) (hG : Differentiable ℂ G)
    (hfac : FactoredOn (fun t => f t - c) z₀ R 2 a G)
    (ha : ∀ j < 2, ‖a j - z₀‖ ≤ r) (hδle : ∀ t ∈ Metric.sphere z₀ R, δ ≤ ‖f t - c‖) :
    (δ / (R + r) ^ 2) ^ 2 * ‖packetDisc z₀ R f c‖ ≤ ‖packetDerivProd z₀ R f c‖ := by
  rw [packetDerivProd_eq_neg_mul hR hf' hG hfac, norm_mul, norm_neg, norm_mul]
  have h0 := le_norm_cofactor hR hr0 hrR hδ hfac ha hδle (j := 0) (by omega)
  have h1 := le_norm_cofactor hR hr0 hrR hδ hfac ha hδle (j := 1) (by omega)
  have hRr : 0 < R + r := by linarith
  have hq : 0 ≤ δ / (R + r) ^ 2 := by positivity
  have hprod : (δ / (R + r) ^ 2) ^ 2 ≤ ‖G (a 0)‖ * ‖G (a 1)‖ := by nlinarith
  exact mul_le_mul_of_nonneg_right hprod (norm_nonneg _)

end Bounds

/-! ### The removable singularity -/

/-- **A ratio pinned between two positive multiples extends across an isolated zero.**  The
upper bound makes the singularity removable; the lower bound survives to the filled-in value by
continuity, so the extension is zero-free. -/
theorem exists_extension_of_norm_bounds {c₀ : ℂ} {ρ m M : ℝ} (hρ : 0 < ρ) (_hm : 0 < m)
    {D N : ℂ → ℂ} (hD : DifferentiableOn ℂ D (Metric.ball c₀ ρ))
    (hN : DifferentiableOn ℂ N (Metric.ball c₀ ρ))
    (hne : ∀ c ∈ Metric.ball c₀ ρ, c ≠ c₀ → D c ≠ 0)
    (hub : ∀ c ∈ Metric.ball c₀ ρ, ‖N c‖ ≤ M * ‖D c‖)
    (hlb : ∀ c ∈ Metric.ball c₀ ρ, m * ‖D c‖ ≤ ‖N c‖) :
    ∃ W : ℂ → ℂ, DifferentiableOn ℂ W (Metric.ball c₀ ρ) ∧
      (∀ c ∈ Metric.ball c₀ ρ, m ≤ ‖W c‖) ∧
      ∀ c ∈ Metric.ball c₀ ρ, c ≠ c₀ → W c = N c / D c := by
  classical
  set F : ℂ → ℂ := fun c => N c / D c with hFdef
  have hpunct : ∀ c ∈ Metric.ball c₀ ρ \ {c₀}, m ≤ ‖F c‖ ∧ ‖F c‖ ≤ M := by
    rintro c ⟨hc, hc₀⟩
    have hDne : D c ≠ 0 := hne c hc (by simpa using hc₀)
    have hDpos : 0 < ‖D c‖ := norm_pos_iff.mpr hDne
    rw [hFdef]
    simp only [norm_div]
    constructor
    · rw [le_div_iff₀ hDpos]
      have := hlb c hc
      linarith
    · rw [div_le_iff₀ hDpos]
      exact hub c hc
  have hdiff : DifferentiableOn ℂ F (Metric.ball c₀ ρ \ {c₀}) := by
    rintro c ⟨hc, hc₀⟩
    exact (((hN c hc).mono Set.sdiff_subset).div ((hD c hc).mono Set.sdiff_subset)
      (hne c hc (by simpa using hc₀)))
  have hbdd : BddAbove ((norm ∘ F) '' (Metric.ball c₀ ρ \ {c₀})) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    exact (hpunct c hc).2
  refine ⟨Function.update F c₀ (limUnder (𝓝[≠] c₀) F),
    Complex.differentiableOn_update_limUnder_of_bddAbove
      (Metric.ball_mem_nhds c₀ hρ) hdiff hbdd, ?_, ?_⟩
  · intro c hc
    rcases eq_or_ne c c₀ with heq | hcne
    · -- the filled-in value inherits the bound by continuity
      rw [heq]
      have hWdiff := Complex.differentiableOn_update_limUnder_of_bddAbove
        (f := F) (s := Metric.ball c₀ ρ) (c := c₀) (Metric.ball_mem_nhds c₀ hρ) hdiff hbdd
      have hc₀ : c₀ ∈ Metric.ball c₀ ρ := Metric.mem_ball_self hρ
      have hcont : ContinuousAt (Function.update F c₀ (limUnder (𝓝[≠] c₀) F)) c₀ :=
        ((hWdiff c₀ hc₀).differentiableAt
          (Metric.isOpen_ball.mem_nhds hc₀)).continuousAt
      have htend : Tendsto
          (fun c => ‖Function.update F c₀ (limUnder (𝓝[≠] c₀) F) c‖) (𝓝[≠] c₀)
          (𝓝 ‖Function.update F c₀ (limUnder (𝓝[≠] c₀) F) c₀‖) :=
        (hcont.norm).continuousWithinAt
      refine ge_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds c₀ hρ)] with w hw1 hw2
      have hwne : w ≠ c₀ := by simpa using hw1
      rw [Function.update_of_ne hwne]
      exact (hpunct w ⟨hw2, by simpa using hwne⟩).1
    · rw [Function.update_of_ne hcne]
      exact (hpunct c ⟨hc, by simpa using hcne⟩).1
  · intro c hc hcne
    rw [Function.update_of_ne hcne]

/-! ### Assembly -/

/-- **Paper §6 `lem:packet-regularization` (i).**  On a disk about a collision level, the packet
weight `𝒱 = Δ²/∏f'` extends holomorphically and without zeros: `W = N/D` off the collision, and
`|W| ≥ (δ/(R+r)²)²` everywhere, the filled-in value included. -/
theorem exists_packet_weight_extension {c₀ : ℂ} {ρ r Mf δ : ℝ} (hR : 0 < R) (hρ : 0 < ρ)
    (hr0 : 0 ≤ r) (hrR : r < R) (hδ : 0 < δ) (hMf0 : 0 ≤ Mf)
    (hf' : AnalyticOnNhd ℂ (deriv f) (Metric.closedBall z₀ R))
    (hDdiff : DifferentiableOn ℂ (packetDisc z₀ R f) (Metric.ball c₀ ρ))
    (hNdiff : DifferentiableOn ℂ (packetDerivProd z₀ R f) (Metric.ball c₀ ρ))
    (hne : ∀ c ∈ Metric.ball c₀ ρ, c ≠ c₀ → packetDisc z₀ R f c ≠ 0)
    (hpacket : ∀ c ∈ Metric.ball c₀ ρ, ∃ (b : ℕ → ℂ) (u : ℂ → ℂ),
      Differentiable ℂ u ∧ FactoredOn (fun t => f t - c) z₀ R 2 b u ∧
        (∀ j < 2, ‖b j - z₀‖ ≤ r))
    (hMf : ∀ c ∈ Metric.ball c₀ ρ, ∀ t ∈ Metric.sphere z₀ R, ‖f t - c‖ ≤ Mf)
    (hδle : ∀ c ∈ Metric.ball c₀ ρ, ∀ t ∈ Metric.sphere z₀ R, δ ≤ ‖f t - c‖) :
    ∃ W : ℂ → ℂ, DifferentiableOn ℂ W (Metric.ball c₀ ρ) ∧
      (∀ c ∈ Metric.ball c₀ ρ, (δ / (R + r) ^ 2) ^ 2 ≤ ‖W c‖) ∧
      ∀ c ∈ Metric.ball c₀ ρ, c ≠ c₀ →
        W c = packetDerivProd z₀ R f c / packetDisc z₀ R f c := by
  refine exists_extension_of_norm_bounds (M := (Mf / (R - r) ^ 2) ^ 2) hρ (by positivity)
    hDdiff hNdiff hne ?_ ?_
  · intro c hc
    obtain ⟨b, u, hu, hfac, hb⟩ := hpacket c hc
    exact norm_packetDerivProd_le hR hr0 hrR hMf0 hf' hu hfac hb (hMf c hc)
  · intro c hc
    obtain ⟨b, u, hu, hfac, hb⟩ := hpacket c hc
    exact le_norm_packetDerivProd hR hr0 hrR hδ hf' hu hfac hb (hδle c hc)

/-- **Paper §6 `lem:packet-regularization` (i), as the paper states it.**  `𝒱 = Δ²/∏f'` itself
— the reciprocal of `W` — extends holomorphically and without zeros. -/
theorem exists_packet_weight_extension' {c₀ : ℂ} {ρ r Mf δ : ℝ} (hR : 0 < R) (hρ : 0 < ρ)
    (hr0 : 0 ≤ r) (hrR : r < R) (hδ : 0 < δ) (hMf0 : 0 ≤ Mf)
    (hf' : AnalyticOnNhd ℂ (deriv f) (Metric.closedBall z₀ R))
    (hDdiff : DifferentiableOn ℂ (packetDisc z₀ R f) (Metric.ball c₀ ρ))
    (hNdiff : DifferentiableOn ℂ (packetDerivProd z₀ R f) (Metric.ball c₀ ρ))
    (hne : ∀ c ∈ Metric.ball c₀ ρ, c ≠ c₀ → packetDisc z₀ R f c ≠ 0)
    (hpacket : ∀ c ∈ Metric.ball c₀ ρ, ∃ (b : ℕ → ℂ) (u : ℂ → ℂ),
      Differentiable ℂ u ∧ FactoredOn (fun t => f t - c) z₀ R 2 b u ∧
        (∀ j < 2, ‖b j - z₀‖ ≤ r))
    (hMf : ∀ c ∈ Metric.ball c₀ ρ, ∀ t ∈ Metric.sphere z₀ R, ‖f t - c‖ ≤ Mf)
    (hδle : ∀ c ∈ Metric.ball c₀ ρ, ∀ t ∈ Metric.sphere z₀ R, δ ≤ ‖f t - c‖) :
    ∃ V : ℂ → ℂ, DifferentiableOn ℂ V (Metric.ball c₀ ρ) ∧
      (∀ c ∈ Metric.ball c₀ ρ, V c ≠ 0) ∧
      ∀ c ∈ Metric.ball c₀ ρ, c ≠ c₀ →
        V c = packetDisc z₀ R f c / packetDerivProd z₀ R f c := by
  obtain ⟨W, hWdiff, hWlb, hWeq⟩ := exists_packet_weight_extension hR hρ hr0 hrR hδ hMf0 hf'
    hDdiff hNdiff hne hpacket hMf hδle
  have hmpos : (0 : ℝ) < (δ / (R + r) ^ 2) ^ 2 := by
    have : 0 < R + r := by linarith
    positivity
  have hWne : ∀ c ∈ Metric.ball c₀ ρ, W c ≠ 0 := by
    intro c hc h0
    have := hWlb c hc
    rw [h0, norm_zero] at this
    linarith
  refine ⟨fun c => (W c)⁻¹, ?_, ?_, ?_⟩
  · exact fun c hc => ((hWdiff c hc).inv (hWne c hc))
  · intro c hc
    simpa using hWne c hc
  · intro c hc hcne
    change (W c)⁻¹ = _
    rw [hWeq c hc hcne, inv_div]

/-! ### Axiom footprint -/

/--
info: 'ExtSinc.packetDerivProd_eq_neg_mul' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms packetDerivProd_eq_neg_mul

/--
info: 'ExtSinc.exists_extension_of_norm_bounds' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms exists_extension_of_norm_bounds

/--
info: 'ExtSinc.exists_packet_weight_extension' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms exists_packet_weight_extension

/--
info: 'ExtSinc.exists_packet_weight_extension'' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms exists_packet_weight_extension'

end ExtSinc
