/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.ClusterDiscriminant
import ExtSinc.ClusterResidue

/-!
# The cluster hypotheses, discharged from a zero count

`ClusterResidue.det_staircase_cluster_amplitude` states §6 `thm:exterior-cluster` (iii) of
`../shields-2026-exterior-sinc-hierarchies.tex` over six separate hypotheses about the selected
cluster: that the `k` solutions of `h(t) = 1/z` in the annulus are enumerated by an injective
`a`, that each lies strictly between the two radii, that each is a solution, that `h` has a
derivative there, that the derivative is nonzero, and that `(1 - zh)^{-1}` is regular on the
punctured annulus.  Assembling those by hand at each use is what has kept that theorem stated in
the abstract.

All six follow from **one** structure — a `FactoredOn` for `h - 1/z` on the disk of radius `R`
with injective nodes, together with zero-freeness on the disk of radius `ρ`.  That is exactly
what §4 produces: `FactoredOn` *is* the paper's zero count, `LevelCountExact` establishes it at
every radius for a Laguerre--Pólya symbol, and the inner zero-freeness is the modulus gap that
selects the cluster.  So this module is the join between §4's geometry and §6's residue
calculus.

The one step with content is the nonvanishing of the derivatives.  A solution is simple exactly
when it is not repeated in the factorization, and `ClusterDiscriminant.deriv_factored_at_node`
evaluates `h'(a_i)` as `G(a_i)∏_{j≠i}(a_i - a_j)` — nonzero because `FactoredOn` keeps the
cofactor off zero on the whole disk and the nodes are distinct.  Nothing about simplicity has to
be assumed separately.

## Main results

* `Shields.FactoredOn.cluster_mem_annulus`, `Shields.FactoredOn.cluster_isRoot`,
  `Shields.FactoredOn.cluster_deriv_ne_zero` — the geometric hypotheses.
* `Shields.FactoredOn.injective_of_deriv_ne_zero` — and simplicity discharges distinctness.
* `Shields.FactoredOn.pencil_continuousOn`, `Shields.FactoredOn.pencil_differentiableOn` — the
  regularity of `(1-zh)^{-1}` off the cluster.
* `det_staircase_cluster_of_factoredOn` — **`thm:exterior-cluster` (iii) over §4's hypotheses**:
  the same conclusion as `det_staircase_cluster_amplitude`, with the six replaced by the zero
  count, the modulus gap, and distinctness.

Sorry-free.
-/

open scoped Real
open Complex Filter Metric Set Topology

namespace ExtSinc


variable {h G : ℂ → ℂ} {c z : ℂ} {ρ R : ℝ} {k : ℕ} {a : ℕ → ℂ}

/-! ### Reading the factorization at a node -/

/-- Every displayed node is a solution.  The `j = i` factor of the product vanishes. -/
theorem _root_.Shields.FactoredOn.cluster_isRoot (hfac : FactoredOn (fun t => h t - c) 0 R k a G)
    (i : Fin k) :
    h (a i) = c := by
  have hz := hfac.eq (a i)
  rw [Finset.prod_eq_zero (Finset.mem_range.mpr i.isLt) (sub_self _), zero_mul] at hz
  exact sub_eq_zero.mp hz

theorem _root_.Shields.FactoredOn.cluster_mem_closedBall
    (hfac : FactoredOn (fun t => h t - c) 0 R k a G) (i : Fin k) :
    a i ∈ Metric.closedBall (0 : ℂ) R :=
  Metric.ball_subset_closedBall (hfac.mem_ball i i.isLt)

/-- **The cluster sits strictly inside the annulus.**  The outer bound is the zero count's own
disk; the inner one is the modulus gap that selects the cluster. -/
theorem _root_.Shields.FactoredOn.cluster_mem_annulus
    (hfac : FactoredOn (fun t => h t - c) 0 R k a G)
    (hinner : ∀ t : ℂ, ‖t‖ ≤ ρ → h t ≠ c) (i : Fin k) :
    ρ < ‖a i‖ ∧ ‖a i‖ < R := by
  constructor
  · by_contra hle
    exact hinner (a i) (not_lt.mp hle) (hfac.cluster_isRoot i)
  · simpa [Complex.dist_eq] using Metric.mem_ball.mp (hfac.mem_ball i i.isLt)

/-- The factorization, over `Fin k` rather than `Finset.range k`. -/
theorem _root_.Shields.FactoredOn.eq_fin (hfac : FactoredOn (fun t => h t - c) 0 R k a G) (t : ℂ) :
    h t - c = (∏ j : Fin k, (t - a j)) * G t := by
  rw [hfac.eq t]
  congr 1
  exact (Fin.prod_univ_eq_prod_range (fun j => t - a j) k).symm

/-- **Every solution in the cluster is simple.**  The derivative at a node is the cofactor's
value there times the product of the differences to the other nodes; `FactoredOn` keeps the
first off zero on the whole disk, and distinctness keeps the second off zero. -/
theorem _root_.Shields.FactoredOn.cluster_deriv_ne_zero
    (hfac : FactoredOn (fun t => h t - c) 0 R k a G)
    (hinj : Function.Injective fun i : Fin k => a i) (i : Fin k) :
    deriv h (a i) ≠ 0 := by
  have hG : DifferentiableAt ℂ G (a i) :=
    (hfac.analytic (a i) (hfac.cluster_mem_closedBall i)).differentiableAt
  have hfun : (fun t => h t - c)
      = fun t => (∏ j : Fin k, (t - (fun i : Fin k => a i) j)) * G t := funext hfac.eq_fin
  have hval : deriv (fun t => h t - c) (a i)
      = G (a i) * ∏ j ∈ Finset.univ.erase i, (a i - a j) := by
    rw [hfun]
    exact deriv_factored_at_node (fun i : Fin k => a i) hG
  rw [deriv_sub_const] at hval
  rw [hval]
  refine mul_ne_zero (hfac.ne_zero _ (hfac.cluster_mem_closedBall i))
    (Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun hij => ?_)
  exact (Finset.mem_erase.mp hj).1 (hinj hij).symm

/-- **Simple solutions are distinct solutions.**  A repeated node would make the off-diagonal
product vanish, hence the derivative there, so the paper's simplicity hypothesis discharges the
distinctness one rather than sitting beside it. -/
theorem _root_.Shields.FactoredOn.injective_of_deriv_ne_zero
    (hfac : FactoredOn (fun t => h t - c) 0 R k a G)
    (hsimple : ∀ i : Fin k, deriv h (a i) ≠ 0) : Function.Injective fun i : Fin k => a i := by
  intro i j hij
  by_contra hne
  refine hsimple i ?_
  have hG : DifferentiableAt ℂ G (a i) :=
    (hfac.analytic (a i) (hfac.cluster_mem_closedBall i)).differentiableAt
  have hfun : (fun t => h t - c)
      = fun t => (∏ l : Fin k, (t - (fun i : Fin k => a i) l)) * G t := funext hfac.eq_fin
  have hval : deriv (fun t => h t - c) (a i)
      = G (a i) * ∏ l ∈ Finset.univ.erase i, (a i - a l) := by
    rw [hfun]
    exact deriv_factored_at_node (fun i : Fin k => a i) hG
  rw [deriv_sub_const] at hval
  rw [hval, Finset.prod_eq_zero (i := j)
    (Finset.mem_erase.mpr ⟨fun hji => hne hji.symm, Finset.mem_univ j⟩)
    (sub_eq_zero.mpr hij), mul_zero]

/-! ### Regularity of the pencil resolvent off the cluster -/

/-- Off the displayed cluster the pencil denominator does not vanish, on the whole closed disk. -/
theorem _root_.Shields.FactoredOn.pencil_ne_zero (hfac : FactoredOn (fun t => h t - z⁻¹) 0 R k a G)
    (hz : z ≠ 0)
    {t : ℂ} (ht : t ∈ Metric.closedBall (0 : ℂ) R)
    (hnot : t ∉ Set.range fun i : Fin k => a i) : 1 - z * h t ≠ 0 := by
  intro h0
  have hzh : z * h t = 1 := (sub_eq_zero.mp h0).symm
  have hht : h t = z⁻¹ := by
    field_simp
    linear_combination hzh
  obtain ⟨j, hj, hja⟩ := hfac.eq_zero_iff ht |>.mp (by rw [hht]; ring)
  exact hnot ⟨⟨j, hj⟩, hja⟩

theorem _root_.Shields.FactoredOn.pencil_continuousOn
    (hfac : FactoredOn (fun t => h t - z⁻¹) 0 R k a G) (hz : z ≠ 0)
    (hh : Differentiable ℂ h) :
    ContinuousOn (fun t => (1 - z * h t)⁻¹)
      ((Metric.closedBall 0 R \ Metric.ball 0 ρ) \ Set.range fun i : Fin k => a i) :=
  (continuousOn_const.sub (continuousOn_const.mul hh.continuous.continuousOn)).inv₀
    fun _t ht => hfac.pencil_ne_zero hz ht.1.1 ht.2

theorem _root_.Shields.FactoredOn.pencil_differentiableOn
    (hfac : FactoredOn (fun t => h t - z⁻¹) 0 R k a G) (hz : z ≠ 0)
    (hh : Differentiable ℂ h) :
    DifferentiableOn ℂ (fun t => (1 - z * h t)⁻¹)
      ((Metric.ball 0 R \ Metric.closedBall 0 ρ) \ Set.range fun i : Fin k => a i) := by
  intro t ht
  have hmem : t ∈ Metric.closedBall (0 : ℂ) R := Metric.ball_subset_closedBall ht.1.1
  exact (((differentiableAt_const _).sub ((differentiableAt_const _).mul (hh t))).inv
    (hfac.pencil_ne_zero hz hmem ht.2)).differentiableWithinAt


/-! ### `thm:exterior-cluster` (iii) over the paper's hypotheses -/

/-- **Paper §6 `thm:exterior-cluster` (iii), stated over §4's geometry.**  The conclusion is
`ClusterResidue.det_staircase_cluster_amplitude`'s verbatim; what has changed is the input.  In
place of six separate assertions about the cluster there are three:

* a zero count for `h - 1/z` on the disk of radius `R` — the `FactoredOn` structure, which is
  what `LevelCountExact` establishes for a Laguerre--Pólya symbol at every radius;
* zero-freeness on the disk of radius `ρ`, the modulus gap that selects the cluster;
* distinctness of the displayed solutions.

Simplicity is not among them: it is a consequence, by `Shields.FactoredOn.cluster_deriv_ne_zero`. -/
theorem det_staircase_cluster_of_factoredOn {k : ℕ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R)
    {h G : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0) (hh : Differentiable ℂ h) {a : ℕ → ℂ}
    (hfac : FactoredOn (fun t => h t - z⁻¹) 0 R k a G)
    (hinner : ∀ t : ℂ, ‖t‖ ≤ ρ → h t ≠ z⁻¹)
    (hinj : Function.Injective fun i : Fin k => a i)
    {B : ℤ → ℂ}
    (hB : ∀ m : ℤ, B m = (2 * π * I)⁻¹ * ∮ t in C(0, ρ), (1 - z * h t)⁻¹ * t ^ (-m - 1))
    (n : ℤ) :
    (Matrix.of fun i j : Fin k => B (n - (i.val : ℤ) + (j.val : ℤ))).det
      = exteriorAmplitude z (fun i : Fin k => a i) (fun i : Fin k => -deriv h (a i))
          * (∏ i : Fin k, a i) ^ (-n)
        + (-1) ^ (k * (k - 1) / 2) / ((Nat.factorial k : ℂ) * (2 * π * I) ^ k)
          * ∑ T ∈ ((Finset.univ : Finset (Fin k)).powerset).erase ∅,
              permPairSum (-n - (k : ℤ)) fun j m =>
                if j ∈ T then (∮ t in C(0, R), (1 - z * h t)⁻¹ * t ^ m)
                else -(2 * π * I) * ∑ i : Fin k, (z * -deriv h (a i))⁻¹ * a i ^ m :=
  det_staircase_cluster_amplitude hρ hρR hz (fun i : Fin k => a i)
    (fun i : Fin k => deriv h (a i)) hinj
    (fun i => hfac.cluster_mem_annulus hinner i)
    (fun i => hfac.cluster_isRoot i)
    (fun i => (hh (a i)).hasDerivAt)
    (fun i => hfac.cluster_deriv_ne_zero hinj i)
    (hfac.pencil_continuousOn hz hh)
    (hfac.pencil_differentiableOn hz hh)
    hB n

/-! ### Axiom footprint -/

/--
info: 'Shields.FactoredOn.cluster_deriv_ne_zero' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms Shields.FactoredOn.cluster_deriv_ne_zero

/--
info: 'Shields.FactoredOn.pencil_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Shields.FactoredOn.pencil_ne_zero

/--
info: 'ExtSinc.det_staircase_cluster_of_factoredOn' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms det_staircase_cluster_of_factoredOn

end ExtSinc
