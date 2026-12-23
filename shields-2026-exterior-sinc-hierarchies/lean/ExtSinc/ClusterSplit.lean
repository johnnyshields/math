/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.PacketDeform
import ExtSinc.ClusterResidue

/-!
# The subset decomposition does not need simple poles

`ClusterResidue.circleIntegralPow_cluster_split` proves the `k`-fold decomposition of §6
`thm:exterior-cluster` (iii) of `../shields-2026-exterior-sinc-hierarchies.tex` for a cluster of
**distinct simple** poles, and both halves of its conclusion carry that hypothesis: the sum over
the subsets `T` of variables left on the outer contour, and the closed form
`(-2πi)^k k!\,Δ(a)^2\prod_ib_ia_i^e` of the term where every variable took a residue.

Only the second half needs it.  The decomposition itself consumes the one-variable deformation
solely through its *shape* — that each slot's coefficient integral splits as an outer integral
plus something depending on the exponent alone.  `circleIntegralPow_split_of_slot` takes that
shape as the hypothesis, so the subset sum is available for any slot deformation whatever.

Two instances follow.  With the simple-pole deformation the leading term evaluates by
`permPairSum_residue` and `circleIntegralPow_split_residue` reproduces the original conclusion,
which is what checks that nothing was lost in the abstraction.  With the collision-safe
`PacketDeform.circleIntegral_zpow_deform_packet` the same decomposition holds **through a
collision**, the residue sum replaced by one divided difference; that is
`circleIntegralPow_packet_split`, and it is the case `lem:edge-packet` needs at the boundary
pair.

What is still open at a collision is the closed form of the leading term.  For distinct poles it
factors over the slots, each contributing `∑_ib_ia_i^m`; a packet's contribution does not factor
that way, and evaluating `permPairSum e (fun _ m => Λ m)` for the packet's `Λ` is a separate
combinatorial step.  The amplitude that step would produce is separately known to survive the
collision — `ClusterDiscriminant.prod_deriv_eq` — so what remains there is bookkeeping, not
analysis.

## Main results

* `circleIntegralPow_split_of_slot` — **the decomposition, over an arbitrary slot deformation**.
* `circleIntegralPow_split_residue` — the simple-pole conclusion recovered from it.
* `circleIntegralPow_packet_split` — the decomposition at a packet, no distinctness hypothesis.

Sorry-free.
-/

open scoped Real
open Complex Filter Metric Set Topology

namespace ExtSinc

/-! ### The decomposition, over an arbitrary slot deformation -/

/-- **The subset decomposition of `thm:exterior-cluster` (iii), with no hypothesis on the
poles.**  Whenever each slot's coefficient integral splits as an outer integral plus a term `Λ m`
depending only on the exponent, the `k`-fold integral splits over the subsets of slots that took
the outer piece.

Nothing here knows what `Λ` is: `ClusterResidue.circleIntegral_zpow_deform` produces it as a
residue sum, `PacketDeform.circleIntegral_zpow_deform_packet` as a divided difference, and the
decomposition is the same either way. -/
theorem circleIntegralPow_split_of_slot {k : ℕ} {ρ R : ℝ} (hρ : 0 < ρ) {G : ℂ → ℂ}
    (hGρ : ContinuousOn G (Metric.sphere 0 ρ)) (Λ : ℤ → ℂ)
    (hsplit : ∀ m : ℤ, (∮ z in C(0, ρ), G z * z ^ m)
      = (∮ z in C(0, R), G z * z ^ m) + Λ m) (e : ℤ) :
    circleIntegralPow k ρ (fun t => vandermondeProd t ^ 2 * ∏ j, G (t j) * t j ^ e)
      = permPairSum e (fun _ : Fin k => fun m : ℤ => Λ m)
        + ∑ T ∈ ((Finset.univ : Finset (Fin k)).powerset).erase ∅,
            permPairSum e fun j m =>
              if j ∈ T then (∮ z in C(0, R), G z * z ^ m) else Λ m := by
  classical
  have hfun : (fun _ : Fin k => fun m : ℤ => ∮ z in C(0, ρ), G z * z ^ m)
      = fun j : Fin k => fun m : ℤ =>
          (fun _ : Fin k => fun m : ℤ => ∮ z in C(0, R), G z * z ^ m) j m
            + (fun _ : Fin k => fun m : ℤ => Λ m) j m := by
    funext j m
    exact hsplit m
  rw [circleIntegralPow_vandermondeSq hρ hGρ e, hfun, permPairSum_add,
    ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset (Finset.univ : Finset (Fin k)))]
  refine congrArg₂ _ ?_ rfl
  have hempty : (fun j : Fin k => fun m : ℤ =>
        if j ∈ (∅ : Finset (Fin k)) then (∮ z in C(0, R), G z * z ^ m) else Λ m)
      = fun _ : Fin k => fun m : ℤ => Λ m := by
    funext j m
    simp
  rw [hempty]

/-- The simple-pole conclusion, recovered from the abstract split.  This is
`ClusterResidue.circleIntegralPow_cluster_split`'s statement with the deformation taken as a
hypothesis rather than derived, and it is what confirms the abstraction lost nothing. -/
theorem circleIntegralPow_split_residue {k : ℕ} {ρ R : ℝ} (hρ : 0 < ρ) {G : ℂ → ℂ}
    (hGρ : ContinuousOn G (Metric.sphere 0 ρ)) (a b : Fin k → ℂ) (hane : ∀ i, a i ≠ 0)
    (hsplit : ∀ m : ℤ, (∮ z in C(0, ρ), G z * z ^ m)
      = (∮ z in C(0, R), G z * z ^ m) + -(2 * π * I) * ∑ i, b i * a i ^ m) (e : ℤ) :
    circleIntegralPow k ρ (fun t => vandermondeProd t ^ 2 * ∏ j, G (t j) * t j ^ e)
      = (-(2 * π * I)) ^ k * (Nat.factorial k : ℂ)
          * (vandermondeProd a ^ 2 * ∏ i, b i * a i ^ e)
        + ∑ T ∈ ((Finset.univ : Finset (Fin k)).powerset).erase ∅,
            permPairSum e fun j m => if j ∈ T then (∮ z in C(0, R), G z * z ^ m)
              else -(2 * π * I) * ∑ i, b i * a i ^ m := by
  rw [circleIntegralPow_split_of_slot hρ hGρ _ hsplit e,
    permPairSum_residue (-(2 * π * I)) a b hane e]

/-! ### The decomposition at a packet -/

/-- **The decomposition through a collision.**  For a numerator holomorphic on the annulus and a
single packet of poles, the `k`-fold integral splits over the subsets of variables left on the
outer contour exactly as in the simple-pole case, with each residue sum replaced by one divided
difference.

There is no distinctness hypothesis on `α` and `β`.  The leading term is left as
`permPairSum e (fun _ m => Λ m)`: it is the collision's replacement for
`eq:exterior-amplitude`, and evaluating it in closed form is a separate step. -/
theorem circleIntegralPow_packet_split {k : ℕ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) {U : Set ℂ}
    (hU : IsOpen U) (hUsub : Metric.closedBall 0 R \ Metric.ball 0 ρ ⊆ U) (hU0 : (0 : ℂ) ∉ U)
    {V : ℂ → ℂ} (hV : DifferentiableOn ℂ V U) {α β : ℂ}
    (hα : ρ < ‖α‖ ∧ ‖α‖ < R) (hβ : ρ < ‖β‖ ∧ ‖β‖ < R) (e : ℤ) :
    circleIntegralPow k ρ (fun t => vandermondeProd t ^ 2
        * ∏ j, (V (t j) / ((t j - α) * (t j - β))) * t j ^ e)
      = permPairSum e
          (fun _ : Fin k => fun m : ℤ => -(2 * π * I) * dslope (fun z => V z * z ^ m) α β)
        + ∑ T ∈ ((Finset.univ : Finset (Fin k)).powerset).erase ∅,
            permPairSum e fun j m =>
              if j ∈ T then (∮ z in C(0, R), V z / ((z - α) * (z - β)) * z ^ m)
              else -(2 * π * I) * dslope (fun z => V z * z ^ m) α β := by
  have hR : 0 < R := lt_of_lt_of_le hρ hρR
  have hsphρ : Metric.sphere (0 : ℂ) ρ ⊆ U := by
    intro z hz
    have hzn : ‖z‖ = ρ := by simpa [Complex.dist_eq] using hz
    refine hUsub ⟨?_, ?_⟩
    · simp only [mem_closedBall, dist_zero_right, hzn]; exact hρR
    · simp only [mem_ball, dist_zero_right, hzn]; exact lt_irrefl ρ
  have hne : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, (z - α) * (z - β) ≠ 0 := by
    intro z hz
    have hzn : ‖z‖ = ρ := by simpa [Complex.dist_eq] using hz
    refine mul_ne_zero (fun h0 => ?_) (fun h0 => ?_)
    · exact absurd (by rw [← sub_eq_zero.mp h0, hzn]) (ne_of_gt hα.1)
    · exact absurd (by rw [← sub_eq_zero.mp h0, hzn]) (ne_of_gt hβ.1)
  have hGρ : ContinuousOn (fun z => V z / ((z - α) * (z - β))) (Metric.sphere 0 ρ) :=
    (hV.continuousOn.mono hsphρ).div
      ((continuousOn_id.sub continuousOn_const).mul (continuousOn_id.sub continuousOn_const)) hne
  refine circleIntegralPow_split_of_slot hρ hGρ _ (fun m => ?_) e
  have hcρ : (∮ z in C(0, ρ), V z / ((z - α) * (z - β)) * z ^ m)
      = ∮ z in C(0, ρ), V z * z ^ m / ((z - α) * (z - β)) :=
    circleIntegral.integral_congr hρ.le fun z _ => by rw [div_mul_eq_mul_div]
  have hcR : (∮ z in C(0, R), V z / ((z - α) * (z - β)) * z ^ m)
      = ∮ z in C(0, R), V z * z ^ m / ((z - α) * (z - β)) :=
    circleIntegral.integral_congr hR.le fun z _ => by rw [div_mul_eq_mul_div]
  rw [hcρ, hcR, circleIntegral_zpow_deform_packet hρ hρR hU hUsub hU0 hV hα hβ m]
  ring

/-! ### Axiom footprint -/

/--
info: 'ExtSinc.circleIntegralPow_split_of_slot' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms circleIntegralPow_split_of_slot

/--
info: 'ExtSinc.circleIntegralPow_split_residue' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms circleIntegralPow_split_residue

/--
info: 'ExtSinc.circleIntegralPow_packet_split' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms circleIntegralPow_packet_split

end ExtSinc
