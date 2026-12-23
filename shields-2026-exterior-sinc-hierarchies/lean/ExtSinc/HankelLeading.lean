/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.ClusterSplit

/-!
# The leading term is a Hankel determinant

`ClusterSplit.circleIntegralPow_split_of_slot` leaves the term in which every slot took the
deformation's residue piece as `permPairSum e (fun _ m => Λ m)`, and `ClusterResidue`
evaluates it only when `Λ` is a residue sum over `k` **distinct** poles — which is what the
collision breaks.  It has a closed form for *every* `Λ`:
\[
  \mathrm{permPairSum}_e(\Lambda)=k!\,\det\bigl[\Lambda(i+j+e)\bigr]_{i,j<k}.
\]

The reindexing is one substitution.  In `∑_{σ,τ}\mathrm{sgn}\,σ\,\mathrm{sgn}\,τ\prod_j
Λ(σj+τj+e)`, put `τ = ρσ`: the signs collapse to `sgn ρ` because `sgn σ` is a unit squared, the
product reindexes along `σ` to `∏_iΛ(i+ρi+e)`, and what is left no longer mentions `σ` — so the
outer sum contributes the factor `k!` and the inner one is the Leibniz expansion of the Hankel
matrix.

Two things follow.  `permPairSum_residue`'s hypothesis-free generalization is
`permPairSum_const`, and the collision case of §6 `thm:exterior-cluster` (iii) of
`../shields-2026-exterior-sinc-hierarchies.tex` acquires the leading term it was missing:
`circleIntegralPow_packet_leading` evaluates it as a Hankel determinant of divided differences,
with **no distinctness hypothesis**.  Comparing the two evaluations gives the classical
factorization `det[∑_i b_ia_i^{p+q+e}] = Δ(a)^2∏_ib_ia_i^e` as a corollary.

## Main results

* `permPairSum_const` — **the closed form**, for every `Λ`.
* `hankel_det_of_residue_sum` — the classical Vandermonde factorization, as a corollary.
* `circleIntegralPow_packet_leading` — **the `k`-fold decomposition's leading term at a packet**.
* `circleIntegralPow_packet_full` — and the decomposition complete, no distinctness anywhere.

Sorry-free.
-/

open scoped Real
open Complex Filter Metric Set Topology

namespace ExtSinc

/-! ### The closed form -/

/-- **The all-residue term is a Hankel determinant.**  Substituting `τ = ρσ` collapses the sign
pair to `sgn ρ`, reindexes the product along `σ`, and leaves an expression free of `σ` — so the
outer sum is a factor of `k!` and the inner one is the Leibniz expansion.

No hypothesis on `Λ`: this is where `permPairSum_residue`'s `k` distinct poles were needed and are
not. -/
theorem permPairSum_const {k : ℕ} (e : ℤ) (Λ : ℤ → ℂ) :
    permPairSum e (fun _ : Fin k => Λ)
      = (Nat.factorial k : ℂ)
        * (Matrix.of fun i j : Fin k => Λ (((i : ℕ) : ℤ) + ((j : ℕ) : ℤ) + e)).det := by
  classical
  have hdet :=
    Matrix.det_apply' (Matrix.of fun i j : Fin k => Λ (((i : ℕ) : ℤ) + ((j : ℕ) : ℤ) + e))
  rw [permPairSum, Fintype.sum_prod_type]
  have key : ∀ σ : Equiv.Perm (Fin k),
      (∑ τ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)
          * ∏ j, Λ (permPairExp (σ, τ) e j))
        = ∑ ρ : Equiv.Perm (Fin k), ((Equiv.Perm.sign ρ : ℤ) : ℂ)
            * ∏ i, Λ (((ρ i : ℕ) : ℤ) + ((i : ℕ) : ℤ) + e) := by
    intro σ
    rw [← Equiv.sum_comp (Equiv.mulRight σ) fun τ : Equiv.Perm (Fin k) =>
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)
        * ∏ j, Λ (permPairExp (σ, τ) e j)]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    simp only [Equiv.coe_mulRight]
    have hsign : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign (ρ * σ) : ℤ) : ℂ)
        = ((Equiv.Perm.sign ρ : ℤ) : ℂ) := by
      rw [map_mul, Units.val_mul, Int.cast_mul]
      have hsq : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> norm_num
      calc ((Equiv.Perm.sign σ : ℤ) : ℂ)
            * (((Equiv.Perm.sign ρ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ))
          = (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ))
            * ((Equiv.Perm.sign ρ : ℤ) : ℂ) := by ring
        _ = ((Equiv.Perm.sign ρ : ℤ) : ℂ) := by rw [hsq, one_mul]
    have hprod : (∏ j, Λ (permPairExp (σ, ρ * σ) e j))
        = ∏ i, Λ (((ρ i : ℕ) : ℤ) + ((i : ℕ) : ℤ) + e) := by
      rw [← Equiv.prod_comp σ fun i => Λ (((ρ i : ℕ) : ℤ) + ((i : ℕ) : ℤ) + e)]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [permPairExp, Equiv.Perm.mul_apply]
      congr 1
      ring
    rw [hsign, hprod]
  rw [Finset.sum_congr rfl fun σ (_ : σ ∈ Finset.univ) => key σ, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, hdet, nsmul_eq_mul]
  rfl

/-- The same with a scalar pulled out of every slot, which is the shape the deformation
produces. -/
theorem permPairSum_const_smul {k : ℕ} (e : ℤ) (c : ℂ) (Λ : ℤ → ℂ) :
    permPairSum e (fun _ : Fin k => fun m => c * Λ m)
      = (Nat.factorial k : ℂ) * c ^ k
        * (Matrix.of fun i j : Fin k => Λ (((i : ℕ) : ℤ) + ((j : ℕ) : ℤ) + e)).det := by
  have hM : (Matrix.of fun i j : Fin k => c * Λ (((i : ℕ) : ℤ) + ((j : ℕ) : ℤ) + e))
      = c • Matrix.of fun i j : Fin k => Λ (((i : ℕ) : ℤ) + ((j : ℕ) : ℤ) + e) := by
    ext i j
    simp
  rw [permPairSum_const e (fun m => c * Λ m), hM, Matrix.det_smul, Fintype.card_fin]
  ring

/-! ### Consistency with the simple-pole evaluation -/

/-- **The classical Vandermonde factorization of a Hankel determinant**, as a corollary: comparing
the two evaluations of the same `permPairSum` gives
`det[∑_i b_ia_i^{p+q+e}] = Δ(a)^2∏_ib_ia_i^e`.  Nothing is lost in passing to the Hankel form. -/
theorem hankel_det_of_residue_sum {k : ℕ} (a b : Fin k → ℂ) (ha : ∀ i, a i ≠ 0) (e : ℤ) :
    (Matrix.of fun p q : Fin k =>
        ∑ i, b i * a i ^ (((p : ℕ) : ℤ) + ((q : ℕ) : ℤ) + e)).det
      = vandermondeProd a ^ 2 * ∏ i, b i * a i ^ e := by
  have h1 := permPairSum_residue (1 : ℂ) a b ha e
  have h2 := permPairSum_const_smul (k := k) e 1 (fun m => ∑ i, b i * a i ^ m)
  have hfac : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [h2] at h1
  simp only [one_pow, one_mul, mul_one] at h1
  exact mul_left_cancel₀ hfac h1

/-! ### The leading term at a packet -/

/-- **Paper §6 `thm:exterior-cluster` (iii), the collision case's leading term.**  Where
`ClusterResidue` produced `(-2πi)^kk!\,Δ(a)^2\prod_ib_ia_i^e` for `k` distinct simple poles, a
packet produces the Hankel determinant of the divided differences — with **no distinctness
hypothesis**, since `dslope` carries the collision.

Together with `ClusterSplit.circleIntegralPow_packet_split` this is the whole decomposition at a
packet: leading term in closed form, plus the subset sum over the variables left on the outer
contour. -/
theorem circleIntegralPow_packet_leading {k : ℕ} (e : ℤ) (V : ℂ → ℂ) (α β : ℂ) :
    permPairSum e
        (fun _ : Fin k => fun m => -(2 * Real.pi * I) * dslope (fun z => V z * z ^ m) α β)
      = (Nat.factorial k : ℂ) * (-(2 * Real.pi * I)) ^ k
        * (Matrix.of fun i j : Fin k =>
            dslope (fun z => V z * z ^ (((i : ℕ) : ℤ) + ((j : ℕ) : ℤ) + e)) α β).det :=
  permPairSum_const_smul e _ _

/-- **The `k`-fold decomposition at a packet, complete.**  Leading term in closed form — a Hankel
determinant of divided differences — plus the subset sum over the variables left on the outer
contour.  There is **no distinctness hypothesis anywhere in the statement**: the deformation, the
subset decomposition and the leading term are each collision-safe, so the whole of
`thm:exterior-cluster` (iii) now reads through a collision. -/
theorem circleIntegralPow_packet_full {k : ℕ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) {U : Set ℂ}
    (hU : IsOpen U) (hUsub : Metric.closedBall 0 R \ Metric.ball 0 ρ ⊆ U) (hU0 : (0 : ℂ) ∉ U)
    {V : ℂ → ℂ} (hV : DifferentiableOn ℂ V U) {α β : ℂ}
    (hα : ρ < ‖α‖ ∧ ‖α‖ < R) (hβ : ρ < ‖β‖ ∧ ‖β‖ < R) (e : ℤ) :
    circleIntegralPow k ρ (fun t => vandermondeProd t ^ 2
        * ∏ j, (V (t j) / ((t j - α) * (t j - β))) * t j ^ e)
      = (Nat.factorial k : ℂ) * (-(2 * Real.pi * I)) ^ k
          * (Matrix.of fun i j : Fin k =>
              dslope (fun z => V z * z ^ (((i : ℕ) : ℤ) + ((j : ℕ) : ℤ) + e)) α β).det
        + ∑ T ∈ ((Finset.univ : Finset (Fin k)).powerset).erase ∅,
            permPairSum e fun j m =>
              if j ∈ T then (∮ z in C(0, R), V z / ((z - α) * (z - β)) * z ^ m)
              else -(2 * Real.pi * I) * dslope (fun z => V z * z ^ m) α β := by
  rw [circleIntegralPow_packet_split hρ hρR hU hUsub hU0 hV hα hβ e,
    circleIntegralPow_packet_leading e V α β]

/-! ### Axiom footprint -/

/--
info: 'ExtSinc.permPairSum_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms permPairSum_const

/--
info: 'ExtSinc.hankel_det_of_residue_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hankel_det_of_residue_sum

/--
info: 'ExtSinc.circleIntegralPow_packet_leading' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms circleIntegralPow_packet_leading

/--
info: 'ExtSinc.circleIntegralPow_packet_full' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms circleIntegralPow_packet_full

end ExtSinc
