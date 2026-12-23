/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.PacketRegularization
import ExtSinc.ContourAndreief

/-!
# The residue--Vandermonde factor at any multiplicity

Formalizes the identity that makes §6 `lem:packet-regularization` of
`../shields-2026-exterior-sinc-hierarchies.tex` work at a cluster of any size, and that
`lem:confluent-inner` applies at a simultaneous confluence: for a function factored on a disk as
`F = ∏_i (z - a_i) · u` with `u` nonvanishing,
\[
  \prod_i F'(a_i)=(-1)^{k(k-1)/2}\,\Delta(a)^2\prod_i u(a_i).
\]

The point is what this says about `eq:exterior-amplitude`.  That amplitude carries
`Δ(a)²/∏_i F'(a_i)`, an expression whose numerator and denominator both vanish when two members
of the cluster collide.  The identity above evaluates it, away from the collision, as
`(-1)^{k(k-1)/2}/∏_i u(a_i)` — and the right-hand side involves no differences of nodes at all.
It is holomorphic in whatever the nodes depend on and nonzero wherever `u` is, through the
collision as much as away from it.  `PacketRegularization.packet_discriminant_of_factoredOn` is
the case `k = 2` of exactly this.

Two things are worth separating.  The **identity** `prod_deriv_eq` holds with no distinctness
hypothesis: both sides vanish together at a collision, and it is a statement about a product, not
a quotient.  The **quotient** form `vandermondeSq_div_prod_deriv` needs the nodes distinct, since
at a collision the left side is `0/0`, which is `0` in Lean and is not the extension.  Reading the
first as licensing the second at a collision is the error the regularization exists to avoid; the
extension is the right-hand side, asserted as a definition of the extended object rather than
derived from the quotient.

## Main results

* `deriv_factored_at_node` — `F'(a_i) = u(a_i)·∏_{j≠i}(a_i - a_j)`, no distinctness needed, and
  only differentiability at the node.
* `prod_erase_sub_eq` — `∏_i ∏_{j≠i}(a_i - a_j) = (-1)^{k(k-1)/2}Δ(a)²`.
* `prod_deriv_eq` — the identity, and `prod_deriv_ne_zero` its nonvanishing off the collision.
* `vandermondeSq_div_prod_deriv` — the quotient form, at distinct nodes.
* `FactoredOn.prod_deriv_eq` — the same for the paper's zero-count structure.

Sorry-free.
-/

open Complex Finset

namespace ExtSinc

variable {k : ℕ} {a : Fin k → ℂ} {u : ℂ → ℂ}

/-! ### The derivative at a node -/

/-- The monic factor of a cluster, with one node removed. -/
private theorem prod_eq_erase_mul (a : Fin k → ℂ) (i : Fin k) (z : ℂ) :
    (∏ j, (z - a j)) = (z - a i) * ∏ j ∈ Finset.univ.erase i, (z - a j) :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

/-- **The derivative of the monic cluster factor at one of its nodes.**  At a repeated node both
sides are zero, so no distinctness is assumed. -/
theorem deriv_prod_sub_at (a : Fin k → ℂ) (i : Fin k) :
    deriv (fun z => ∏ j, (z - a j)) (a i) = ∏ j ∈ Finset.univ.erase i, (a i - a j) := by
  have hQ : Differentiable ℂ fun z : ℂ => ∏ j ∈ Finset.univ.erase i, (z - a j) := by fun_prop
  have hd : HasDerivAt (fun z : ℂ => (z - a i) * ∏ j ∈ Finset.univ.erase i, (z - a j))
      (1 * (∏ j ∈ Finset.univ.erase i, (a i - a j))
        + (a i - a i) * deriv (fun z : ℂ => ∏ j ∈ Finset.univ.erase i, (z - a j)) (a i))
      (a i) :=
    ((hasDerivAt_id (a i)).sub_const _).mul (hQ (a i)).hasDerivAt
  have hfun : (fun z : ℂ => ∏ j, (z - a j))
      = fun z : ℂ => (z - a i) * ∏ j ∈ Finset.univ.erase i, (z - a j) :=
    funext (prod_eq_erase_mul a i)
  rw [hfun, hd.deriv]
  ring

/-- **The derivative of a factored function at one of its nodes**,
`F'(a_i) = u(a_i)∏_{j≠i}(a_i-a_j)`.  The cofactor's own derivative drops out because the monic
factor vanishes at the node, so only differentiability *at that node* is needed. -/
theorem deriv_factored_at_node (a : Fin k → ℂ) {i : Fin k} (hu : DifferentiableAt ℂ u (a i)) :
    deriv (fun z => (∏ j, (z - a j)) * u z) (a i)
      = u (a i) * ∏ j ∈ Finset.univ.erase i, (a i - a j) := by
  have hP : Differentiable ℂ fun z : ℂ => ∏ j, (z - a j) := by fun_prop
  have hd : HasDerivAt (fun z : ℂ => (∏ j, (z - a j)) * u z)
      (deriv (fun z : ℂ => ∏ j, (z - a j)) (a i) * u (a i)
        + (∏ j, (a i - a j)) * deriv u (a i)) (a i) :=
    (hP (a i)).hasDerivAt.mul hu.hasDerivAt
  have hzero : (∏ j, (a i - a j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  rw [hd.deriv, deriv_prod_sub_at a i, hzero]
  ring

/-! ### The off-diagonal product is the Vandermonde square, up to sign -/

private theorem sum_card_Ioi_fin (k : ℕ) :
    ∑ i : Fin k, #(Finset.Ioi i) = k * (k - 1) / 2 := by
  have h1 : ∑ i : Fin k, #(Finset.Ioi i) = ∑ i ∈ Finset.range k, (k - 1 - i) := by
    rw [← Fin.sum_univ_eq_sum_range fun i => k - 1 - i]
    exact Finset.sum_congr rfl fun i _ => Fin.card_Ioi i
  rw [h1, Finset.sum_range_reflect (fun i => i) k]
  exact Finset.sum_range_id k

/-- Each node's off-diagonal product splits at the node. -/
private theorem erase_eq_Iio_union_Ioi (i : Fin k) :
    Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i := by
  ext j
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Iio,
    Finset.mem_Ioi]
  exact ⟨fun h => (lt_or_gt_of_ne h).imp id id, fun h => by rcases h with h | h <;> omega⟩

/-- **The full off-diagonal product is the Vandermonde square, up to a sign.**  Each unordered
pair of nodes appears in both orders, contributing `-(a_j - a_i)²`. -/
theorem prod_erase_sub_eq (a : Fin k → ℂ) :
    (∏ i, ∏ j ∈ Finset.univ.erase i, (a i - a j))
      = (-1) ^ (k * (k - 1) / 2) * vandermondeProd a ^ 2 := by
  have hdisj : ∀ i : Fin k, Disjoint (Finset.Iio i) (Finset.Ioi i) := by
    intro i
    rw [Finset.disjoint_left]
    intro j hj hj'
    exact absurd (Finset.mem_Iio.mp hj) (not_lt_of_gt (Finset.mem_Ioi.mp hj'))
  have hsplit : (∏ i, ∏ j ∈ Finset.univ.erase i, (a i - a j))
      = (∏ i, ∏ j ∈ Finset.Iio i, (a i - a j)) * ∏ i, ∏ j ∈ Finset.Ioi i, (a i - a j) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by
      rw [erase_eq_Iio_union_Ioi i, Finset.prod_union (hdisj i)]
  -- The lower half is the Vandermonde product, reindexed by the pair.
  have hlow : (∏ i, ∏ j ∈ Finset.Iio i, (a i - a j)) = vandermondeProd a := by
    rw [Finset.prod_comm' (t' := (Finset.univ : Finset (Fin k)))
      (s' := fun j : Fin k => Finset.Ioi j) (by intro x y; simp)]
    rfl
  -- The upper half is the same product with every factor negated.
  have hupp : (∏ i, ∏ j ∈ Finset.Ioi i, (a i - a j))
      = (-1) ^ (k * (k - 1) / 2) * vandermondeProd a := by
    have hslot : ∀ i : Fin k, (∏ j ∈ Finset.Ioi i, (a i - a j))
        = (-1) ^ #(Finset.Ioi i) * ∏ j ∈ Finset.Ioi i, (a j - a i) := by
      intro i
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => by ring
    rw [Finset.prod_congr rfl fun i (_ : i ∈ Finset.univ) => hslot i,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_card_Ioi_fin]
    rfl
  rw [hsplit, hlow, hupp]
  ring

/-! ### The identity -/

/-- **The residue--Vandermonde factor of `lem:packet-regularization`, at any multiplicity.**  The
product of the derivatives at the nodes is the Vandermonde square times the product of the
cofactor's values, up to a sign depending only on the cluster size.

No distinctness hypothesis: at a collision both sides vanish. -/
theorem prod_deriv_eq (a : Fin k → ℂ) (hu : ∀ i, DifferentiableAt ℂ u (a i)) :
    (∏ i, deriv (fun z => (∏ j, (z - a j)) * u z) (a i))
      = (-1) ^ (k * (k - 1) / 2) * vandermondeProd a ^ 2 * ∏ i, u (a i) := by
  rw [Finset.prod_congr rfl fun i (_ : i ∈ Finset.univ) => deriv_factored_at_node a (hu i),
    Finset.prod_mul_distrib, ← prod_erase_sub_eq a]
  ring

/-- Distinct nodes have nonvanishing Vandermonde product. -/
theorem vandermondeProd_ne_zero (a : Fin k → ℂ) (hinj : Function.Injective a) :
    vandermondeProd a ≠ 0 := by
  rw [vandermondeProd]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  exact sub_ne_zero.mpr fun hij => absurd (hinj hij) (ne_of_gt (Finset.mem_Ioi.mp hj))

/-- Off the collision the derivatives are all nonzero, so the amplitude's denominator is too. -/
theorem prod_deriv_ne_zero (a : Fin k → ℂ) (hu : ∀ i, DifferentiableAt ℂ u (a i))
    (hinj : Function.Injective a) (hune : ∀ i, u (a i) ≠ 0) :
    (∏ i, deriv (fun z => (∏ j, (z - a j)) * u z) (a i)) ≠ 0 := by
  rw [prod_deriv_eq a hu]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (pow_ne_zero _ (vandermondeProd_ne_zero a hinj)))
    (Finset.prod_ne_zero_iff.mpr fun i _ => hune i)

/-- **The amplitude's residue--Vandermonde weight, evaluated.**  At distinct nodes the quotient
`Δ(a)²/∏_i F'(a_i)` of `eq:exterior-amplitude` is `(-1)^{k(k-1)/2}/∏_i u(a_i)`, an expression in
which no difference of nodes appears.

This is where the regularization comes from: the right-hand side is defined and nonzero at a
collision, so it — not the quotient, which is `0/0` there — is the extension. -/
theorem vandermondeSq_div_prod_deriv (a : Fin k → ℂ) (hu : ∀ i, DifferentiableAt ℂ u (a i))
    (hinj : Function.Injective a) (hune : ∀ i, u (a i) ≠ 0) :
    vandermondeProd a ^ 2 / ∏ i, deriv (fun z => (∏ j, (z - a j)) * u z) (a i)
      = (-1) ^ (k * (k - 1) / 2) / ∏ i, u (a i) := by
  have hU : (∏ i, u (a i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hune i
  have hden := prod_deriv_ne_zero a hu hinj hune
  have hsq : ((-1 : ℂ)) ^ (k * (k - 1) / 2) * (-1) ^ (k * (k - 1) / 2) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [prod_deriv_eq a hu] at hden ⊢
  rw [div_eq_div_iff hden hU]
  linear_combination (-(vandermondeProd a ^ 2 * ∏ i, u (a i))) * hsq

/-! ### The paper's zero-count structure -/

/-- The same identity for `FactoredOn`, whose cofactor is nonvanishing on the disk by
construction — so the extension `(-1)^{k(k-1)/2}/∏_i G(a_i)` is automatically finite and nonzero
whenever the nodes lie in the disk. -/
theorem FactoredOn.prod_deriv_eq {F G : ℂ → ℂ} {c : ℂ} {R : ℝ} {n : ℕ} {b : ℕ → ℂ}
    (h : FactoredOn F c R n b G) (hG : ∀ i : Fin n, DifferentiableAt ℂ G (b i)) :
    (∏ i : Fin n, deriv F (b i))
      = (-1) ^ (n * (n - 1) / 2) * vandermondeProd (fun i : Fin n => b i) ^ 2
          * ∏ i : Fin n, G (b i) := by
  have hfun : F = fun z => (∏ j : Fin n, (z - (fun i : Fin n => b i) j)) * G z := by
    funext z
    rw [h.eq z]
    congr 1
    exact (Fin.prod_univ_eq_prod_range (fun j => z - b j) n).symm
  rw [hfun]
  exact ExtSinc.prod_deriv_eq (fun i : Fin n => b i) hG

/-! ### Axiom footprint -/

/--
info: 'ExtSinc.prod_erase_sub_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms prod_erase_sub_eq

/--
info: 'ExtSinc.prod_deriv_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms prod_deriv_eq

/--
info: 'ExtSinc.vandermondeSq_div_prod_deriv' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms vandermondeSq_div_prod_deriv

/--
info: 'ExtSinc.FactoredOn.prod_deriv_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FactoredOn.prod_deriv_eq

end ExtSinc
