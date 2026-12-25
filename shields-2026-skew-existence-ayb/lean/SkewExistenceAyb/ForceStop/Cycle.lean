/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# `app:forces`: the class and orbit sums

The arguments on the cycle used from `subsec:stopped-pressures` to `subsec:edge-selection` of
`lem:force-stop`, on a finite additive group (in the paper `ℤ/b`): the mean over a class with one
lost point, restoring a single increment, the orbit under a shift with one edge missing, and a
class carrying a single node.
-/

namespace SkewExistenceAyb.ForceStop

open Finset

variable {G K : Type*} [AddCommGroup G] [Field K] [CharZero K]

omit [CharZero K] in
/-- **The visible mean** (`subsec:preceding-step`): an increment by a shift of the class sums to
zero on each class. -/
theorem sum_increment_eq_zero (H : AddSubgroup G) [Fintype H] (F : G → K) {α : G} (hα : α ∈ H)
    (x : G) : ∑ g : H, (F (x + g + α) - F (x + g)) = 0 := by
  rw [sum_sub_distrib, sub_eq_zero]
  refine Fintype.sum_equiv (Equiv.addRight (⟨α, hα⟩ : H)) _ _ fun g => ?_
  simp [add_assoc]

/-- **A class with one lost point** (`subsec:stopped-pressures`, `subsec:preceding-step`,
`subsec:bottom-row`).  The equation `E + L = 0` holds on the class of `x` except possibly at one
point, the visible part `E` sums to zero over the class and vanishes at that point, and the post
part `L` is constant on the class.  A class of at least two points then has `L = 0`. -/
theorem post_eq_zero_of_punctured_mean (H : AddSubgroup G) [Fintype H] (two : 1 < Fintype.card H)
    (E L : G → K) (x : G) (g₀ : H) (eq : ∀ g : H, g ≠ g₀ → E (x + g) + L (x + g) = 0)
    (mean : ∑ g : H, E (x + g) = 0) (lost : E (x + g₀) = 0) (const : ∀ g ∈ H, L (x + g) = L x) :
    L x = 0 := by
  classical
  have total : ∑ g : H, (E (x + g) + L (x + g)) = E (x + g₀) + L (x + g₀) :=
    sum_eq_single_of_mem g₀ (mem_univ _) fun g _ hg => eq g hg
  rw [sum_add_distrib, mean, zero_add, lost, zero_add, const _ g₀.2,
    sum_congr rfl fun (g : H) _ => const _ g.2, sum_const, nsmul_eq_mul, card_univ] at total
  have h : ((Fintype.card H : K) - 1) * L x = 0 := by rw [sub_mul, one_mul, total, sub_self]
  refine (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 ?_)
  exact_mod_cast two.ne'

omit [CharZero K] in
/-- **Restoring one increment** (`eq:post-divisor`): on a finite cycle the increments of any shift
sum to zero, so if all but one vanish then the shift is a period. -/
theorem periodic_of_all_but_one [Finite G] (f : G → K) (a h₀ : G)
    (h : ∀ x, x ≠ h₀ → f (x + a) = f x) : ∀ x, f (x + a) = f x := by
  classical
  have := Fintype.ofFinite G
  have total : ∑ x, (f (x + a) - f x) = 0 := by
    rw [sum_sub_distrib, sub_eq_zero]
    exact Fintype.sum_equiv (Equiv.addRight a) _ _ fun _ => rfl
  rw [sum_eq_single_of_mem h₀ (mem_univ _) fun x _ hx => by rw [h x hx, sub_self],
    sub_eq_zero] at total
  intro x
  by_cases hx : x = h₀
  · exact hx ▸ total
  · exact h x hx

/-- **The confinement step** (`subsec:preceding-step`).  If the post part
`Δ_T P_i + α_i Δ_i B` vanishes on a class on which `T` is a shift of the class and `Δ_i B` is
constant and nonzero, then `α_i = 0`. -/
theorem coefficient_eq_zero_of_post (H : AddSubgroup G) [Finite H] (P B : G → K) {T i : G}
    (hT : T ∈ H) (x : G) (α : K) (hB : ∀ g ∈ H, B (x + g + i) - B (x + g) = B (x + i) - B x)
    (post : ∀ g : H, (P (x + g + T) - P (x + g)) + α * (B (x + g + i) - B (x + g)) = 0)
    (moved : B (x + i) ≠ B x) : α = 0 := by
  have := Fintype.ofFinite H
  have total : ∑ g : H, ((P (x + g + T) - P (x + g)) + α * (B (x + g + i) - B (x + g))) = 0 :=
    sum_eq_zero fun g _ => post g
  rw [sum_add_distrib, sum_increment_eq_zero H P hT, zero_add,
    sum_congr rfl fun (g : H) _ => congrArg (α * ·) (hB _ g.2), sum_const, nsmul_eq_mul,
    card_univ] at total
  rcases mul_eq_zero.1 total with h | h
  · exact absurd h (by exact_mod_cast (Fintype.card_ne_zero (α := H)))
  · exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 moved)

/-! ### The orbit under a shift (`subsec:post-orbit`) -/

omit [CharZero K] in
/-- Along the orbit of `x` under `a`, edges of increment `-R` accumulate. -/
theorem orbit_value (P : G → K) (a x : G) (R : K) {j : ℕ}
    (edge : ∀ k < j, P (x + (k + 1) • a) - P (x + k • a) = -R) :
    P (x + j • a) = P x - j * R := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := edge j (Nat.lt_succ_self j)
    rw [sub_eq_iff_eq_add, ih fun k hk => edge k (hk.trans (Nat.lt_succ_self j))] at h
    rw [h]
    push_cast
    ring

/-- **An unpunctured orbit**: if all `n` edges of a closed orbit have increment `-R`,
then `R = 0`. -/
theorem eq_zero_of_closed_orbit (P : G → K) (a x : G) (R : K) {n : ℕ} (n0 : 0 < n)
    (closed : n • a = 0) (edge : ∀ k < n, P (x + (k + 1) • a) - P (x + k • a) = -R) : R = 0 := by
  have h := orbit_value P a x R edge
  rw [closed, add_zero, eq_comm, sub_eq_self] at h
  exact (mul_eq_zero.1 h).resolve_left (by exact_mod_cast n0.ne')

omit [CharZero K] in
/-- **The missing edge** (`eq:charged-edge`).  On a closed orbit of length `n` whose first `n - 1`
edges have increment `-R`, the remaining edge has increment `(n - 1) R`. -/
theorem missing_edge (P : G → K) (a x : G) (R : K) {n : ℕ} (n0 : 0 < n)
    (edge : ∀ k < n - 1, P (x + (k + 1) • a) - P (x + k • a) = -R) :
    P x - P (x + (n - 1) • a) = ((n : K) - 1) * R := by
  rw [orbit_value P a x R edge, Nat.cast_sub n0, Nat.cast_one]
  ring

/-- **Two low nodes** (`subsec:post-orbit`): on an orbit with one missing edge, two distinct nodes
with values in a subfield `K₀` put `R` in `K₀`. -/
theorem mem_of_two_nodes (K₀ : Subfield K) (P : G → K) (a x : G) (R : K) {n j l : ℕ}
    (edge : ∀ k < n - 1, P (x + (k + 1) • a) - P (x + k • a) = -R) (hj : j < n) (hl : l < n)
    (ne : j ≠ l) (mj : P (x + j • a) ∈ K₀) (ml : P (x + l • a) ∈ K₀) : R ∈ K₀ := by
  have value : ∀ k < n, P (x + k • a) = P x - k * R := fun k hk =>
    orbit_value P a x R fun i hi => edge i (by omega)
  have diff : ((l : K) - j) * R ∈ K₀ := by
    have h := sub_mem mj ml
    rw [value j hj, value l hl] at h
    convert h using 1
    ring
  have ne0 : (l : K) - j ≠ 0 := sub_ne_zero.2 (by exact_mod_cast ne.symm)
  have low : (l : K) - j ∈ K₀ := sub_mem (natCast_mem K₀ l) (natCast_mem K₀ j)
  have h := mul_mem (inv_mem low) diff
  rwa [inv_mul_cancel_left₀ ne0] at h

/-! ### A class with one node (`subsec:edge-selection`) -/

omit [CharZero K] in
/-- **The value at the only node.**  `R = T + ∑ Δ_{α_s} F_s` with all shifts `α_s` on the class
and `T` constant on it.  If `R` vanishes on the class of `x` except at `x`, then `R x` is the class
size times `T x`. -/
theorem single_node_value {ι : Type*} (H : AddSubgroup G) [Fintype H] (s : Finset ι) (α : ι → G)
    (hα : ∀ i ∈ s, α i ∈ H) (F : ι → G → K) (R T : G → K) (x : G)
    (hR : ∀ g : H, R (x + g) = T (x + g) + ∑ i ∈ s, (F i (x + g + α i) - F i (x + g)))
    (zero : ∀ g : H, g ≠ 0 → R (x + g) = 0) (const : ∀ g ∈ H, T (x + g) = T x) :
    R x = Fintype.card H * T x := by
  classical
  have total : ∑ g : H, R (x + g) = R x := by
    rw [sum_eq_single_of_mem (0 : H) (mem_univ _) fun g _ hg => zero g hg]
    simp
  rw [← total, sum_congr rfl fun g _ => hR g, sum_add_distrib, sum_comm,
    sum_eq_zero fun i hi => sum_increment_eq_zero H (F i) (hα i hi) x, add_zero,
    sum_congr rfl fun (g : H) _ => const _ g.2, sum_const, nsmul_eq_mul, card_univ]

end SkewExistenceAyb.ForceStop
