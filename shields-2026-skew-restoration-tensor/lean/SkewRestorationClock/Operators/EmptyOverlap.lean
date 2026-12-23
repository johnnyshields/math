/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/EmptyOverlap.lean (border matching and window readout)
import SkewRestorationClock.Operators.Energy

/-!
# The summation step of the empty-overlap case

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, «Empty overlap»).

Let `x_0, …, x_M` be vectors (the entries on the greatest disputed private diagonal) over a formally
real field, and let the adjacent equations
`‖x_{i+1} - x_i‖² = c Σ_j (x_{i+1} - x_i)_j` (`i < M`) and the long-edge equation
`‖x_M - x_0‖² = -c Σ_j (x_M - x_0)_j` (opposite signed coefficients by reflection) hold.  Then
the sum of the adjacent equations and the long-edge equation has right side
`c (Σ_j (x_M - x_0)_j) - c (Σ_j (x_M - x_0)_j) = 0`, so all squares vanish and all `x_i` agree
(`empty_overlap_core`).  The equations themselves come from `eq:energy` at `d = 1` and `d = M - 1`
with the constant coefficient of `Z^σ`; they are hypotheses here.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Finset

variable {K : Type*} [Field K] [IsFormallyReal K] {J : Type*} [Fintype J]

/-- **The empty-overlap summation**: the adjacent equations and the long-edge equation force all
vectors to be equal. -/
theorem empty_overlap_core (M : ℕ) (x : ℕ → J → K) (c : K)
    (hadj : ∀ i < M, ∑ j, (x (i + 1) j - x i j) * (x (i + 1) j - x i j) =
      c * ∑ j, (x (i + 1) j - x i j))
    (hlong : ∑ j, (x M j - x 0 j) * (x M j - x 0 j) = -(c * ∑ j, (x M j - x 0 j))) :
    ∀ i ≤ M, x i = x 0 := by
  have htel : ∑ i ∈ range M, ∑ j, (x (i + 1) j - x i j) = ∑ j, (x M j - x 0 j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_range_sub (fun i => x i j) M
  have hsum : ∑ i ∈ range M, ∑ j, (x (i + 1) j - x i j) * (x (i + 1) j - x i j) +
      ∑ j, (x M j - x 0 j) * (x M j - x 0 j) = 0 := by
    rw [Finset.sum_congr rfl fun i hi => hadj i (Finset.mem_range.mp hi), ← Finset.mul_sum, htel,
      hlong]
    ring
  let a : (Fin M × J) ⊕ J → K := Sum.elim (fun p => x (p.1 + 1) p.2 - x p.1 p.2)
    (fun j => x M j - x 0 j)
  have hz : ∑ t, a t * a t = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [a, Sum.elim_inl, Sum.elim_inr]
    rw [← hsum, Fin.sum_univ_eq_sum_range (fun i => ∑ j, (x (i + 1) j - x i j) *
      (x (i + 1) j - x i j)) M]
  have h0 := eq_zero_of_sum_mul_self_eq_zero Finset.univ a hz
  have hstep : ∀ i < M, x (i + 1) = x i := by
    intro i hi
    funext j
    have := h0 (Sum.inl (⟨i, hi⟩, j)) (Finset.mem_univ _)
    simpa [a, sub_eq_zero] using this
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    rw [hstep i (by omega), ih (by omega)]

end SkewRestorationClock.Operators
