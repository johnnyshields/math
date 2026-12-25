/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Algebra.SkewSums

/-!
# The induction in the grade on a cycle

The step which the arguments for `eq:negative-square` and `eq:nonpositive-square` run on a cycle:
the positive-cost terms of the square, taken with their transposes, vanish one by one, by
induction on the grade and `lem:skew-sums`.
-/

namespace SkewExistenceAyb.ChangeWords

open Finset

variable {G K : Type*} [AddCommGroup G] [Finite G] [Field K] [CharZero K]

/-- **The individual shifts, in increasing grade.**  `a j` is the coefficient of positive cost `j`,
with shift `s j`, and `F w` the list of grade `w`.  Suppose that at every grade `w ≤ N` the sum
over the costs `0 < j < w` of the difference matrices of `a j` and `F (w - j)`, plus its
transpose, vanishes off the diagonal cell `(0, 0)`.  Then every active shift `x + s j` of the cost
`j` is a period of `F (w - j)`. -/
theorem individual_shifts (a F : ℕ → G → K) (s : ℕ → G) (N : ℕ)
    (eq : ∀ w ≤ N, ∀ x y : G, (x, y) ≠ (0, 0) →
      ∑ j ∈ Ico 1 w, (diffMatrix (a j) (F (w - j)) (s j) x y
        + diffMatrix (a j) (F (w - j)) (s j) y x) = 0) :
    ∀ w ≤ N, ∀ j, 0 < j → j < w → ∀ x, a j x ≠ 0 → ∀ g, F (w - j) (g + (x + s j)) =
      F (w - j) g := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro wN
    set A : Fin (w - 1) → G → K := fun i => a (i.val + 1)
    set B : Fin (w - 1) → G → K := fun i => F (w - (i.val + 1))
    set c : Fin (w - 1) → G := fun i => s (i.val + 1)
    have sum : ∀ x y : G, (x, y) ≠ (0, 0) →
        ∑ i, (diffMatrix (A i) (B i) (c i) x y + diffMatrix (A i) (B i) (c i) y x) = 0 := by
      intro x y ne
      rw [← eq w wN x y ne, sum_Ico_eq_sum_range,
        ← Fin.sum_univ_eq_sum_range (fun i => diffMatrix (a (1 + i)) (F (w - (1 + i))) (s (1 + i))
          x y + diffMatrix (a (1 + i)) (F (w - (1 + i))) (s (1 + i)) y x)]
      simp only [A, B, c, add_comm 1]
    have later : ∀ u v : Fin (w - 1), u < v → ∀ σ ∈ shiftGroup (A u) (c u), ∀ i j,
        diffMatrix (A v) (B v) (c v) i (j + σ) = diffMatrix (A v) (B v) (c v) i j := by
      intro u v uv σ hσ i j
      let P : AddSubgroup G :=
        { carrier := {z | Function.Periodic (B v) z}
          zero_mem' := fun g => by rw [add_zero]
          add_mem' := fun hx hy => hx.add_period hy
          neg_mem' := fun hx => hx.neg }
      have mem : σ ∈ P := by
        refine (AddSubgroup.closure_le P).2 ?_ hσ
        rintro z ⟨x, ne, rfl⟩ g
        have uv' : u.val < v.val := uv
        have vw := v.isLt
        have := ih (w - (v.val + 1) + (u.val + 1)) (by omega) (by omega) (u.val + 1) (by omega)
          (by omega) x ne g
        rwa [Nat.add_sub_cancel] at this
      have h1 := mem (j + i + c v)
      have h2 := mem j
      simp only [diffMatrix]
      rw [show j + σ + i + c v = j + i + c v + σ by abel, h1, h2]
    have zero := skew_sum_eq_zero A B c 0 sum later
    intro j j0 jw x ne g
    have z := zero ⟨j - 1, by omega⟩ x g
    simp only [diffMatrix, A, B, c, Nat.sub_add_cancel j0] at z
    rw [← add_assoc]
    exact sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_left ne)

end SkewExistenceAyb.ChangeWords
