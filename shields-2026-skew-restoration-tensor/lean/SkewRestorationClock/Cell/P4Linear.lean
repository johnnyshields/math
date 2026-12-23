/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/P4Linear.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.PairP4W1

/-!
# The prime of the `p = 4`, `w = 1` pair as a linear form in its top letter

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`eq:free-first`).

`p4F` is the minor of `{1, 2, 4, 5}` against `{0, 1, 2, 4}`:
`p4F = -h₅ + (h₁³h₂ - 2h₁²h₃ - h₁h₂² + 2h₁h₄ + h₂h₃)`.  It is linear in the top letter `h₅` with
the coefficient `-1`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Windows MvPolynomial

theorem p4F_expand : p4F = -X (5 : ℕ+) +
    (X (1 : ℕ+) ^ 3 * X (2 : ℕ+) - 2 * X (1 : ℕ+) ^ 2 * X (3 : ℕ+) - X (1 : ℕ+) * X (2 : ℕ+) ^ 2 +
      2 * X (1 : ℕ+) * X (4 : ℕ+) + X (2 : ℕ+) * X (3 : ℕ+)) := by
  rw [p4F_eq_minor]
  have hr : ({1, 2, 4, 5} : Finset ℕ) = Finset.univ.image (![1, 2, 4, 5] : Fin 4 → ℕ) := by decide
  have hc : ({0, 1, 2, 4} : Finset ℕ) = Finset.univ.image (![0, 1, 2, 4] : Fin 4 → ℕ) := by decide
  rw [hr, hc, bd_of_enum _ _ _ (by decide) (by decide)]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, toep, hh, hPos, Fin.succAbove]
  ring

private theorem nm_add {a b : Lambda} (ha : (5 : ℕ+) ∉ a.vars) (hb : (5 : ℕ+) ∉ b.vars) :
    (5 : ℕ+) ∉ (a + b).vars := fun h => by
  rcases Finset.mem_union.1 (vars_add_subset a b h) with h | h
  exacts [ha h, hb h]

private theorem nm_sub {a b : Lambda} (ha : (5 : ℕ+) ∉ a.vars) (hb : (5 : ℕ+) ∉ b.vars) :
    (5 : ℕ+) ∉ (a - b).vars := fun h => by
  rcases Finset.mem_union.1 (vars_sub_subset a h) with h | h
  exacts [ha h, hb h]

private theorem nm_mul {a b : Lambda} (ha : (5 : ℕ+) ∉ a.vars) (hb : (5 : ℕ+) ∉ b.vars) :
    (5 : ℕ+) ∉ (a * b).vars := fun h => by
  rcases Finset.mem_union.1 (vars_mul a b h) with h | h
  exacts [ha h, hb h]

private theorem nm_pow {a : Lambda} (ha : (5 : ℕ+) ∉ a.vars) (n : ℕ) :
    (5 : ℕ+) ∉ (a ^ n).vars := fun h => ha (vars_pow a n h)

private theorem nm_X (k : ℕ+) (hk : k ≠ 5) : (5 : ℕ+) ∉ (X k : Lambda).vars := by
  rw [vars_X]; simpa [eq_comm] using hk

private theorem nm_two : (5 : ℕ+) ∉ (2 : Lambda).vars := by
  have : (2 : Lambda) = C 2 := (map_ofNat C 2).symm
  rw [this, vars_C]
  exact Finset.notMem_empty _

theorem p4F_linear : ∃ cP r : Lambda, p4F = cP * X (5 : ℕ+) + r ∧ cP ≠ 0 ∧
    (5 : ℕ+) ∉ cP.vars ∧ (5 : ℕ+) ∉ r.vars := by
  refine ⟨-1, X (1 : ℕ+) ^ 3 * X (2 : ℕ+) - 2 * X (1 : ℕ+) ^ 2 * X (3 : ℕ+) -
    X (1 : ℕ+) * X (2 : ℕ+) ^ 2 + 2 * X (1 : ℕ+) * X (4 : ℕ+) + X (2 : ℕ+) * X (3 : ℕ+),
    by rw [p4F_expand]; ring, by simp, by rw [vars_neg, vars_one]; simp, ?_⟩
  have x1 := nm_X 1 (by decide)
  have x2 := nm_X 2 (by decide)
  have x3 := nm_X 3 (by decide)
  have x4 := nm_X 4 (by decide)
  exact nm_add (nm_sub (nm_sub (nm_mul (nm_pow x1 3) x2) (nm_mul (nm_mul nm_two (nm_pow x1 2)) x3))
    (nm_mul x1 (nm_pow x2 2))) (nm_mul (nm_mul nm_two x1) x4) |> fun h => nm_add h (nm_mul x2 x3)

end SkewRestorationClock.Cell
