/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionNested.lean (dependency closure of the cell admission)
import SkewRestorationClock.Operators.Projection

/-!
# Padded inverses of nested selections differ by a rank-one matrix

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `a = t = 1`): the terminal block of the board of a one-cell outer and the head
block of the row strip are padded inverses of selections that differ by one row and one column.

`nested_padded_inverse`: let `L` be the padded inverse of `M` for the selection `(C, I)` and `L'` that
for `(C ∪ {c*}, I ∪ {r})`.  Then `L' = L + α ⊗ w` with `α_c = L'_{c r}` (the column `r` of `L'`) and
`w_i = [i = r] - Σ_{c' ∈ C} M_{r c'} L_{c' i}` (`wRow`): the Schur complement of the extra pair.
`wRow` does not involve `L'`.  The same equations give `L' M L = L` (`nested_mul`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewRestorationClock.Operators Finset

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- The functional `w = e_r - (row r of M) L`. -/
def wRow (M L : Matrix n n R) (C : Finset n) (r : n) (i : n) : R :=
  (if i = r then 1 else 0) - ∑ c' ∈ C, M r c' * L c' i

/-- **A padded inverse of a selection with one more row and column.** -/
theorem nested_padded_inverse {M L L' : Matrix n n R} {C I : Finset n} {cs r : n}
    (hc : cs ∉ C) (hr : r ∉ I) (hL : IsPaddedInverse M L C I)
    (hL' : IsPaddedInverse M L' (insert cs C) (insert r I)) (c i : n) :
    L' c i = L c i + L' c r * wRow M L C r i := by
  unfold wRow
  by_cases hcC : c ∈ insert cs C
  · by_cases hiI : i ∈ insert r I
    · rcases Finset.mem_insert.1 hiI with rfl | hiI'
      · -- `i = r`
        have h1 : L c i = 0 := hL.col_eq_zero c i hr
        have h2 : ∑ c' ∈ C, M i c' * L c' i = 0 :=
          Finset.sum_eq_zero fun c' _ => by rw [hL.col_eq_zero c' i hr, mul_zero]
        rw [h1, h2]; simp
      · -- `i ∈ I`
        have hir : i ≠ r := fun h => hr (h ▸ hiI')
        -- `Σ_{i'' ∈ I ∪ r} L' c i'' M i'' c' = δ` for `c' ∈ C`
        have key : ∀ c' ∈ C, ∑ i'' ∈ I, L' c i'' * M i'' c' + L' c r * M r c' =
            if c = c' then 1 else 0 := by
          intro c' hc'
          have := hL'.left c hcC c' (Finset.mem_insert_of_mem hc')
          rw [Finset.sum_insert hr] at this
          linear_combination this
        have h3 : ∑ c' ∈ C, (∑ i'' ∈ I, L' c i'' * M i'' c' + L' c r * M r c') * L c' i =
            ∑ c' ∈ C, (if c = c' then 1 else 0) * L c' i :=
          Finset.sum_congr rfl fun c' hc' => by rw [key c' hc']
        have h4 : ∑ c' ∈ C, (∑ i'' ∈ I, L' c i'' * M i'' c' + L' c r * M r c') * L c' i =
            L' c i + L' c r * ∑ c' ∈ C, M r c' * L c' i := by
          simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
          rw [Finset.sum_comm]
          have : ∀ i'' ∈ I, ∑ c' ∈ C, L' c i'' * M i'' c' * L c' i =
              if i'' = i then L' c i'' else 0 := by
            intro i'' hi''
            have := hL.right i'' hi'' i hiI'
            calc ∑ c' ∈ C, L' c i'' * M i'' c' * L c' i
                = L' c i'' * ∑ c' ∈ C, M i'' c' * L c' i := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
              _ = _ := by rw [this]; split_ifs <;> simp_all
          rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' I i, if_pos hiI']
          rw [Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun _ _ => by ring
        have h5 : ∑ c' ∈ C, (if c = c' then (1 : R) else 0) * L c' i = L c i := by
          by_cases hcc : c ∈ C
          · simp [hcc]
          · rw [hL.row_eq_zero c hcc i]
            exact Finset.sum_eq_zero fun c' hc' => by
              have hne : c ≠ c' := fun h => hcc (h ▸ hc')
              rw [if_neg hne]; ring
        rw [h3] at h4
        rw [h5] at h4
        have hdel : (if i = r then (1 : R) else 0) = 0 := if_neg hir
        rw [hdel]
        linear_combination -h4
    · -- `i ∉ I ∪ {r}`
      have hi1 : L' c i = 0 := hL'.col_eq_zero c i hiI
      have hi2 : L c i = 0 := hL.col_eq_zero c i (fun h => hiI (Finset.mem_insert_of_mem h))
      have hir : i ≠ r := fun h => hiI (h ▸ Finset.mem_insert_self _ _)
      have h2 : ∑ c' ∈ C, M r c' * L c' i = 0 :=
        Finset.sum_eq_zero fun c' _ => by
          rw [hL.col_eq_zero c' i (fun h => hiI (Finset.mem_insert_of_mem h)), mul_zero]
      rw [hi1, hi2, h2, if_neg hir]; simp
  · have h1 : L' c i = 0 := hL'.row_eq_zero c hcC i
    have h2 : L c i = 0 := hL.row_eq_zero c (fun h => hcC (Finset.mem_insert_of_mem h)) i
    have h3 : L' c r = 0 := hL'.row_eq_zero c hcC r
    rw [h1, h2, h3]; simp

end SkewRestorationClock.Grid
