/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CopyRow.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.CopyAssemble

/-!
# The block of a padded inverse through two lower gauges, with explicit rank one term

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:cell-blocks`): "Border the proper cell inverse as in `eq:border` and use the two
outside cuts of the whole cell."

For a component `[g, y]` of the padded inverse `L` of a lower triangular square (`CompData`) and
lower triangular gauges `A`, `B` with nonzero diagonal, the block of `A L B` on `[g, y]` is the
block of `A (compInv L g y) B` plus the rank one term
`(∑_{x' ∈ [g, x]} A_{x x'} L_{x' y} / L_{g y}) (∑_{z' ∈ [z, y]} L_{g z'} B_{z' z})`
(`block_rank_one`); `gauge_row` is the row `g` analog of `gauge_column`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewRestorationClock.Operators SkewRestorationClock.Domino Matrix Finset

variable {K : Type*} [Field K] {n : ℕ} {M L : Matrix (Fin n) (Fin n) K} {C I : Finset (Fin n)}
  {g y : Fin n}

/-- **The row `g` through two lower triangular gauges.** -/
theorem gauge_row (h : CompData M L C I g y) {A B : Matrix (Fin n) (Fin n) K}
    (hA : IsLower A) (hB : IsLower B) {z : Fin n} (hz : z ∈ Icc g y) :
    (A * L * B) g z = A g g * ∑ z' ∈ Icc z y, L g z' * B z' z := by
  have hgz := (Finset.mem_Icc.mp hz).1
  rw [Matrix.mul_apply, Finset.mul_sum]
  have hterm : ∀ k : Fin n, (A * L) g k * B k z =
      if k ∈ Icc z y then A g g * (L g k * B k z) else 0 := by
    intro k
    by_cases hk : k ∈ Icc z y
    · rw [if_pos hk]
      obtain ⟨hzk, hky⟩ := Finset.mem_Icc.mp hk
      have hgk : g ≤ k := le_trans hgz hzk
      rw [Matrix.mul_apply, Finset.sum_eq_single g]
      · ring
      · intro a _ ha
        rcases lt_or_gt_of_ne ha with hlt | hgt
        · rw [h.cutL a k hlt hgk, mul_zero]
        · rw [hA g a hgt, zero_mul]
      · intro hn; exact absurd (Finset.mem_univ g) hn
    · rw [if_neg hk]
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
      rcases hk with hlt | hlt
      · rw [hB k z hlt, mul_zero]
      · have : (A * L) g k = 0 := by
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun a _ => ?_
          by_cases ha : a ≤ g
          · rw [h.cutR a k (le_trans ha h.hgy) hlt, mul_zero]
          · rw [hA g a (not_le.mp ha), zero_mul]
        rw [this, zero_mul]
  rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_ite_mem, Finset.univ_inter]

/-- **The block of `A L B` is the block of `A (compInv L g y) B` plus an explicit rank one term.** -/
theorem block_rank_one (h : CompData M L C I g y) {A B : Matrix (Fin n) (Fin n) K}
    (hA : IsLower A) (hB : IsLower B) (hAd : ∀ x, A x x ≠ 0) (hBd : ∀ x, B x x ≠ 0)
    {x z : Fin n} (hx : x ∈ Icc g y) (hz : z ∈ Icc g y) :
    (A * L * B) x z = (A * compInv L g y * B) x z +
      (∑ x' ∈ Icc g x, A x x' * (L x' y / L g y)) * ∑ z' ∈ Icc z y, L g z' * B z' z := by
  have hκ := h.ne
  have c1 : (A * L * B) g y = A g g * L g y * B y y := by
    rw [h.gauge_column hA hB h.g_mem, Finset.Icc_self, Finset.sum_singleton]
  have hC : (A * L * B) g y ≠ 0 := by
    rw [c1]; exact mul_ne_zero (mul_ne_zero (hAd g) hκ) (hBd y)
  rw [h.block_split hA hB hC hx hz, h.gauge_column hA hB hx, gauge_row h hA hB hz, c1]
  have e : ∑ x' ∈ Icc g x, A x x' * (L x' y / L g y) =
      (∑ x' ∈ Icc g x, A x x' * L x' y) / L g y := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  have := hAd g
  have := hBd y
  field_simp

end SkewRestorationClock.Cell
