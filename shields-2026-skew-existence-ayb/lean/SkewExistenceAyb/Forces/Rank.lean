/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Algebra.HeadRank
import SkewExistenceAyb.Forces.Nesting

/-!
# The two top assumptions from `lem:head-rank`

The gains of a comparison `A → B` of weak boards are at most the rank of any completion of its
visible retained entries.  So agreement of the visible entries of the initial and the terminal
square gives `L ⊂ U`, and confinement of the visible differences to one column gives at most one
gain.

* `contains_of_agree`: `(S_B, P_B)` is contained in `(S_A, P_A)`.
* `gain_le_one_of_column`: at most one gain.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix

variable {K : Type*} [Field K] {n : ℕ} {T D E LA LB : Matrix (Fin n) (Fin n) K}
  {SA PA SB PB H Z : Finset (Fin n)} {c : Fin n}

/-- **Agreement of the visible entries gives containment**: with `A = U` and `B = L` this is
`L ⊂ U`. -/
theorem contains_of_agree (data : HeadRankData T D E LA LB SA PA SB PB H Z c)
    (agree : ∀ i j, i ≤ j → i ∉ H → j ∉ Z → (D * LB * E - D * LA * E) i j = 0) :
    SB ⊆ SA ∧ PA ⊆ PB := by
  have least := data.head_rank.2 0 fun i j h hi hj => by
    rw [agree i j h hi hj, Matrix.zero_apply]
  have zero : rectRank (0 : Matrix (Fin n) (Fin n) K) Hᶜ Zᶜ = 0 := by
    unfold rectRank
    rw [submatrix_zero]
    exact rank_zero
  rw [zero] at least
  have a : (SB \ SA).card = 0 := by omega
  have b : (PA \ PB).card = 0 := by omega
  exact ⟨sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 a),
    sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 b)⟩

/-- **A visible difference in one column has at most one gain.** -/
theorem gain_le_one_of_column (data : HeadRankData T D E LA LB SA PA SB PB H Z c) (col : Fin n)
    (column : ∀ i j, i ≤ j → i ∉ H → j ∉ Z → j ≠ col → (D * LB * E - D * LA * E) i j = 0) :
    (SB \ SA).card + (PA \ PB).card ≤ 1 := by
  set W : Matrix (Fin n) (Fin n) K :=
    vecMulVec (fun i => (D * LB * E - D * LA * E) i col) (Pi.single col 1) with hW
  have least := data.head_rank.2 W fun i j h hi hj => by
    rw [hW, vecMulVec_apply]
    rcases eq_or_ne j col with rfl | ne
    · rw [Pi.single_eq_same, mul_one]
    · rw [Pi.single_eq_of_ne ne, mul_zero, column i j h hi hj ne]
  refine least.trans ?_
  unfold rectRank
  exact (rank_submatrix_le _ _ _).trans (rank_vecMulVec_le _ _)

end SkewExistenceAyb.Forces
