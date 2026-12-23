/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleBoardDD

/-!
# The board `Q` of a block and its splice with a head

For a context board `K` with a positive proper block, the board `Q` is the minor of `K`'s sequences
on the rows `{x_a, …, x_m, N} ∖ {x_b}` and the columns `y_a, …, y_m`.  The minor of the context
`K ⋆ B` on the corresponding selection is the whole of `Q ⋆ B`.
-/

namespace SkewRestorationBash

namespace Bridge

open SkewGluing SkewAreaInduction SkewCofactorIndependence SkewCoframeRigidity Hprod PeriodBand

/-- Row selection of `Q`: skip the position `u + q`. -/
def selS (u q : ℕ) : ℕ → ℕ := fun k => if k < q then k + u else k + u + 1

theorem selS_lt (u q : ℕ) {a b : ℕ} (h : a < b) : selS u q a < selS u q b := by
  unfold selS; split_ifs <;> omega

/-- The board `Q` of the block, normalized by the column at position `u + 1`. -/
noncomputable def qBoard {u q wK : ℕ} (K : BetaDiagram (u + q + wK + 1 + 1))
    (hrc : ∀ t, t < q + wK + 1 → colSeq K (t + u + 1) < rowSeq K (selS u q t)) :
    BetaDiagram (q + wK + 1) :=
  boardOfSel (rowSeq K) (colSeq K) (selS u q) (fun t => t + u + 1) (q + wK) (colSeq K (u + 1))
    (fun a b hab hb => rowSeq_lt K (selS_lt u q hab) (by unfold selS; split_ifs <;> omega))
    (fun a b hab hb => colSeq_lt K (by omega) (by omega)) hrc

variable {u q wK : ℕ} (K : BetaDiagram (u + q + wK + 1 + 1))
  (hrc : ∀ t, t < q + wK + 1 → colSeq K (t + u + 1) < rowSeq K (selS u q t))

theorem qBoard_rowSeq (t : ℕ) (ht : t < q + wK + 1) :
    rowSeq (qBoard K hrc) t = rowSeq K (selS u q t) - colSeq K (u + 1) := by
  rw [rowSeq_apply _ t ht]
  show rowSeq K (selS u q (q + wK - (q + wK - t))) - _ = _
  rw [show q + wK - (q + wK - t) = t by omega]

theorem qBoard_colSeq (t : ℕ) (ht : t < q + wK + 1) :
    colSeq (qBoard K hrc) t = colSeq K (t + u + 1) - colSeq K (u + 1) := by
  rw [colSeq_apply _ t ht]
  show colSeq K (q + wK - (q + wK - t) + u + 1) - _ = _
  rw [show q + wK - (q + wK - t) = t by omega]

theorem qBoard_norm : IsNorm (qBoard K hrc) := by
  unfold IsNorm qBoard boardOfSel
  show colSeq K ((q + wK - ((Fin.last (q + wK) : Fin (q + wK + 1)) : ℕ)) + u + 1) -
    colSeq K (u + 1) = 0
  simp

theorem row0_eq_rowSeq {n : ℕ} (D : BetaDiagram (n + 1)) : D.row 0 = rowSeq D n := by
  rw [rowSeq_apply D n (by omega)]
  congr 1
  apply Fin.ext
  simp

theorem qBoard_row0 : (qBoard K hrc).row 0 =
    K.row 0 - colSeq K (u + 1) := by
  rw [row0_eq_rowSeq, qBoard_rowSeq K hrc (q + wK) (by omega), row0_eq_rowSeq K]
  congr 2
  unfold selS
  rw [if_neg (by omega)]
  omega

/-- The minor of the context `K ⋆ B` on the `Q` selection is the whole of `Q ⋆ B`. -/
theorem splice_Q_minor {b : ℕ} (B : BetaDiagram (b + 1)) (hB : IsNorm B) (hK : IsNorm K) :
    DD hh (rowSeq (splice B K hB hK)) (colSeq (splice B K hB hK)) (selS u q)
        (fun t => t + u + 1) (b + (q + wK) + 1) =
      (splice B (qBoard K hrc) hB (qBoard_norm K hrc)).schur := by
  refine DD_eq_schur (splice B K hB hK) (splice B (qBoard K hrc) hB (qBoard_norm K hrc))
    (selS u q) (fun t => t + u + 1) (colSeq K (u + 1)) ?_ ?_
  · intro k hk
    rw [rowSeq_splice B K hB hK (selS u q k) (by unfold selS; split_ifs <;> omega),
      rowSeq_splice B (qBoard K hrc) hB (qBoard_norm K hrc) k hk]
    by_cases h : k < q + wK
    · rw [if_pos (by unfold selS; split_ifs <;> omega), if_pos h,
        qBoard_rowSeq K hrc k (by omega)]
      ring
    · rw [if_neg (by unfold selS; split_ifs <;> omega), if_neg h, qBoard_row0 K hrc]
      have : selS u q k - (u + q + wK + 1) = k - (q + wK) := by unfold selS; split_ifs <;> omega
      rw [this]; ring
  · intro k hk
    rw [colSeq_splice B K hB hK (k + u + 1) (by omega),
      colSeq_splice B (qBoard K hrc) hB (qBoard_norm K hrc) k hk]
    by_cases h : k < q + wK + 1
    · rw [if_pos (by omega), if_pos h, qBoard_colSeq K hrc k h]
      ring
    · rw [if_neg (by omega), if_neg h, qBoard_row0 K hrc]
      have : k + u + 1 - (u + q + wK + 1) = k - (q + wK) := by omega
      rw [this]; ring

/-- A minor of the context `K ⋆ B` whose rows lie below the seam and whose columns lie at or below
the seam's column is the same minor of `K`: it does not involve the head. -/
theorem DD_splice_low {b k : ℕ} (B : BetaDiagram (b + 1)) (K : BetaDiagram (k + 1))
    (hB : IsNorm B) (hK : IsNorm K) (S T : ℕ → ℕ) (n : ℕ)
    (hS : ∀ j, j < n → S j < k) (hT : ∀ j, j < n → T j < k + 1) :
    DD hh (rowSeq (splice B K hB hK)) (colSeq (splice B K hB hK)) S T n =
      DD hh (rowSeq K) (colSeq K) S T n := by
  refine DD_shift hh _ _ _ _ S T S T n 0 (fun j hj => ?_) (fun j hj => ?_)
  · rw [rowSeq_splice B K hB hK (S j) (by have := hS j hj; omega), if_pos (hS j hj)]; ring
  · rw [colSeq_splice B K hB hK (T j) (by have := hT j hj; omega), if_pos (hT j hj)]; ring

end Bridge

end SkewRestorationBash
