/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleRespSolve
import SkewRestorationBash.Exit.SingleHDJ

/-!
# The full-block solve entry in terms of boards

For a context board `K` and a head board `B`, the lists of the full-block system are the increasing
sequences of the boards: the proper rows `rowSeq K` below the top, the proper columns `colSeq K`
after the first, the full rows and columns of `B` shifted by the top row of `K`.  The splice lists
are the sequences of the board `splice B K`.
-/

namespace SkewRestorationBash

namespace Bridge

open SkewGluing SkewAreaInduction SkewCofactorIndependence SkewCoframeRigidity Hprod PeriodBand

/-- Reindexing a raw matrix by an equality of sizes does not change its determinant. -/
theorem det_rawMatrix_cast {n n' : ℕ} (hn : n = n') (r c : Fin n → ℤ) :
    (rawMatrix hh (fun i : Fin n' => r (Fin.cast hn.symm i))
      (fun i : Fin n' => c (Fin.cast hn.symm i))).det = (rawMatrix hh r c).det := by
  subst hn
  rfl

/-- The determinant on the splice lists is the whole of the splice board. -/
theorem splice_lists_det {b k : ℕ} (B : BetaDiagram (b + 1)) (K : BetaDiagram (k + 1))
    (hB : IsNorm B) (hK : IsNorm K) :
    (rawMatrix hh
      (Fin.append (fun i : Fin k => rowSeq K i) fun i : Fin (b + 1) => K.row 0 + rowSeq B i)
      (Fin.cons (0 : ℤ) (Fin.append (fun i : Fin k => colSeq K (i + 1))
        fun j : Fin b => K.row 0 + colSeq B (j + 1)) : Fin (k + b + 1) → ℤ)).det =
      (splice B K hB hK).schur := by
  have hn : k + (b + 1) = b + k + 1 := by omega
  rw [schur_eq_DD]
  unfold DD
  rw [← det_rawMatrix_cast hn]
  congr 2
  · funext i
    obtain ⟨i', rfl⟩ : ∃ i' : Fin (k + (b + 1)), i = Fin.cast hn i' := ⟨Fin.cast hn.symm i, by simp⟩
    simp only [Fin.cast_cast, Fin.cast_eq_self, Fin.val_cast]
    refine Fin.addCases (fun a => ?_) (fun j => ?_) i'
    · rw [Fin.append_left, Fin.val_castAdd, rowSeq_splice B K hB hK a
        (by have := a.isLt; omega), if_pos a.isLt]
    · rw [Fin.append_right, Fin.val_natAdd, rowSeq_splice B K hB hK (k + j)
        (by have := j.isLt; omega), if_neg (by omega)]
      simp
  · funext i
    obtain ⟨i', rfl⟩ : ∃ i' : Fin (k + (b + 1)), i = Fin.cast hn i' := ⟨Fin.cast hn.symm i, by simp⟩
    simp only [Fin.cast_cast, Fin.cast_eq_self, Fin.val_cast]
    refine Fin.cases ?_ (fun i'' => ?_) i'
    · simp only [Fin.cons_zero, Fin.val_zero]
      rw [colSeq_splice B K hB hK 0 (by omega), if_pos (by omega), colSeq_apply K 0 (by omega)]
      exact (show K.col ⟨k - 0, by omega⟩ = 0 from hK).symm
    · simp only [Fin.cons_succ, Fin.val_succ]
      refine Fin.addCases (fun c => ?_) (fun j => ?_) i''
      · rw [Fin.append_left, colSeq_splice B K hB hK _ (by have := c.isLt; simp; omega),
          if_pos (by simp)]
        simp
      · rw [Fin.append_right, colSeq_splice B K hB hK _ (by have := j.isLt; simp; omega),
          if_neg (by simp)]
        simp only [Fin.val_natAdd, Fin.val_succ, Fin.coe_castAdd]
        congr 2
        omega

open Matrix SkewRibbonPeriod.Response in
/-- The solve entry at the head's initial column, in terms of the boards: it is
`(-1)^k s_{K⋆B} / (κ_K s_B)`, for a context board with `k` proper rows. -/
theorem psi_solve_entry_board {b k : ℕ} (B : BetaDiagram (b + 1)) (K : BetaDiagram (k + 1))
    (hB : IsNorm B) (hK : IsNorm K)
    (hκ : (rawMatrix hh (fun i : Fin k => rowSeq K i) (fun i : Fin k => colSeq K (i + 1))).det ≠ 0) :
    (((rawMatrix hh
        (Fin.append (fun i : Fin k => rowSeq K i) fun i : Fin (b + 1) => K.row 0 + rowSeq B i)
        (Fin.append (fun i : Fin k => colSeq K (i + 1))
          fun j : Fin (b + 1) => K.row 0 + colSeq B j)).map iota)⁻¹ *ᵥ
      (fun i => iota (hh ((Fin.append (fun i : Fin k => rowSeq K i)
        fun i : Fin (b + 1) => K.row 0 + rowSeq B i) i)))) (Fin.natAdd k (0 : Fin (b + 1))) =
      (-1) ^ k * iota (splice B K hB hK).schur /
        (iota (rawMatrix hh (fun i : Fin k => rowSeq K i)
          (fun i : Fin k => colSeq K (i + 1))).det * iota B.schur) := by
  have hBs : (rawMatrix hh (fun i : Fin (b + 1) => rowSeq B i)
      (fun i : Fin (b + 1) => colSeq B i)).det = B.schur := by
    rw [schur_eq_DD]; rfl
  have hs : (rawMatrix hh (fun i : Fin (b + 1) => rowSeq B i)
      (fun i : Fin (b + 1) => colSeq B i)).det ≠ 0 := by
    rw [hBs]; exact BetaDiagram.schur_ne_zero B
  have h0 : colSeq B 0 = 0 := by
    rw [colSeq_apply B 0 (by omega)]; exact hB
  have := psi_solve_entry (fun i : Fin k => rowSeq K i) (fun i : Fin k => colSeq K (i + 1))
    (fun i : Fin (b + 1) => rowSeq B i) (fun i : Fin (b + 1) => colSeq B i) (K.row 0)
    (fun i => by
      rw [row0_eq_rowSeq K]
      exact rowSeq_lt K i.isLt (by omega))
    (fun j => by
      rcases Nat.eq_zero_or_pos j.val with hj | hj
      · have : j = 0 := Fin.ext hj
        rw [this]; simp [h0]
      · exact (colSeq_pos_of_norm B hB hj j.isLt).le)
    hκ hs
  simp only [Fin.val_succ] at this
  rw [this, splice_lists_det B K hB hK, hBs]

end Bridge

end SkewRestorationBash
