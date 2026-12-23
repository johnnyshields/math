/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleQBoard

/-!
# Condensation of a context with a head attached

For a context board `K` with a positive proper block, the condensation identity of the context
`K ⋆ B` reads `s_{K⋆B} κ_Y = s_P s_{Q⋆B} - f s_Z`, where `κ_Y`, `s_P` and `f` are minors of `K` alone
and `s_Z` is the minor of `K ⋆ B` on the remaining selection.
-/

namespace SkewRestorationBash

namespace Bridge

open SkewGluing SkewAreaInduction SkewCofactorIndependence SkewCoframeRigidity Hprod PeriodBand

theorem rowSeq_le_top {n : ℕ} (D : BetaDiagram (n + 1)) {i : ℕ} (hi : i < n + 1) :
    rowSeq D i ≤ D.row 0 := by
  rw [row0_eq_rowSeq D]
  rcases Nat.lt_or_ge i n with h | h
  · exact (rowSeq_lt D h (by omega)).le
  · have : i = n := by omega
    rw [this]

theorem colSeq_pos_of_norm {n : ℕ} (D : BetaDiagram (n + 1)) (hD : IsNorm D) {s : ℕ}
    (hs : 0 < s) (hs' : s < n + 1) : 0 < colSeq D s := by
  have h0 : colSeq D 0 = 0 := by
    rw [colSeq_apply D 0 (by omega)]
    exact hD
  have := colSeq_lt D hs hs'
  omega

variable {u q wK b : ℕ}

/-- The boundary inequalities of the context persist after attaching a head. -/
theorem splice_boundary {K : BetaDiagram (u + q + wK + 1 + 1)} {B : BetaDiagram (b + 1)}
    (hB : IsNorm B) (hK : IsNorm K)
    (hb1K : ∀ i j, i < u → u + 1 ≤ j → j < u + q + wK + 2 → rowSeq K i < colSeq K j)
    (hb2K : ∀ i j, i < u + q + 1 → u + q + 2 ≤ j → j < u + q + wK + 2 →
      rowSeq K i < colSeq K j) :
    (∀ i j, i < u → u + 1 ≤ j → j < u + q + (wK + b) + 2 →
      rowSeq (splice B K hB hK) i < colSeq (splice B K hB hK) j) ∧
    (∀ i j, i < u + q + 1 → u + q + 2 ≤ j → j < u + q + (wK + b) + 2 →
      rowSeq (splice B K hB hK) i < colSeq (splice B K hB hK) j) := by
  have key : ∀ i j, i < u + q + 1 → u + 1 ≤ j → j < u + q + (wK + b) + 2 →
      (j < u + q + wK + 2 → rowSeq K i < colSeq K j) →
      rowSeq (splice B K hB hK) i < colSeq (splice B K hB hK) j := by
    intro i j hi hj hj' hlow
    rw [rowSeq_splice B K hB hK i (by omega), if_pos (by omega)]
    by_cases hjk : j < u + q + wK + 1 + 1
    · rw [colSeq_splice B K hB hK j (by omega), if_pos hjk]
      exact hlow (by omega)
    · rw [colSeq_splice B K hB hK j (by omega), if_neg hjk]
      have h1 := rowSeq_le_top K (show i < u + q + wK + 1 + 1 by omega)
      have h2 := colSeq_pos_of_norm B hB (s := j - (u + q + wK + 1)) (by omega) (by omega)
      omega
  exact ⟨fun i j hi hj hj' => key i j (by omega) hj hj' (hb1K i j hi hj),
    fun i j hi hj hj' => key i j hi (by omega) hj' (hb2K i j hi hj)⟩

/-- The condensation identity of the context `K ⋆ B` at the block, in board form. -/
theorem board_hDJ (K : BetaDiagram (u + q + wK + 1 + 1)) (hK : IsNorm K)
    (B : BetaDiagram (b + 1)) (hB : IsNorm B)
    (hb1K : ∀ i j, i < u → u + 1 ≤ j → j < u + q + wK + 2 → rowSeq K i < colSeq K j)
    (hb2K : ∀ i j, i < u + q + 1 → u + q + 2 ≤ j → j < u + q + wK + 2 →
      rowSeq K i < colSeq K j)
    (hrc : ∀ t, t < q + wK + 1 → colSeq K (t + u + 1) < rowSeq K (selS u q t))
    (hL : DD hh (rowSeq (splice B K hB hK)) (colSeq (splice B K hB hK)) (fun k => k)
        (fun k => k + 1) u *
      DD hh (rowSeq (splice B K hB hK)) (colSeq (splice B K hB hK))
        (fun k => k + (u + q + 1)) (fun k => k + (u + q + 2)) (wK + b) ≠ 0) :
    (splice B K hB hK).schur * DD hh (rowSeq K) (colSeq K) (fun k => k + u)
        (fun k => k + (u + 2)) q =
      DD hh (rowSeq K) (colSeq K) (fun k => k) (fun k => if k < u + 1 then k else k + 1)
          (u + q + 1) *
        (splice B (qBoard K hrc) hB (qBoard_norm K hrc)).schur -
      DD hh (rowSeq K) (colSeq K) (fun k => k + u) (fun k => k + (u + 1)) (q + 1) *
        DD hh (rowSeq (splice B K hB hK)) (colSeq (splice B K hB hK))
          (fun k => if k < u + q then k else k + 1) (fun k => if k < u + 1 then k else k + 1)
          (u + q + (wK + b) + 1) := by
  obtain ⟨h1, h2⟩ := splice_boundary hB hK hb1K hb2K
  have h := board_condensation' (u := u) (q := q) (w := wK + b) (n := b + (u + q + wK + 1))
    (by omega) (splice B K hB hK) h1 h2 hL
  have hQ : DD hh (rowSeq (splice B K hB hK)) (colSeq (splice B K hB hK))
      (fun k => if k < q then k + u else k + u + 1) (fun k => k + u + 1) (q + (wK + b) + 1) =
      (splice B (qBoard K hrc) hB (qBoard_norm K hrc)).schur := by
    have hnn : q + (wK + b) + 1 = b + (q + wK) + 1 := by omega
    exact (congrArg (fun m => DD hh (rowSeq (splice B K hB hK)) (colSeq (splice B K hB hK))
      (selS u q) (fun k => k + u + 1) m) hnn).trans (splice_Q_minor K hrc B hB hK)
  rw [hQ, DD_splice_low B K hB hK (fun k => k + u) (fun k => k + (u + 2)) q
      (by intro j hj; omega) (by intro j hj; omega),
    DD_splice_low B K hB hK (fun k => k) (fun k => if k < u + 1 then k else k + 1) (u + q + 1)
      (by intro j hj; omega) (by intro j hj; split_ifs <;> omega),
    DD_splice_low B K hB hK (fun k => k + u) (fun k => k + (u + 1)) (q + 1)
      (by intro j hj; omega) (by intro j hj; omega)] at h
  exact h

end Bridge

end SkewRestorationBash
