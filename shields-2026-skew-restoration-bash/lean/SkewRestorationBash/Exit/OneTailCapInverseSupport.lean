/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailBlockInverse
import SkewRestorationBash.Exit.OneTailLastComponentBoard

/-!
# Earliest output of a cap inverse at an input in a square component

A cap board is lower triangular, so at a seat \(c\) where the block \([c,w]\) has as many rows
as columns it is block lower triangular, and its inverse has no output below \(c\) at any
input at or above \(c\).  At the last square component this is the paper's statement that the
earliest nonzero output of the complete column \(Qe_w\) is at least \(c\).
-/

namespace SkewRestorationBash

/-- Rows and columns of a board below seat \(c\) are equinumerous when the block from \(c\) is
square. -/
theorem OrdinaryGapBoard.card_lt_eq {w : ℕ} (B : OrdinaryGapBoard (rawBeforePole w))
    (c : ℕ) (hbal : LastComponent.bal (B.rows.map Fin.valEmbedding)
      (B.cols.map Fin.valEmbedding) c = 0) :
    Fintype.card {i : ↥B.rows // i.val.val < c} =
      Fintype.card {j : ↥B.cols // j.val.val < c} := by
  classical
  have hr : ∀ S : Finset (Fin (w + 1)),
      Fintype.card {i : ↥S // i.val.val < c} = (S.filter (fun i => i.val < c)).card := by
    intro S
    rw [Fintype.card_subtype]
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.property, hy⟩
    · rintro ⟨hx, hlt⟩; exact ⟨⟨x, hx⟩, hlt, rfl⟩
  have hge : ∀ S : Finset (Fin (w + 1)),
      ((S.map Fin.valEmbedding).filter (fun x => c ≤ x)).card =
        (S.filter (fun i => ¬ i.val < c)).card := by
    intro S
    rw [Finset.filter_map, Finset.card_map]
    congr 1
    ext x
    simp
  have h1 := B.card_rows_eq_card_cols
  have e1 := Finset.card_filter_add_card_filter_not (s := B.rows) (fun i : Fin (w + 1) => i.val < c)
  have e2 := Finset.card_filter_add_card_filter_not (s := B.cols) (fun i : Fin (w + 1) => i.val < c)
  have hb : ((B.rows.map Fin.valEmbedding).filter (fun x => c ≤ x)).card =
      ((B.cols.map Fin.valEmbedding).filter (fun x => c ≤ x)).card := by
    unfold LastComponent.bal at hbal
    omega
  rw [hge, hge] at hb
  rw [hr, hr]
  omega

/-- No output below \(c\) of the cap inverse at an input at or above \(c\), when the block from
\(c\) is square. -/
theorem OrdinaryGapBoard.inverse_eq_zero_of_square_block {w : ℕ}
    (B : OrdinaryGapBoard (rawBeforePole w)) (c : ℕ)
    (hbal : LastComponent.bal (B.rows.map Fin.valEmbedding)
      (B.cols.map Fin.valEmbedding) c = 0)
    {a r : Fin (w + 1)} (ha : a ∈ B.cols) (hr : r ∈ B.rows) (hac : a.val < c)
    (hrc : c ≤ r.val) : B.inverse ⟨a, ha⟩ ⟨r, hr⟩ = 0 := by
  classical
  refine BlockInverse.inverse_zero_block
    ((rawBeforePole w).submatrix (fun i : ↥B.rows => i.val) (fun j : ↥B.cols => j.val))
    B.inverse B.raw_mul_inverse B.inverse_mul_raw (fun i => i.val.val < c)
    (fun j => j.val.val < c) ?_ (B.card_lt_eq c hbal) ⟨a, ha⟩ ⟨r, hr⟩ hac (by simpa using hrc)
  intro i j hi hj
  simp only [Matrix.submatrix_apply, rawBeforePole, Shields.toeplitzLower_apply]
  have : ¬ j.val.val ≤ i.val.val := by omega
  simp [this]

end SkewRestorationBash
