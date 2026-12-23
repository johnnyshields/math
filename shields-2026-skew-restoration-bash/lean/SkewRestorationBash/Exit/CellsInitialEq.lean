/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsWindowWords
import SkewRestorationBash.Exit.CellsHeadBlock
import SkewRestorationBash.Exit.CellsFirstStartData
import SkewRestorationBash.Exit.CellsReceiptFlags

/-!
# Equal head words give equal initial blocks

The proper board of a first-start cell carries no row or column at position `0` (the child's
positions are positive, and column `0` is the border), so its retained head flags on `[0, w]` are
read off the words of its component on `[1, w]`.  Two receipts whose components have the same
words there have the same initial head block.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField rowPos colPos)

theorem receipt_no_row_zero {η : MarkedInner} {D : Diagram} {n c l : ℕ}
    {hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1}
    (A : CentralOccupiedGridReceipt η (c := c) (l := l) hTop hw) :
    ¬ ∃ i, (A.border.rows (Sum.inl i)).val = 0 := by
  rintro ⟨i, hi⟩
  rw [A.border.rowCoord] at hi
  exact absurd hi (Nat.pos_iff_ne_zero.mp (SkewCoframeRigidity.Coframe.rowPos_pos _ i))

theorem receipt_no_col_zero {η : MarkedInner} {D : Diagram} {n c l : ℕ}
    {hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1}
    (A : CentralOccupiedGridReceipt η (c := c) (l := l) hTop hw) :
    ¬ ∃ i, (A.border.cols (Sum.inl i)).val = 0 := by
  rintro ⟨i, hi⟩
  rw [A.border.colCoord] at hi
  exact absurd hi (Nat.pos_iff_ne_zero.mp (SkewCoframeRigidity.Coframe.colPos_pos _ i))

/-- Head flags of two receipts agree on `[0, w]` when the words of their components agree on
`[1, w]`. -/
theorem receipt_flags_iff_of_words {η : MarkedInner} {D D' : Diagram} {n c l n' c' l' : ℕ}
    {hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1}
    {hTop' : (cellProfile D').2.xi 0 = ((n' + 1 : ℕ) : ℤ)}
    {hw' : c' + ((η.period.toNat + η.width) + 1) ≤ n' + 1}
    (A : CentralOccupiedGridReceipt η (c := c) (l := l) hTop hw)
    (A' : CentralOccupiedGridReceipt η (c := c') (l := l') hTop' hw') {Y Y' : Diagram}
    (hf : ∀ x : ℕ, 0 < x → x ≤ η.width →
      ((∃ i, (A.border.rows (Sum.inl i)).val = x) ↔ Xw Y (x : ℤ) = 1) ∧
      ((∃ i, (A.border.cols (Sum.inl i)).val = x) ↔ Yw Y (x : ℤ) = 1))
    (hf' : ∀ x : ℕ, 0 < x → x ≤ η.width →
      ((∃ i, (A'.border.rows (Sum.inl i)).val = x) ↔ Xw Y' (x : ℤ) = 1) ∧
      ((∃ i, (A'.border.cols (Sum.inl i)).val = x) ↔ Yw Y' (x : ℤ) = 1))
    (hW : ∀ x : ℕ, 0 < x → x ≤ η.width → Xw Y (x : ℤ) = Xw Y' (x : ℤ) ∧
      Yw Y (x : ℤ) = Yw Y' (x : ℤ)) (x : Fin (η.width + 1)) :
    ((∃ i, (A.border.rows (Sum.inl i)).val = x.val) ↔
        (∃ i, (A'.border.rows (Sum.inl i)).val = x.val)) ∧
      ((∃ i, (A.border.cols (Sum.inl i)).val = x.val) ↔
        (∃ i, (A'.border.cols (Sum.inl i)).val = x.val)) := by
  by_cases h0 : x.val = 0
  · rw [h0]
    exact ⟨⟨fun h => absurd h (receipt_no_row_zero A), fun h => absurd h (receipt_no_row_zero A')⟩,
      ⟨fun h => absurd h (receipt_no_col_zero A), fun h => absurd h (receipt_no_col_zero A')⟩⟩
  have hx : x.val ≤ η.width := Nat.le_of_lt_succ x.isLt
  have hpos : 0 < x.val := Nat.pos_of_ne_zero h0
  have a := hf x.val hpos hx
  have b := hf' x.val hpos hx
  have c := hW x.val hpos hx
  exact ⟨a.1.trans (by rw [c.1]; exact b.1.symm), a.2.trans (by rw [c.2]; exact b.2.symm)⟩

/-- Equal head words of the two components give equal initial blocks of the two first-start
reads. -/
theorem receipts_initial_eq {η : MarkedInner} {D D' : Diagram} {n : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hTop' : (cellProfile D').2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hp : 0 < η.period.toNat)
    (hw : η.period.toNat + ((η.period.toNat + η.width) + 1) ≤ n + 1)
    (hw' : η.period.toNat + ((η.period.toNat + η.width) + 1) ≤ n + 1)
    (hPlaced : PlacedPositiveComponent (chartBeta D) η.period.toNat
      (η.period.toNat + (η.period.toNat + η.width)))
    (hPlaced' : PlacedPositiveComponent (chartBeta D') η.period.toNat
      (η.period.toNat + (η.period.toNat + η.width)))
    (A : CentralOccupiedGridReceipt η (c := η.period.toNat) (l := η.width + 1) hTop hw)
    (A' : CentralOccupiedGridReceipt η (c := η.period.toNat) (l := η.width + 1) hTop' hw')
    (N N' : H8NativeRead η.width)
    (hInit : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)
      A.cell.window.proper.submatrix f f = N.initial)
    (hInit' : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)
      A'.cell.window.proper.submatrix f f = N'.initial)
    (hflags : ∀ x : Fin (η.width + 1),
      ((∃ i, (A.border.rows (Sum.inl i)).val = x.val) ↔
        (∃ i, (A'.border.rows (Sum.inl i)).val = x.val)) ∧
      ((∃ i, (A.border.cols (Sum.inl i)).val = x.val) ↔
        (∃ i, (A'.border.cols (Sum.inl i)).val = x.val))) :
    N.initial = N'.initial := by
  obtain ⟨B, hBr, hBc⟩ := firstH8Start_of_receipt_flags hTop hp hw hPlaced A N hInit
  obtain ⟨B', hBr', hBc'⟩ := firstH8Start_of_receipt_flags hTop' hp hw' hPlaced' A' N' hInit'
  refine firstStart_initial_eq B B' (fun x => ?_) (fun x => ?_)
  · exact (hBr x.val).trans (((hflags x).1).trans (hBr' x.val).symm)
  · exact (hBc x.val).trans (((hflags x).2).trans (hBc' x.val).symm)

end SkewRestorationBash
