/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsFirstHeadResidue
import SkewRestorationBash.CentralActualEntrance

/-!
# The first-start data of a read from its occupied-grid receipt

A read whose first grid starts a full placed cell carries a `CentralOccupiedGridReceipt` (the
exposed construction of `central_pure_cell_occupied_grid`: placed border, proper board, forward and
backward coframes with their identities).  Every field of `FirstH8Start` except the native initial
table follows from it; the initial table is the only input, equal to the head of the child's proper
board.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField topQuotientOf cohLetters)

theorem firstH8Start_of_receipt_flags {η : MarkedInner} {D : Diagram} {n : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hp : 0 < η.period.toNat)
    (hw : η.period.toNat + ((η.period.toNat + η.width) + 1) ≤ n + 1)
    (hPlaced : PlacedPositiveComponent (chartBeta D) η.period.toNat
      (η.period.toNat + (η.period.toNat + η.width)))
    (A : CentralOccupiedGridReceipt η (c := η.period.toNat) (l := η.width + 1) hTop hw)
    (N : H8NativeRead η.width)
    (hInit : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)
      A.cell.window.proper.submatrix f f = N.initial) :
    ∃ B : FirstH8Start D (p := η.period.toNat) (w := η.width) hTop N
      (centralNativeCellProduct η),
      (∀ x : ℕ, (∃ i, (B.rows i).val = x) ↔ ∃ i, (A.border.rows (Sum.inl i)).val = x) ∧
      (∀ x : ℕ, (∃ i, (B.cols i).val = x) ↔ ∃ i, (A.border.cols (Sum.inl i)).val = x) := by
  have hS : 0 < η.period.toNat + η.width := hp.trans_le (Nat.le_add_right _ _)
  have hχ := actual_head_anchor_receipt hS A.border.rows A.border.cols A.border.terminalRow
    A.border.leastCol A.border.inverse A.border.raw_mul
  have hr := A.readout
  dsimp only at hχ hr
  rw [hr.1] at hχ
  obtain ⟨⟨γ, hγ, hχe⟩, hχ0, -, -, -⟩ := hχ
  have hfwd : PowerSeries.coeff 0 A.cell.forward = 1 := by
    rw [hr.2.1]
    have h := congrFun (coframe_column_window_series
      (placedAnchorOutput A.border.cols A.border.inverse
        (fun i => physicalRawMatrix (η.period.toNat + η.width + 1)
          (A.border.rows (Sum.inl i)) (A.border.cols (Sum.inr ()))))) 0
    simp only [coframeColumn, Fin.val_zero] at h
    rw [h, ← A.border.leastCol]
    exact placed_anchor_output_boundary _ _ _
  have hbwd : PowerSeries.coeff 0 A.cell.backward = 1 := by
    rw [hr.2.2.1]
    have h := congrFun (coframe_column_window_series
      (fun j : Fin (η.period.toNat + η.width + 1) => placedAnchorInput A.border.rows A.border.inverse
        (fun i => physicalRawMatrix (η.period.toNat + η.width + 1)
          (A.border.rows (Sum.inr ())) (A.border.cols (Sum.inl i))) j.rev)) 0
    simp only [coframeColumn, Fin.val_zero] at h
    rw [h, Fin.rev_zero, ← A.border.terminalRow]
    exact placed_anchor_input_boundary _ _ _
  exact ⟨⟨hPlaced, hw, _, A.cell, γ, hχe, hχ0, hγ, central_occupied_numerator_omits hTop hp hw A,
    hfwd, hbwd, A.rank, Function.Embedding.inl.trans A.border.rows,
    Function.Embedding.inl.trans A.border.cols, A.border.inverse, A.border.raw_mul, A.border.mul_raw,
    A.border.privateCut, hr.2.2.2, hInit⟩,
    fun x => Iff.rfl, fun x => Iff.rfl⟩


theorem firstH8Start_of_receipt {η : MarkedInner} {D : Diagram} {n : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hp : 0 < η.period.toNat)
    (hw : η.period.toNat + ((η.period.toNat + η.width) + 1) ≤ n + 1)
    (hPlaced : PlacedPositiveComponent (chartBeta D) η.period.toNat
      (η.period.toNat + (η.period.toNat + η.width)))
    (A : CentralOccupiedGridReceipt η (c := η.period.toNat) (l := η.width + 1) hTop hw)
    (N : H8NativeRead η.width)
    (hInit : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)
      A.cell.window.proper.submatrix f f = N.initial) :
    Nonempty (FirstH8Start D (p := η.period.toNat) (w := η.width) hTop N
      (centralNativeCellProduct η)) := by
  obtain ⟨B, -, -⟩ := firstH8Start_of_receipt_flags hTop hp hw hPlaced A N hInit
  exact ⟨B⟩

end SkewRestorationBash
