/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailReadingBand
import SkewRestorationBash.OrdinaryOneTailCalibration

/-!
# The flags of an actual cap are those of the first window

The positions of the proper whole rows and columns agree with the row and column positions of the
profile diagram, so the actual cap of a connected whole has the flags of its first window.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (rowPos colPos rowPos_cast colPos_cast)

variable {N : ℕ}

theorem wholeRows_val_eq_rowPos (D : Diagram) (hD : (cellProfile D).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (i : Fin (cellProfile D).1) :
    (wholeProperRows (cellProfile D).2 hD i).val =
      rowPos (profileBetaDiagram (cellProfile D).2) i := by
  let P := (cellProfile D).2
  have hr := rowPos_cast (profileBetaDiagram P) i
  change (rowPos (profileBetaDiagram P) i : ℤ) = wholeProperRowFlags P i - P.zeta (Fin.last _) at hr
  rw [P.zeta_last, sub_zero] at hr
  exact_mod_cast (whole_proper_row_int P hD i).trans hr.symm

theorem wholeCols_val_eq_colPos (D : Diagram) (hD : (cellProfile D).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (i : Fin (cellProfile D).1) :
    (wholeProperCols (cellProfile D).2 hD i).val =
      colPos (profileBetaDiagram (cellProfile D).2) i := by
  let P := (cellProfile D).2
  have hr := colPos_cast (profileBetaDiagram P) i
  change (colPos (profileBetaDiagram P) i : ℤ) = wholeProperColFlags P i - P.zeta (Fin.last _) at hr
  rw [P.zeta_last, sub_zero] at hr
  exact_mod_cast (whole_proper_col_int P hD i).trans hr.symm

/-- **The flags of an actual cap are those of the first window.** -/
theorem cap_window_flags (D : Diagram) (hD : (cellProfile D).2.xi 0 = ((N + 1 : ℕ) : ℤ)) {w : ℕ}
    (ht : 0 + (w + 1) ≤ N + 1) (hc : HasPhysicalSquareCutBefore D (w + 1))
    (A : OneTailActualCap D w) :
    (∀ x : Fin (w + 1), x ∈ A.rows ↔
      strideWindow ht x ∈ Set.range (wholeProperRows (cellProfile D).2 hD)) ∧
    (∀ x : Fin (w + 1), x ∈ A.cols ↔
      strideWindow ht x ∈ Set.range (wholeProperCols (cellProfile D).2 hD)) := by
  constructor
  · intro x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ : ∃ i, A.rowEquiv i = ⟨x, hx⟩ := ⟨A.rowEquiv.symm ⟨x, hx⟩, by simp⟩
      refine ⟨i.val, Fin.ext ?_⟩
      have := A.row_position i
      rw [hi] at this
      change (wholeProperRows (cellProfile D).2 hD i.val).val = 0 + x.val
      rw [wholeRows_val_eq_rowPos, Nat.zero_add]
      exact this.symm
    · rintro ⟨i, hi⟩
      have hv : rowPos (profileBetaDiagram (cellProfile D).2) i = x.val := by
        have := congrArg Fin.val hi
        change (wholeProperRows (cellProfile D).2 hD i).val = 0 + x.val at this
        rw [wholeRows_val_eq_rowPos, Nat.zero_add] at this
        exact this
      let z : MarkedCapSeat D w := ⟨i, by
        change rowPos (profileBetaDiagram (cellProfile D).2) i < w + 1
        rw [hv]; exact x.isLt⟩
      have := A.row_position z
      have hmem := (A.rowEquiv z).property
      have e : (A.rowEquiv z).val = x := Fin.ext (by rw [this]; exact hv)
      rw [← e]; exact hmem
  · intro x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ : ∃ i, A.colEquiv i = ⟨x, hx⟩ := ⟨A.colEquiv.symm ⟨x, hx⟩, by simp⟩
      refine ⟨i.val, Fin.ext ?_⟩
      have := A.col_position i
      rw [hi] at this
      change (wholeProperCols (cellProfile D).2 hD i.val).val = 0 + x.val
      rw [wholeCols_val_eq_colPos, Nat.zero_add]
      exact this.symm
    · rintro ⟨i, hi⟩
      have hv : colPos (profileBetaDiagram (cellProfile D).2) i = x.val := by
        have := congrArg Fin.val hi
        change (wholeProperCols (cellProfile D).2 hD i).val = 0 + x.val at this
        rw [wholeCols_val_eq_colPos, Nat.zero_add] at this
        exact this
      let z : MarkedCapSeat D w := ⟨i, by
        change rowPos (profileBetaDiagram (cellProfile D).2) i < w + 1
        exact (hc i).mpr (by rw [hv]; exact x.isLt)⟩
      have := A.col_position z
      have hmem := (A.colEquiv z).property
      have e : (A.colEquiv z).val = x := Fin.ext (by rw [this]; exact hv)
      rw [← e]; exact hmem

end SkewRestorationBash
