/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadColumnWords
import SkewRestorationBash.PureCellHeadWords
import SkewRestorationBash.Exit.CellsInitialEq
import SkewRestorationBash.Exit.CellsHeadBoard
import SkewRestorationBash.Exit.CellsZeroWords

/-!
# The head flags are contained in the native zero table

At ports `0` the native row word contains every row of the closed words of `E` on `[0, w]`, and
the native column word is contained in the column flags of `E` together with position `0`.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner

theorem native_zero_flags_contain_head {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) {x : ℤ} (h0 : 0 ≤ x) (h1 : x ≤ η.widthZ) :
    (Xw η.E x = 1 → nativeGridRowWord η s t x 0 0 = 1) ∧
      (nativeGridColWord η s t x 0 0 = 1 → x = 0 ∨ Yw η.E x = 1) := by
  have hd := terminal_dual_mark_words' hη hph h0 h1
  dsimp only at hd
  have hB := hd.2
  have hspE : (span η.E : ℤ) = η.period + η.widthZ := hη.1.1.span_eq
  have hp := hη.1.period_pos
  have hxE : x ≤ span η.E := by omega
  have hxW : x ≤ span η.W := by
    have : (span η.W : ℤ) = η.widthZ := rfl
    omega
  have hWc : IsConnectedSkew η.W := hη.nonemptyMark.2.1
  have hEc : IsConnectedSkew η.E := hη.1.1.1
  have bXE := Xw_bit hEc h0 hxE
  have bYE := Yw_bit hEc h0 hxE
  have bXW := Xw_bit hWc h0 hxW
  have bYW := Yw_bit hWc h0 hxW
  obtain ⟨hX, hY⟩ := hB
  unfold nativeGridRowWord nativeGridColWord
  rcases eq_or_ne x s with hxs | hxs <;> rcases eq_or_ne x t with hxt | hxt <;>
    cases hc : η.case <;>
    simp [hc, hxs, hxt] at hX hY ⊢ <;>
    (try subst hxs) <;> (try subst hxt) <;> omega

/-- The initial block of the read of a receipt is the inverse of a board whose flags are the
retained rows and columns of the receipt's component at positive positions. -/
theorem receipt_initial_board {η : MarkedInner} {D : Diagram} {n : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hp : 0 < η.period.toNat)
    (hw : η.period.toNat + ((η.period.toNat + η.width) + 1) ≤ n + 1)
    (hPlaced : PlacedPositiveComponent (chartBeta D) η.period.toNat
      (η.period.toNat + (η.period.toNat + η.width)))
    (hD : IsConnectedSkew D)
    (A : CentralOccupiedGridReceipt η (c := η.period.toNat) (l := η.width + 1) hTop hw)
    (N : H8NativeRead η.width)
    (hInit : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)
      A.cell.window.proper.submatrix f f = N.initial) :
    ∃ Y : Diagram, ∃ Ib : OrdinaryGapBoard (physicalRawMatrix (η.width + 1)),
      Y ∈ edgeComponents (SkewRibbonPeriod.interior D) ∧ IsConnectedSkew Y ∧
      span Y = η.period.toNat + η.width ∧ Ib.physicalInverse = N.initial ∧
      (∀ x : Fin (η.width + 1), x ∈ Ib.rows ↔ x.val ≠ 0 ∧ Xw Y (x.val : ℤ) = 1) ∧
      (∀ x : Fin (η.width + 1), x ∈ Ib.cols ↔ x.val ≠ 0 ∧ Yw Y (x.val : ℤ) = 1) := by
  obtain ⟨B, hBr, hBc⟩ := firstH8Start_of_receipt_flags hTop hp hw hPlaced A N hInit
  obtain ⟨Ib, hIb, hr, hc⟩ := firstStart_initial_board B
  obtain ⟨Y, hYm, hYc, hspan, hflags⟩ := receipt_head_flags hD hp A
  refine ⟨Y, Ib, hYm, hYc, hspan, hIb, fun x => ?_, fun x => ?_⟩
  · rw [hr x, hBr x.val]
    by_cases h0 : x.val = 0
    · rw [h0]; exact ⟨fun h => absurd h (receipt_no_row_zero A), fun h => absurd rfl h.1⟩
    · have hx : x.val ≤ η.width := Nat.le_of_lt_succ x.isLt
      rw [(hflags x.val (Nat.pos_of_ne_zero h0) hx).1]
      exact ⟨fun h => ⟨h0, h⟩, fun h => h.2⟩
  · rw [hc x, hBc x.val]
    by_cases h0 : x.val = 0
    · rw [h0]; exact ⟨fun h => absurd h (receipt_no_col_zero A), fun h => absurd rfl h.1⟩
    · have hx : x.val ≤ η.width := Nat.le_of_lt_succ x.isLt
      rw [(hflags x.val (Nat.pos_of_ne_zero h0) hx).2]
      exact ⟨fun h => ⟨h0, h⟩, fun h => h.2⟩

/-- The two inclusions of `reflected_initial_board`, from the words of the component. -/
theorem head_flag_inclusions {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) {w : ℕ} (hw : η.width = w) (N : H8NativeRead w)
    (hN : NativeZeroTable η s t N)
    {Y : Diagram} (hY : ∀ x : ℤ, 0 ≤ x → x ≤ η.widthZ →
      Xw Y x = Xw η.E x ∧ Yw Y x = Yw η.E x)
    (Ib : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hIr : ∀ x : Fin (w + 1), x ∈ Ib.rows ↔ x.val ≠ 0 ∧ Xw Y (x.val : ℤ) = 1)
    (hIc : ∀ x : Fin (w + 1), x ∈ Ib.cols ↔ x.val ≠ 0 ∧ Yw Y (x.val : ℤ) = 1) :
    Ib.rows ⊆ N.zero.rows ∧ N.zero.cols ⊆ insert 0 Ib.cols := by
  subst hw
  have hxw (x : Fin (η.width + 1)) : (x.val : ℤ) ≤ η.widthZ := by
    have := Nat.le_of_lt_succ x.isLt
    change (x.val : ℤ) ≤ (η.width : ℤ)
    exact_mod_cast this
  constructor
  · intro x hx
    obtain ⟨-, h1⟩ := (hIr x).mp hx
    have hE : Xw η.E (x.val : ℤ) = 1 := by
      rw [← (hY _ (Int.natCast_nonneg _) (hxw x)).1]; exact h1
    exact ((hN x).1).mpr
      ((native_zero_flags_contain_head hη hph (Int.natCast_nonneg _) (hxw x)).1 hE)
  · intro x hx
    by_cases hx0 : x.val = 0
    · exact Finset.mem_insert.mpr (Or.inl (Fin.ext (by simpa using hx0)))
    have h := ((hN x).2).mp hx
    rcases (native_zero_flags_contain_head hη hph (Int.natCast_nonneg _) (hxw x)).2 h with h0 | h1
    · exact absurd (by exact_mod_cast h0) hx0
    · apply Finset.mem_insert_of_mem
      refine (hIc x).mpr ⟨hx0, ?_⟩
      rw [(hY _ (Int.natCast_nonneg _) (hxw x)).2]; exact h1

end SkewRestorationBash
