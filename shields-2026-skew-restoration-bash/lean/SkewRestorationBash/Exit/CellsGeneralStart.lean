/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsD1
import SkewRestorationBash.Exit.CellsChildCreation
import SkewRestorationBash.Exit.CellsReceiptFlags
import SkewRestorationBash.PureCellH8StartOfReceipt

/-!
# Receipt-to-board facts at a general start grid

The initial board, the reflected board and the creation column of a receipt's child, stated for a
receipt at an arbitrary start `c` rather than at the first grid `c = p`.  The start data is
`FirstH8StartAt` throughout.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewCoframeRigidity.Coframe (CohField rowPos colPos)

/-- The initial block of a start at any grid is the physical inverse of a board of its head
flags. -/
theorem firstStartAt_initial_board {D : SkewGluing.Diagram} {n q p w : ℕ}
    {ht : (SkewGluing.cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)} {N : H8NativeRead w}
    {T : PowerSeries CohField} (B : FirstH8StartAt D (q := q) (p := p) ht N T) :
    ∃ Ib : OrdinaryGapBoard (physicalRawMatrix (w + 1)),
      Ib.physicalInverse = N.initial ∧
      (∀ x : Fin (w + 1), x ∈ Ib.rows ↔ ∃ i, (B.rows i).val = x.val) ∧
      (∀ x : Fin (w + 1), x ∈ Ib.cols ↔ ∃ j, (B.cols j).val = x.val) := by
  obtain ⟨Ib, hIb, hr, hc⟩ := head_block_board (N := p + w) (w := w) B.rows B.cols B.inverse
    B.raw_mul_inv B.inv_mul_raw B.proper_cut (by omega)
  refine ⟨Ib, ?_, hr, hc⟩
  rw [hIb]
  have h := B.initial_read
  dsimp only at h
  rw [B.proper_read] at h
  exact h

theorem firstH8StartAt_of_receipt_flags {η : MarkedInner} {D : Diagram} {n c : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hp : 0 < η.period.toNat)
    (hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1)
    (A : CentralOccupiedGridReceipt η (c := c) (l := η.width + 1) hTop hw)
    (N : H8NativeRead η.width)
    (hInit : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)
      A.cell.window.proper.submatrix f f = N.initial) :
    ∃ B : FirstH8StartAt D (q := c) (p := η.period.toNat) (w := η.width) hTop N
      (centralNativeCellProduct η),
      (∀ x : ℕ, (∃ i, (B.rows i).val = x) ↔ ∃ i, (A.border.rows (Sum.inl i)).val = x) ∧
      (∀ x : ℕ, (∃ i, (B.cols i).val = x) ↔ ∃ i, (A.border.cols (Sum.inl i)).val = x) :=
  ⟨FirstH8StartAt.ofReceipt hp hw A N hInit, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

/-- The initial block of the read of a receipt at any grid is the inverse of a board whose flags
are the retained rows and columns of the receipt's component at positive positions. -/
theorem receipt_initial_board_at {η : MarkedInner} {D : Diagram} {n c : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hp : 0 < η.period.toNat)
    (hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1)
    (hD : IsConnectedSkew D)
    (A : CentralOccupiedGridReceipt η (c := c) (l := η.width + 1) hTop hw)
    (N : H8NativeRead η.width)
    (hInit : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)
      A.cell.window.proper.submatrix f f = N.initial) :
    ∃ Y : Diagram, ∃ Ib : OrdinaryGapBoard (physicalRawMatrix (η.width + 1)),
      Y ∈ edgeComponents (SkewRibbonPeriod.interior D) ∧ IsConnectedSkew Y ∧
      span Y = η.period.toNat + η.width ∧ Ib.physicalInverse = N.initial ∧
      (∀ x : Fin (η.width + 1), x ∈ Ib.rows ↔ x.val ≠ 0 ∧ Xw Y (x.val : ℤ) = 1) ∧
      (∀ x : Fin (η.width + 1), x ∈ Ib.cols ↔ x.val ≠ 0 ∧ Yw Y (x.val : ℤ) = 1) := by
  obtain ⟨B, hBr, hBc⟩ := firstH8StartAt_of_receipt_flags hTop hp hw A N hInit
  obtain ⟨Ib, hIb, hr, hc⟩ := firstStartAt_initial_board B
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

/-- The reflected initial board of a receipt's read at any grid. -/
theorem d1_of_receipt_at {η ω : MarkedInner} (hω : ω.IsLegalNonempty) {s t : ℤ}
    (hph : ω.IsPhases s t)
    (hwω : ω.width = η.width)
    {D : Diagram} {n c : ℕ} (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : 0 < η.period.toNat)
    (hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1) (hD : IsConnectedSkew D)
    (A : CentralOccupiedGridReceipt η (c := c) (l := η.width + 1) hTop hw)
    (N R : H8NativeRead η.width)
    (hInit : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)
      A.cell.window.proper.submatrix f f = N.initial)
    (hN : NativeZeroTable ω s t N)
    (hrev : (∀ i : Fin (η.width + 1), i ∈ R.zero.rows ↔ i.rev ∈ N.zero.cols) ∧
      (∀ i : Fin (η.width + 1), i ∈ R.zero.cols ↔ i.rev ∈ N.zero.rows))
    (hYE : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior D), IsConnectedSkew Y →
      η.period.toNat ≤ span Y →
        (∀ x : ℤ, 0 ≤ x → x ≤ ω.widthZ → Xw Y x = Xw ω.E x ∧ Yw Y x = Yw ω.E x)) :
    ∃ Tb : OrdinaryGapBoard (physicalRawMatrix (η.width + 1)),
      ordinaryCapTurn Tb.physicalInverse = N.initial ∧
      R.zero.rows ⊆ insert (Fin.last η.width) Tb.rows ∧ Tb.cols ⊆ R.zero.cols := by
  obtain ⟨Y, Ib, hYm, hYc, hspan, hIb, hIr, hIc⟩ :=
    receipt_initial_board_at hTop hp hw hD A N hInit
  obtain ⟨h1, h2⟩ := head_flag_inclusions hω hph hwω N hN (hYE Y hYm hYc (by omega)) Ib hIr hIc
  obtain ⟨hr, hc⟩ := hrev
  exact reflected_initial_board N R Ib hIb hr hc h1 h2

/-- The creation column of the child's head board of a receipt at any grid. -/
theorem child_head_creation_at {η : MarkedInner} {D : Diagram} {n c : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hp : 0 < η.period.toNat)
    (hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1)
    (A : CentralOccupiedGridReceipt η (c := c) (l := η.width + 1) hTop hw)
    (N : H8NativeRead η.width)
    (hInit : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)
      A.cell.window.proper.submatrix f f = N.initial)
    {Y : Diagram}
    (hProf : cellProfile Y = ⟨A.rank, connectedBetaProfile A.child A.normalized A.connected⟩)
    {m : ℕ} (hm : m + 1 = η.period.toNat + η.width)
    (hY : (cellProfile Y).2.xi 0 = ((m + 1 : ℕ) : ℤ))
    (g : (PowerSeries CohField)ˣ)
    (hg : ∀ k ≤ η.width, PowerSeries.coeff k (g : PowerSeries CohField) =
      wholeCreationCoefficients (cellProfile Y).2 hY k) :
    ∃ Ib : OrdinaryGapBoard (physicalRawMatrix (η.width + 1)),
      Ib.physicalInverse = N.initial ∧
      (capSeriesGauge η.width g : Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) *ᵥ
        Pi.single 0 1 = creationColumn Ib.physicalInverse (physicalRawMatrix (η.width + 1))
          (Pi.single 0 1) := by
  obtain ⟨B, hBr, hBc⟩ := firstH8StartAt_of_receipt_flags hTop hp hw A N hInit
  obtain ⟨Ib, hIb, hr, hc⟩ := firstStartAt_initial_board B
  have hrows : Set.range (rowPos (chartBeta Y)) = Set.range (rowPos A.child) := by
    unfold chartBeta
    rw [hProf, placed_profile_beta_eq]
  have hcols : Set.range (colPos (chartBeta Y)) = Set.range (colPos A.child) := by
    unfold chartBeta
    rw [hProf, placed_profile_beta_eq]
  have hrowsY : ∀ x : ℕ, (∃ iw, ((wholeProperRows (cellProfile Y).2 hY) iw).val = x) ↔
      ∃ i, (A.border.rows (Sum.inl i)).val = x := by
    intro x
    have hv (iw) : ((wholeProperRows (cellProfile Y).2 hY) iw).val = rowPos (chartBeta Y) iw :=
      whole_proper_row_val hY iw
    constructor
    · rintro ⟨iw, hiw⟩
      have : x ∈ Set.range (rowPos A.child) := by rw [← hrows]; exact ⟨iw, by rw [← hiw, hv]⟩
      obtain ⟨i, hi⟩ := this
      exact ⟨i, by rw [A.border.rowCoord, hi]⟩
    · rintro ⟨i, hi⟩
      have : x ∈ Set.range (rowPos (chartBeta Y)) := by
        rw [hrows]; exact ⟨i, by rw [← hi, A.border.rowCoord]⟩
      obtain ⟨iw, hiw⟩ := this
      exact ⟨iw, by rw [hv, hiw]⟩
  have hcolsY : ∀ x : ℕ, (∃ iw, ((wholeProperCols (cellProfile Y).2 hY) iw).val = x) ↔
      ∃ i, (A.border.cols (Sum.inl i)).val = x := by
    intro x
    have hv (iw) : ((wholeProperCols (cellProfile Y).2 hY) iw).val = colPos (chartBeta Y) iw :=
      whole_proper_col_val hY iw
    constructor
    · rintro ⟨iw, hiw⟩
      have : x ∈ Set.range (colPos A.child) := by rw [← hcols]; exact ⟨iw, by rw [← hiw, hv]⟩
      obtain ⟨i, hi⟩ := this
      exact ⟨i, by rw [A.border.colCoord, hi]⟩
    · rintro ⟨i, hi⟩
      have : x ∈ Set.range (colPos (chartBeta Y)) := by
        rw [hcols]; exact ⟨i, by rw [← hi, A.border.colCoord]⟩
      obtain ⟨iw, hiw⟩ := this
      exact ⟨iw, by rw [hv, hiw]⟩
  have hwn : η.width + 1 ≤ m + 1 := by omega
  have h0 : (0 : Fin (η.width + 1)) ∉ Ib.cols := by
    intro h
    obtain ⟨j, hj⟩ := (hc 0).mp h
    have := (hBc 0).mp ⟨j, hj⟩
    obtain ⟨i, hi⟩ := this
    rw [A.border.colCoord] at hi
    exact absurd hi (Nat.pos_iff_ne_zero.mp (SkewCoframeRigidity.Coframe.colPos_pos _ i))
  refine ⟨Ib, hIb, ?_⟩
  exact whole_cap_gauge_creation Y hY hwn Ib
    (fun x hx => (hrowsY x.val).mpr ((hBr x.val).mp ((hr x).mp hx)))
    (fun x _ hx => (hc x).mpr ((hBc x.val).mpr ((hcolsY x.val).mp hx))) h0 g hg

end SkewRestorationBash
