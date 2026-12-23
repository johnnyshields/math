/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsFirstStartData
import SkewRestorationBash.Exit.CellsFirstGridStart
import SkewRestorationBash.Exit.CellsFirstGridFree
import SkewRestorationBash.Exit.CellsSinglyFreeFrame
import SkewRestorationBash.Exit.CellsSourceBits
import SkewRestorationBash.Exit.CellsFreeHeadWords

/-!
# The first field of a read, by the kind of its first grid

`first_of_read` assembles the first grid's vector (`FirstGridVector`) of a read from lane 1's two cases:
a read with a child at `p` is a start (`first_grid_vector_of_start`), and a read with none has a free
first grid, since no child can start at `0` (`first_grid_vector_of_free_zero`, `_one`).  The first grid
of a read is never the end of a child.  `source_free_first_words` gives the flags of the first free head
of a source read from the compiler words, and `law_at_first_of_law` puts the initial-block law at the
first grid in the form `first_of_read` takes.  For the mate reads the flags of the first free head are the
grid-one return of the mate and remain an input.
-/

open scoped Matrix BigOperators WithZero

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField cohLetters topQuotientOf)

noncomputable section

/-- A grid-one start from a receipt, with its pole identified with the mark's. -/
theorem firstH8Start_of_receipt_chi {η : MarkedInner} {D : Diagram} {n : ℕ}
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
      B.chi = topQuotientOf physicalLetters (chartBeta η.E) := by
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
    A.border.privateCut, hr.2.2.2, hInit⟩, rfl⟩

/-- **The first grid's vector of a read, by the kind of its first grid.**  A read whose first grid
starts a child has the vector of `first_grid_vector_of_start`; a read with no child at `p` has a free
first grid (no child at `0` is possible), and the vector of `first_grid_vector_of_free_zero` or `_one`
from the native flags of its words at the first head.  The inputs are the initial-block law of the
start receipt at `c = p`, the flags of the free first head (the grid-one return of the read), and a
receipt of the read for the pole. -/
theorem first_of_read {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {C Hm X : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card) (hdis : HasDiscreteInterior C)
    (hne : (SkewRibbonPeriod.interior C).Nonempty) (hHm : IsConnectedSkew Hm)
    (hwhole : cellSchur (η.compose C) = cellSchur Hm) (hgC : 1 < span C)
    (hXcase : X = η.compose C ∨ X = rotate (η.compose C) ∨ X = Hm ∨ X = rotate Hm)
    (hX : IsConnectedSkew X) (hXw : cellSchur X = cellSchur (η.compose C)) {n : ℕ}
    (ht : (cellProfile X).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (N O : H8NativeRead η.width) (cN cO : CohField)
    (hpair : H8NativePairLaws (η.period.toNat + η.width) N O (centralNativeCellProduct η) cN cO)
    (hGauge : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile X).2 ht).coefficients k =
      PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (hlaw : ∀ {c : ℕ}, c = 1 * η.period.toNat →
      ∀ {hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1}
      (A : CentralOccupiedGridReceipt η (c := c) (l := η.width + 1) ht hw),
      H8NativePairLaws (η.period.toNat + η.width)
        (nativeWithInitial N (A.cell.window.proper.submatrix
          (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1))
          (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)))) O
        (centralNativeCellProduct η) cN cO)
    (hfit : η.period.toNat + (η.width + 1) ≤ n + 1)
    (hrec : ∃ (c l : ℕ) (hwc : c + ((η.period.toNat + η.width) + 1) ≤ n + 1),
      Nonempty (CentralOccupiedGridReceipt η (c := c) (l := l) ht hwc))
    (hwords : FreeAt X η.period.toNat η.width 1 →
      (∀ i : Fin (η.width + 1),
        ((i ∈ N.zero.rows) ↔ Xw X ((η.period.toNat + i.val : ℕ) : ℤ) = 1) ∧
        ((i ∈ N.zero.cols) ↔ Yw X ((η.period.toNat + i.val : ℕ) : ℤ) = 1)) ∨
      (∀ i : Fin (η.width + 1),
        ((i ∈ N.one.rows) ↔ Xw X ((η.period.toNat + i.val : ℕ) : ℤ) = 1) ∧
        ((i ∈ N.one.cols) ↔ Yw X ((η.period.toNat + i.val : ℕ) : ℤ) = 1))) :
    ∃ b₁ : Fin (η.width + 1) → CohField, FirstGridVector η ht N b₁ := by
  classical
  have hp : 0 < η.period.toNat := by have := hη.period_pos; omega
  have hwp : η.width < η.period.toNat := by
    have h : (η.width : ℤ) < η.period := hη.2.2.1.2
    have := Int.toNat_of_nonneg hη.period_pos.le
    omega
  by_cases hs : PlacedPositiveComponent (chartBeta X) η.period.toNat
      (η.period.toNat + (η.period.toNat + η.width))
  · obtain ⟨-, hw, ⟨A⟩⟩ := central_pure_cell_occupied_grid_receipt hη hq hC hC₂ hdis hne hX hXw ht
      (c := η.period.toNat) (l := η.width + 1) (Or.inl rfl) hs
    have hpr := hlaw (Nat.one_mul _).symm A
    obtain ⟨B, hchi⟩ := firstH8Start_of_receipt_chi ht hp hw hs A
      (nativeWithInitial N (A.cell.window.proper.submatrix
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1))
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)))) rfl
    exact first_grid_vector_of_start hp hwp ht N O _ cN cO hpr B hchi hGauge
  · have h0 : ¬ PlacedPositiveComponent (chartBeta X) (0 * η.period.toNat)
        (0 * η.period.toNat + (η.period.toNat + η.width)) := by
      intro hpl
      have h1 := cellStart_of_start hpl
      have h2 := cell_start_zero_outside (chartBeta X) (S := η.period.toNat + η.width)
        (q := 0 * η.period.toNat) (Or.inl (by simp))
      rw [h1] at h2
      exact absurd h2 one_ne_zero
    have hf : FreeAt X η.period.toNat η.width 1 := by
      refine freeAt_of_no_start hη hq hC hC₂ hdis hne hHm hwhole le_rfl hgC hXcase ?_ ?_
      · simpa using h0
      · simpa using hs
    obtain ⟨c, l, hwc, ⟨A⟩⟩ := hrec
    rcases hwords hf with hz | ho
    · exact first_grid_vector_of_free_zero hp hwp hX ht A hfit hf N hGauge hz
    · exact first_grid_vector_of_free_one hp hwp hX ht A hfit hf N O cN cO hpair hGauge ho


/-- The initial-block law of a start receipt at the first grid, from the law at `g p`. -/
theorem law_at_first_of_law {η : MarkedInner} {X : Diagram} {n : ℕ}
    (ht : (cellProfile X).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (N O : H8NativeRead η.width) (cN cO : CohField)
    (law : ∀ {g : ℕ} {hw : g * η.period.toNat + ((η.period.toNat + η.width) + 1) ≤ n + 1}
      (R : CentralOccupiedGridReceipt η (c := g * η.period.toNat) (l := η.width + 1) ht hw),
      H8NativePairLaws (η.period.toNat + η.width)
        (nativeWithInitial N (R.cell.window.proper.submatrix
          (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1))
          (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)))) O
        (centralNativeCellProduct η) cN cO) :
    ∀ {c : ℕ}, c = 1 * η.period.toNat →
      ∀ {hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1}
      (A : CentralOccupiedGridReceipt η (c := c) (l := η.width + 1) ht hw),
      H8NativePairLaws (η.period.toNat + η.width)
        (nativeWithInitial N (A.cell.window.proper.submatrix
          (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1))
          (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)))) O
        (centralNativeCellProduct η) cN cO := by
  intro c hc hw A
  subst hc
  exact law A

/-- **The flags of the first free head of a source read.**  The read `X = η.compose C` is free at the
first grid, so the coarse bits there are equal and the closed words of `X` at the first head are the
rows and columns of the zero or of the one native table. -/
theorem source_free_first_words {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C X : Diagram} (hC : IsConnectedSkew C)
    (hX : X = η.compose C) (hXc : IsConnectedSkew X) (hgC : 1 < span C)
    (hf : FreeAt X η.period.toNat η.width 1) (N : H8NativeRead η.width)
    (hZ : NativeZeroTable η s t N) (hO : NativeOneTable η s t N) :
    (∀ i : Fin (η.width + 1),
      ((i ∈ N.zero.rows) ↔ Xw X ((η.period.toNat + i.val : ℕ) : ℤ) = 1) ∧
      ((i ∈ N.zero.cols) ↔ Yw X ((η.period.toNat + i.val : ℕ) : ℤ) = 1)) ∨
    (∀ i : Fin (η.width + 1),
      ((i ∈ N.one.rows) ↔ Xw X ((η.period.toNat + i.val : ℕ) : ℤ) = 1) ∧
      ((i ∈ N.one.cols) ↔ Yw X ((η.period.toNat + i.val : ℕ) : ℤ) = 1)) := by
  subst hX
  have hbit := source_bit_of_free hη hph hq hC le_rfl hgC hXc hf
  obtain ⟨bit, hb⟩ := h8_native_words_at_of_compiler hη hph hq hC hgC.le hbit N (fun bit => by
    cases bit
    · exact hZ
    · exact hO)
  have e : ∀ i : Fin (η.width + 1), 1 * η.period.toNat + 0 + i.val = η.period.toNat + i.val :=
    fun i => by omega
  cases bit
  · refine Or.inl (fun i => ?_)
    have := hb i
    simp only [e] at this
    exact this
  · refine Or.inr (fun i => ?_)
    have := hb i
    simp only [e] at this
    exact this

end
end SkewRestorationBash
