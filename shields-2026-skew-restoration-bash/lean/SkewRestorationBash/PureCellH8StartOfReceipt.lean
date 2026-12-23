/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PureCellFirstFreeAdaptor
import SkewRestorationBash.CentralActualEntrance

/-!
# A start of the h8 stack from an occupied grid receipt

`CentralOccupiedGridReceipt` carries, for a full child placed at `c`, its bordered window, its proper
board and inverse, its pole constant `χ = h_S + γ` with `γ` omitting `h_S`, and the actual cell.
`FirstH8StartAt` is the same data with the native read's initial block.  The unit conditions on the child's own coframes, the numerator and the affine pole come from the
receipt; the constructor takes the placement of the child's initial proper head in the native initial
block as its one hypothesis.
-/

open scoped Matrix BigOperators WithZero

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField cohLetters topQuotientOf)

noncomputable section

local notation "PS" => PowerSeries CohField

/-- The child's forward coframe of a receipt has constant term one: the added output at the least
column is the constant term of the creation column. -/
theorem CentralOccupiedGridReceipt.forward_unit {η : MarkedInner} {D : Diagram} {n c l : ℕ}
    {ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1}
    (A : CentralOccupiedGridReceipt η (l := l) ht hw) :
    PowerSeries.coeff 0 A.cell.forward = 1 := by
  have hr := A.readout
  dsimp only at hr
  rw [hr.2.1]
  have h := congrFun (coframe_column_window_series
    (fun i : Fin (η.period.toNat + η.width + 1) => placedAnchorOutput A.border.cols
      A.border.inverse (fun i => physicalRawMatrix (η.period.toNat + η.width + 1)
        (A.border.rows (Sum.inl i)) (A.border.cols (Sum.inr ()))) i)) 0
  change PowerSeries.coeff 0 _ = _ at h
  rw [h, ← A.border.leastCol]
  exact placed_anchor_output_boundary _ _ _

/-- The child's backward coframe of a receipt has constant term one. -/
theorem CentralOccupiedGridReceipt.backward_unit {η : MarkedInner} {D : Diagram} {n c l : ℕ}
    {ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1}
    (A : CentralOccupiedGridReceipt η (l := l) ht hw) :
    PowerSeries.coeff 0 A.cell.backward = 1 := by
  have hr := A.readout
  dsimp only at hr
  rw [hr.2.2.1]
  have h := congrFun (coframe_column_window_series
    (fun i : Fin (η.period.toNat + η.width + 1) => placedAnchorInput A.border.rows
      A.border.inverse (fun j => physicalRawMatrix (η.period.toNat + η.width + 1)
        (A.border.rows (Sum.inr ())) (A.border.cols (Sum.inl j))) i.rev)) 0
  change PowerSeries.coeff 0 _ = _ at h
  rw [h, Fin.rev_zero, ← A.border.terminalRow]
  exact placed_anchor_input_boundary _ _ _

/-- **A start from a receipt.** -/
def FirstH8StartAt.ofReceipt {η : MarkedInner} {D : Diagram} {n c : ℕ}
    (hp : 0 < η.period.toNat)
    {ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    (hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1)
    (A : CentralOccupiedGridReceipt η (l := η.width + 1) ht hw)
    (N : H8NativeRead η.width)
    (hinit : A.cell.window.proper.submatrix
      (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1))
      (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)) = N.initial) :
    FirstH8StartAt D (q := c) (p := η.period.toNat) (w := η.width) ht N (centralNativeCellProduct η) := by
  have hps : η.period.toNat ≤ η.period.toNat + η.width := Nat.le_add_right _ _
  have hχ := actual_head_anchor_receipt (hp.trans_le hps) A.border.rows A.border.cols
    A.border.terminalRow A.border.leastCol A.border.inverse A.border.raw_mul
  have hr := A.readout
  dsimp only at hχ hr
  rw [hr.1] at hχ
  have hlau := (actual_anchor_laurent_data (η.period.toNat + η.width)
    (hp.trans_le hps) A.border.rows A.border.cols A.border.terminalRow
    A.border.leastCol A.border.inverse A.border.raw_mul).1
  have hex : ∃ γ : CohField, γ ∈ centralOtherRaws (η.period.toNat + η.width) ∧
      topQuotientOf physicalLetters (chartBeta η.E) = cohLetters (η.period.toNat + η.width) + γ := by
    rw [← hr.1]
    exact (by
      obtain ⟨γ, hγ, he⟩ := hlau
      exact ⟨γ, hγ, he⟩)
  refine
    { start := ?_
      bound := hw
      chi := topQuotientOf physicalLetters (chartBeta η.E)
      cell := A.cell
      gamma := hex.choose
      chi_eq := hex.choose_spec.2
      chi_nonzero := ?_
      gamma_omits := hex.choose_spec.1
      numerator_omits := central_occupied_numerator_omits ht hp hw A
      forward_unit := A.forward_unit
      backward_unit := A.backward_unit
      properSize := _
      rows := Function.Embedding.inl.trans A.border.rows
      cols := Function.Embedding.inl.trans A.border.cols
      inverse := A.border.inverse
      raw_mul_inv := A.border.raw_mul
      inv_mul_raw := A.border.mul_raw
      proper_cut := A.border.privateCut
      proper_read := hr.2.2.2
      initial_read := hinit }
  · have hs : SkewCoframeRigidity.Coframe.span A.child = η.period.toNat + η.width := A.childSpan
    refine ⟨A.rank, A.child, A.connected, A.normalized, by rw [hs], A.before,
      (show HasPhysicalSquareCutBefore D (c + (η.period.toNat + η.width) + 1) by
        simpa only [Nat.add_assoc] using A.after), ?_⟩
    rw [hs]
    exact ⟨A.seats, A.rowsPlaced, A.colsPlaced⟩
  · exact hχ.2.1


/-- The native read with its initial block replaced. -/
def nativeWithInitial {w : ℕ} (N : H8NativeRead w) (I : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :
    H8NativeRead w := { N with initial := I }

/-- **`initial_read` is a choice, not a hypothesis.**  The initial block of a native read is data of
`H8NativeRead`: for any native read `N`, the read `{ N with initial := I }` with `I` the child's
initial proper head has `hinit` by `rfl`.  The substantive fact about the initial block, the native
initial law `normalizedInverse G N.initial = N.zeroModel - e₀ ⊗ (…)`, is `H8NativePairLaws.left_initial`
for this modified read (`mate_pair_laws_of_exit`, via `d1_of_receipt`), not part of the start. -/
def FirstH8StartAt.ofReceiptInitial {η : MarkedInner} {D : Diagram} {n c : ℕ}
    (hp : 0 < η.period.toNat)
    {ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    (hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1)
    (A : CentralOccupiedGridReceipt η (l := η.width + 1) ht hw)
    (N : H8NativeRead η.width) :
    FirstH8StartAt D (q := c) (p := η.period.toNat) (w := η.width) ht
      (nativeWithInitial N (A.cell.window.proper.submatrix
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1))
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1))))
      (centralNativeCellProduct η) :=
  FirstH8StartAt.ofReceipt hp hw A _ rfl

end

end SkewRestorationBash
