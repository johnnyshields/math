/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsHeadFlags
import SkewRestorationBash.Exit.CellsReflectedBoard
import SkewRestorationBash.Exit.CellsRotateWords

/-!
# The reflected initial board of a receipt's read

The reflected board required by the initial law of the opposite read, with its turn and its flag
inclusions, from a receipt, the native zero tables of the two directions, and the equality of the
words of the receipt's component with those of the original cells on `[0, w]`.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner

theorem d1_of_receipt {η ω : MarkedInner} (hω : ω.IsLegalNonempty) {s t : ℤ}
    (hph : ω.IsPhases s t)
    (hwω : ω.width = η.width)
    {D : Diagram} {n : ℕ} (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : 0 < η.period.toNat)
    (hw : η.period.toNat + ((η.period.toNat + η.width) + 1) ≤ n + 1)
    (hPlaced : PlacedPositiveComponent (chartBeta D) η.period.toNat
      (η.period.toNat + (η.period.toNat + η.width))) (hD : IsConnectedSkew D)
    (A : CentralOccupiedGridReceipt η (c := η.period.toNat) (l := η.width + 1) hTop hw)
    (N R : H8NativeRead η.width)
    (hInit : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)
      A.cell.window.proper.submatrix f f = N.initial)
    (hN : NativeZeroTable ω s t N)
    (hrev : (∀ i : Fin (η.width + 1), i ∈ R.zero.rows ↔ i.rev ∈ N.zero.cols) ∧
      (∀ i : Fin (η.width + 1), i ∈ R.zero.cols ↔ i.rev ∈ N.zero.rows))
    (hYE : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior D), IsConnectedSkew Y →
      η.period.toNat ≤ span Y → (∀ x : ℤ, 0 ≤ x → x ≤ ω.widthZ → Xw Y x = Xw ω.E x ∧ Yw Y x = Yw ω.E x)) :
    ∃ Tb : OrdinaryGapBoard (physicalRawMatrix (η.width + 1)),
      ordinaryCapTurn Tb.physicalInverse = N.initial ∧
      R.zero.rows ⊆ insert (Fin.last η.width) Tb.rows ∧ Tb.cols ⊆ R.zero.cols := by
  obtain ⟨Y, Ib, hYm, hYc, hspan, hIb, hIr, hIc⟩ :=
    receipt_initial_board hTop hp hw hPlaced hD A N hInit
  obtain ⟨h1, h2⟩ := head_flag_inclusions hω hph hwω N hN (hYE Y hYm hYc (by omega)) Ib hIr hIc
  obtain ⟨hr, hc⟩ := hrev
  exact reflected_initial_board N R Ib hIb hr hc h1 h2

end SkewRestorationBash
