/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopIncl.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopBoards
import SkewRestorationClock.Cell.FirstHeadLower
import SkewRestorationClock.Operators.HeadsLowerEntry
import SkewRestorationClock.Operators.UniqueEndUpper
import SkewRestorationClock.Operators.StarDuality
import SkewRestorationClock.Operators.EnterObserved

/-!
# The initial inclusion at the first internal head, by the signature of the first rows

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`, two free first heads) and «Heads» (`lem:lower-entry`, `lem:include`): "For a
single unit signature, `lem:unique-end` leaves a strictly lower triangular error, so `lem:include`
applies directly.  Now suppose `d > 0` and a largest signature occurs just once.  At each internal
index the difference of the first rows ends at `d` [...].  By adjunction the first-row difference
at `M - i` gives `D e_w` of exact order `w - d` at `i`."

For a board `L` over `Frac Λ`, the window `s` of the first internal head, `B^+ = blk (projOp L) s`,
`B^- = blk (projOp (antiT L)) s`, and `Y` the deviation of `lem:enter` (`EnterOut`):

* `incl_of_enterOut_zero_row`: if the first rows of `B^+` and `B^-` agree (absence or two unit
  signatures), `Y` is strictly lower triangular by `eq:polar` alone, and `Incl w s` holds;
* `incl_of_enterOut_unit`: a single unit signature (`d = 0`): the displacements `> 0` vanish by
  `eq:polar`, the diagonal is the input `hdiag` (`lem:unique-end`);
* `incl_of_enterOut_pivot`: a single greatest signature `d > 0`: the exact order of `D e_w` for
  `D = B^+ - B^-` is the hypothesis of `lem:lower-entry`, and `hdiag` is the input
  (`FreeStopMirror` derives that order from the mirror head by adjunction).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators

/-- **The output of `lem:enter` at the window `s`** for the heads of the board `L`: the deviation
`Y` with zero first row, `B^± - A^± = e f_± ± Y`, `eq:comm` and `eq:polar`. -/
def EnterOut (m w s : ℕ) (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (Y : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) : Prop :=
  (∀ j, Y 0 j = 0) ∧
    Operators.blk (projOp m L jtSeries) s s (w + 1) -
        Operators.blk (projOp m L jtSeries) 0 0 (w + 1) =
      Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
          (Operators.blk (projOp m L jtSeries) s s (w + 1) 0) + (1 : LambdaField) • Y ∧
    Operators.blk (projOp m (antiT L) jtSeries) s s (w + 1) -
        Operators.blk (projOp m (antiT L) jtSeries) 0 0 (w + 1) =
      Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
          (Operators.blk (projOp m (antiT L) jtSeries) s s (w + 1) 0) + (-1 : LambdaField) • Y ∧
    (∀ u x : LambdaField⟦X⟧,
      ((Operators.blk (projOp m L jtSeries) s s (w + 1) -
            Operators.blk (projOp m (antiT L) jtSeries) s s (w + 1)) * mulMat w (act Y x) -
          mulMat w (act Y x) * (Operators.blk (projOp m L jtSeries) s s (w + 1) -
            Operators.blk (projOp m (antiT L) jtSeries) s s (w + 1))) *ᵥ coeffVec w u =
        ((Operators.blk (projOp m L jtSeries) s s (w + 1) -
            Operators.blk (projOp m (antiT L) jtSeries) s s (w + 1)) * mulMat w (act Y u) -
          mulMat w (act Y u) * (Operators.blk (projOp m L jtSeries) s s (w + 1) -
            Operators.blk (projOp m (antiT L) jtSeries) s s (w + 1))) *ᵥ coeffVec w x) ∧
    ∀ u x : LambdaField⟦X⟧, 2 * Matrix.trace (mulMat w u * Y * mulMat w x * Y) =
      Matrix.trace ((mulMat w x * mulMat w (act (Operators.blk (projOp m L jtSeries) s s (w + 1) -
            Operators.blk (projOp m (antiT L) jtSeries) s s (w + 1)) u) +
          mulMat w u * mulMat w (act (Operators.blk (projOp m L jtSeries) s s (w + 1) -
            Operators.blk (projOp m (antiT L) jtSeries) s s (w + 1)) x)) * Y) -
        fapp (Operators.blk (projOp m L jtSeries) s s (w + 1) 0 -
          Operators.blk (projOp m (antiT L) jtSeries) s s (w + 1) 0) (x * act Y u)

section Board

variable {m w s : ℕ} {C I : Finset (Fin (m + 1))}
  {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}

/-- **A strictly lower deviation gives the initial inclusion.** -/
theorem incl_of_enterOut_lower (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) (hw0 : 0 + (w + 1) ≤ m + 1) (hws : s + (w + 1) ≤ m + 1)
    (cH0 : IsCut L (0 + (w + 1))) (ca : IsCut L s) (caw : IsCut L (s + (w + 1)))
    {Y : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} (hY : EnterOut m w s L Y)
    (hlow : ∀ i j : Fin (w + 1), (i : ℕ) ≤ j → Y i j = 0) : Incl w s hw0 hws C I := by
  obtain ⟨e, he, hweak⟩ := Windows.exists_sorted_weak_pairing hL
  exact incl_first_head he hweak hL h0 hw0 hws (fun _ _ hk _ => absurd hk (Nat.not_lt_zero _))
    cH0 ca caw Y hY.2.1 hlow

/-- **Absence or two unit signatures.**  The first rows of the two first heads agree. -/
theorem incl_of_enterOut_zero_row (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) (hw0 : 0 + (w + 1) ≤ m + 1) (hws : s + (w + 1) ≤ m + 1)
    (cH0 : IsCut L (0 + (w + 1))) (ca : IsCut L s) (caw : IsCut L (s + (w + 1)))
    {Y : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} (hY : EnterOut m w s L Y)
    (hr0 : ∀ j, Operators.blk (projOp m L jtSeries) s s (w + 1) 0 j =
      Operators.blk (projOp m (antiT L) jtSeries) s s (w + 1) 0 j) :
    Incl w s hw0 hws C I :=
  incl_of_enterOut_lower hL h0 hw0 hws cH0 ca caw hY
    (first_head_lower_of_zero_row _ _ Y hY.1 (fun j => sub_eq_zero.mpr (hr0 j)) hY.2.2.2.2)

/-- **A single unit signature** (`d = 0`): the first rows differ only at the entry `0`.  The
displacements `> 0` of `Y` vanish by `eq:polar`; the diagonal is the conclusion of
`lem:unique-end` (`hdiag`). -/
theorem incl_of_enterOut_unit (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) (hw0 : 0 + (w + 1) ≤ m + 1) (hws : s + (w + 1) ≤ m + 1)
    (cH0 : IsCut L (0 + (w + 1))) (ca : IsCut L s) (caw : IsCut L (s + (w + 1)))
    {Y : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} (hY : EnterOut m w s L Y)
    (hrz : ∀ k : Fin (w + 1), 0 < (k : ℕ) →
      Operators.blk (projOp m L jtSeries) s s (w + 1) 0 k =
        Operators.blk (projOp m (antiT L) jtSeries) s s (w + 1) 0 k)
    (hdiag : ∀ i j : Fin (w + 1), (i : ℕ) = (j : ℕ) → Y i j = 0) : Incl w s hw0 hws C I := by
  have hup : ∀ a c : Fin (w + 1), (a : ℕ) + 0 < (c : ℕ) → Y a c = 0 :=
    upper_zero_above _ Y (Nat.zero_le _)
      (fun k hk => by
        rw [Matrix.sub_apply]; exact sub_eq_zero.mpr (hrz k hk)) hY.1 hY.2.2.2.2
  refine incl_of_enterOut_lower hL h0 hw0 hws cH0 ca caw hY (fun i j hij => ?_)
  rcases lt_or_eq_of_le hij with h | h
  · exact hup i j (by omega)
  · exact hdiag i j h

/-- **A single greatest signature `d > 0`, with the exact order of `D e_w`** (`D = B^+ - B^-`):
the hypotheses of `lem:lower-entry` with the displacement bound from `eq:polar`; the `d`-diagonal
is `hdiag` (`lem:unique-end`). -/
theorem incl_of_enterOut_pivot (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) (hw0 : 0 + (w + 1) ≤ m + 1) (hws : s + (w + 1) ≤ m + 1)
    (cH0 : IsCut L (0 + (w + 1))) (ca : IsCut L s) (caw : IsCut L (s + (w + 1)))
    {Y : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} (hY : EnterOut m w s L Y)
    {d c : ℕ} (hcd : c + d = w) (hd : 0 < d)
    (hrz : ∀ k : Fin (w + 1), d < (k : ℕ) →
      Operators.blk (projOp m L jtSeries) s s (w + 1) 0 k =
        Operators.blk (projOp m (antiT L) jtSeries) s s (w + 1) 0 k)
    (hrd : Operators.blk (projOp m L jtSeries) s s (w + 1) 0 ⟨d, by omega⟩ ≠
      Operators.blk (projOp m (antiT L) jtSeries) s s (w + 1) 0 ⟨d, by omega⟩)
    (hD0 : ∀ i : Fin (w + 1), (i : ℕ) < c →
      (Operators.blk (projOp m L jtSeries) s s (w + 1) -
        Operators.blk (projOp m (antiT L) jtSeries) s s (w + 1)) i (Fin.last w) = 0)
    (hD1 : (Operators.blk (projOp m L jtSeries) s s (w + 1) -
        Operators.blk (projOp m (antiT L) jtSeries) s s (w + 1)) ⟨c, by omega⟩ (Fin.last w) ≠ 0)
    (hdiag : ∀ i j : Fin (w + 1), (i : ℕ) + d = (j : ℕ) → Y i j = 0) :
    Incl w s hw0 hws C I := by
  have hup : ∀ a b : Fin (w + 1), (a : ℕ) + d < (b : ℕ) → Y a b = 0 :=
    upper_zero_above _ Y (by omega)
      (fun k hk => by
        rw [Matrix.sub_apply]; exact sub_eq_zero.mpr (hrz k hk)) hY.1 hY.2.2.2.2
  have hXup : ∀ i j : Fin (w + 1), (i : ℕ) + d ≤ (j : ℕ) → Y i j = 0 := by
    intro i j h
    rcases Nat.lt_or_ge ((i : ℕ) + d) j with h' | h'
    · exact hup i j h'
    · exact hdiag i j (by omega)
  have hcw : w - d = c := by omega
  refine incl_of_enterOut_lower hL h0 hw0 hws cH0 ca caw hY ?_
  refine lem_lower_entry _ Y _ d hd (by omega) (fun j => rfl) ?_ ?_ ?_ ?_ hY.1 hXup hY.2.2.2.1
    hY.2.2.2.2
  · rw [Matrix.sub_apply]; exact sub_ne_zero.mpr hrd
  · intro k hk; rw [Matrix.sub_apply]; exact sub_eq_zero.mpr (hrz k hk)
  · intro i hi; exact hD0 i (by omega)
  · have : (⟨w - d, by omega⟩ : Fin (w + 1)) = ⟨c, by omega⟩ := Fin.ext hcw
    rw [this]; exact hD1

end Board

end SkewRestorationClock.Cell
