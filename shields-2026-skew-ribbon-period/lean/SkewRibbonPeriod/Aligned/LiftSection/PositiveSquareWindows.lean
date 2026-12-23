/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.LiftSection.PositiveContactNonzero

/-!
# Squareness of the native system from the first window

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:positive-section`): the native system of the source `E`
is square, `|Y_E ∩ [0, q)| = |X_E ∩ (0, q)| + 1`.

Let `U` be an inner of `E` whose own native system is square (for a connected `U` of span `q` or a
legal mark `ω.E` of period `q`, the height of `U` at `q - 1` is one).  If the first window of `E`
against `U` holds as an inclusion (`X_E ∩ (0, q) ⊆ X_U`, `Y_U ⊆ Y_E`), then
`|Y_E'| ≥ |X_E'| + 1`, and the native system of `E` is square **exactly when the window is an
equality** on both lists, `X_E ∩ (0, q) = X_U ∩ (0, q)` and `Y_E ∩ [0, q) = Y_U ∩ [0, q)`
(`nativeSquare_iff_window_eq`).  The inclusion alone does not give squareness
(`scripts/check_native_square.py`).

**Differs from the paper's route.**  The paper reads the square system off the literal composite
`J ∘_ω U`, whose lists in `[0, q)` are those of `U`; here the equality of the window is the stated
input.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset SkewGluing

variable {E U : Diagram} {q : ℕ}

theorem mem_lowX_cell {x : ℤ} :
    x ∈ lowX (cellProfile E).2 q ↔ x ∈ betaX E ∧ 0 < x ∧ x < q := by
  rw [mem_lowX]; rfl

theorem mem_lowY_cell {y : ℤ} :
    y ∈ lowY (cellProfile E).2 q ↔ y ∈ betaY E ∧ y < q := by
  rw [mem_lowY]; rfl

/-- **One-sided window.**  An inclusion of the first window against a square inner forces at
least one more column than rows below `q`. -/
theorem lowSquare_ge_of_window (hU : NativeSquare U q)
    (hX : ∀ x ∈ betaX E, 0 < x → x < q → x ∈ betaX U) (hY : ∀ y ∈ betaY U, y < q → y ∈ betaY E) :
    (lowX (cellProfile E).2 q).card + 1 ≤ (lowY (cellProfile E).2 q).card := by
  have h1 : lowX (cellProfile E).2 q ⊆ lowX (cellProfile U).2 q := fun x hx => by
    rw [mem_lowX_cell] at hx ⊢
    exact ⟨hX x hx.1 hx.2.1 hx.2.2, hx.2⟩
  have h2 : (lowY (cellProfile U).2 q).filter (fun _ => True) ⊆ lowY (cellProfile E).2 q := by
    intro y hy
    rw [Finset.filter_true_of_mem (fun _ _ => trivial), mem_lowY_cell] at hy
    rw [mem_lowY_cell]
    exact ⟨hY y hy.1 hy.2, hy.2⟩
  have c1 := card_le_card h1
  have c2 := card_le_card h2
  rw [Finset.filter_true_of_mem (fun _ _ => trivial)] at c2
  have hU' : (lowY (cellProfile U).2 q).card = (lowX (cellProfile U).2 q).card + 1 := hU
  omega

/-- **Squareness is exactly equality of the first window.**  Against an inner `U` with a square
native system and the inclusion windows, the native system of `E` is square iff the window lists
agree in `[0, q)`. -/
theorem nativeSquare_iff_window_eq (hU : NativeSquare U q)
    (hX : ∀ x ∈ betaX E, 0 < x → x < q → x ∈ betaX U) (hY : ∀ y ∈ betaY U, y < q → y ∈ betaY E) :
    NativeSquare E q ↔
      (∀ x ∈ betaX U, 0 < x → x < q → x ∈ betaX E) ∧
        ∀ y ∈ betaY E, y < q → y ∈ betaY U := by
  have hU' : (lowY (cellProfile U).2 q).card = (lowX (cellProfile U).2 q).card + 1 := hU
  have h1 : lowX (cellProfile E).2 q ⊆ lowX (cellProfile U).2 q := fun x hx => by
    rw [mem_lowX_cell] at hx ⊢
    exact ⟨hX x hx.1 hx.2.1 hx.2.2, hx.2⟩
  have h2 : lowY (cellProfile U).2 q ⊆ lowY (cellProfile E).2 q := fun y hy => by
    rw [mem_lowY_cell] at hy ⊢
    exact ⟨hY y hy.1 hy.2, hy.2⟩
  have c1 := card_le_card h1
  have c2 := card_le_card h2
  constructor
  · intro hE
    have hE' : (lowY (cellProfile E).2 q).card = (lowX (cellProfile E).2 q).card + 1 := hE
    have e1 : lowX (cellProfile E).2 q = lowX (cellProfile U).2 q :=
      eq_of_subset_of_card_le h1 (by omega)
    have e2 : lowY (cellProfile U).2 q = lowY (cellProfile E).2 q :=
      eq_of_subset_of_card_le h2 (by omega)
    refine ⟨fun x hx h0 hlt => ?_, fun y hy hlt => ?_⟩
    · have : x ∈ lowX (cellProfile U).2 q := mem_lowX_cell.2 ⟨hx, h0, hlt⟩
      rw [← e1] at this
      exact (mem_lowX_cell.1 this).1
    · have : y ∈ lowY (cellProfile E).2 q := mem_lowY_cell.2 ⟨hy, hlt⟩
      rw [← e2] at this
      exact (mem_lowY_cell.1 this).1
  · rintro ⟨hX', hY'⟩
    have e1 : lowX (cellProfile U).2 q ⊆ lowX (cellProfile E).2 q := fun x hx => by
      rw [mem_lowX_cell] at hx ⊢
      exact ⟨hX' x hx.1 hx.2.1 hx.2.2, hx.2⟩
    have e2 : lowY (cellProfile E).2 q ⊆ lowY (cellProfile U).2 q := fun y hy => by
      rw [mem_lowY_cell] at hy ⊢
      exact ⟨hY' y hy.1 hy.2, hy.2⟩
    have d1 := card_le_card e1
    have d2 := card_le_card e2
    change (lowY (cellProfile E).2 q).card = (lowX (cellProfile E).2 q).card + 1
    omega

/-- **The native system of a source with the window of a square inner.** -/
theorem nativeSquare_of_window_eq (hU : NativeSquare U q)
    (hX : ∀ x : ℤ, 0 < x → x < q → (x ∈ betaX E ↔ x ∈ betaX U))
    (hY : ∀ y : ℤ, y < q → (y ∈ betaY E ↔ y ∈ betaY U)) : NativeSquare E q :=
  (nativeSquare_iff_window_eq hU (fun x hx h0 hlt => (hX x h0 hlt).1 hx)
    (fun y hy hlt => (hY y hlt).2 hy)).2 ⟨fun x hx h0 hlt => (hX x h0 hlt).2 hx,
      fun y hy hlt => (hY y hlt).1 hy⟩

end SkewRibbonPeriod
