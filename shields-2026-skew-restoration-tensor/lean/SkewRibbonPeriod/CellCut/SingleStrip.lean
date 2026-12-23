-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/SingleStrip.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/SingleStrip.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/SingleStrip.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.StripDifference
import SkewRibbonPeriod.CellCut.Sorting

/-!
# A single strip is one board determinant

Supports `thm:cell-cut` in `shields-2026-skew-ribbon-period.tex` (`app:cell-cut`), the subsection
"Two actual strips and the connected predecessor": at an endpoint with exactly one strip the jump
`𝒞_e - ℛ_e` is one signed replacement determinant, i.e. the determinant of a board with distinct
labels.

An inner strip at `e` is a column label `e` with `e + L` not a column label; an outer strip is a row
label `L + e` with `e` not a row label.  Without the other strip the jump is `+det` of the board
with `y = e` moved to `e + L`, or `-det` of the board with `x = L + e` moved to `e`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset Function

/-- The jump at `e`, written with the explicit sums. -/
noncomputable def jumpAt {s : ℕ} (L : ℕ) (X Y : Fin s → ℤ) (e : ℕ) : CompleteRing :=
  ∑ j ∈ Finset.univ.filter (fun j => Y j = e), colRep L X Y j -
    ∑ i ∈ Finset.univ.filter (fun i => X i = L + e), rowRep L X Y i

/-- A row replacement onto an existing row label vanishes. -/
theorem rowRep_eq_zero_of_row {s : ℕ} {L : ℕ} (hL : 1 ≤ L) (X Y : Fin s → ℤ) (i k : Fin s)
    (hk : X k = X i - L) : rowRep L X Y i = 0 := by
  have hne : k ≠ i := by rintro rfl; omega
  unfold rowRep
  exact boardDet_eq_zero_of_row _ _ hne (by simp [Function.update_of_ne hne, hk])

/-- A column replacement onto an existing column label vanishes. -/
theorem colRep_eq_zero_of_col {s : ℕ} {L : ℕ} (hL : 1 ≤ L) (X Y : Fin s → ℤ) (j k : Fin s)
    (hk : Y k = Y j + L) : colRep L X Y j = 0 := by
  have hne : k ≠ j := by rintro rfl; omega
  unfold colRep
  exact boardDet_eq_zero_of_col _ _ hne (by simp [Function.update_of_ne hne, hk])

/-- An inner strip alone: the jump is the determinant of the board with the column label `e`
moved to `e + L`. -/
theorem jumpAt_inner {s : ℕ} {L : ℕ} (hL : 1 ≤ L) (X Y : Fin s → ℤ) (hY : Injective Y) (e : ℕ)
    (j₀ : Fin s) (hj₀ : Y j₀ = e) (hout : ∀ i, X i = L + e → ∃ k, X k = e) :
    jumpAt L X Y e = boardDet X (Function.update Y j₀ (e + L)) := by
  unfold jumpAt
  have hf : Finset.univ.filter (fun j => Y j = e) = {j₀} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => hY (h.trans hj₀.symm), fun h => h ▸ hj₀⟩
  have hr : ∑ i ∈ Finset.univ.filter (fun i => X i = L + e), rowRep L X Y i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨k, hk⟩ := hout i hi
    exact rowRep_eq_zero_of_row hL X Y i k (by omega)
  rw [hr, hf, Finset.sum_singleton, sub_zero]
  unfold colRep
  congr 2
  rw [hj₀]

/-- An outer strip alone: the jump is minus the determinant of the board with the row label
`L + e` moved to `e`. -/
theorem jumpAt_outer {s : ℕ} {L : ℕ} (hL : 1 ≤ L) (X Y : Fin s → ℤ) (hX : Injective X) (e : ℕ)
    (i₀ : Fin s) (hi₀ : X i₀ = L + e) (hin : ∀ j, Y j = e → ∃ k, Y k = e + L) :
    jumpAt L X Y e = -boardDet (Function.update X i₀ e) Y := by
  unfold jumpAt
  have hf : Finset.univ.filter (fun i => X i = L + e) = {i₀} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => hX (h.trans hi₀.symm), fun h => h ▸ hi₀⟩
  have hc : ∑ j ∈ Finset.univ.filter (fun j => Y j = e), colRep L X Y j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨k, hk⟩ := hin j hj
    exact colRep_eq_zero_of_col hL X Y j k (by omega)
  rw [hc, hf, Finset.sum_singleton, zero_sub]
  unfold rowRep
  congr 2
  rw [hi₀]; congr 1; ring

theorem injective_update_of_not_mem {s : ℕ} {Y : Fin s → ℤ} (hY : Injective Y) (j₀ : Fin s) {v : ℤ}
    (hv : ∀ k, k ≠ j₀ → Y k ≠ v) : Injective (Function.update Y j₀ v) := by
  intro a b hab
  by_cases ha : a = j₀ <;> by_cases hb : b = j₀
  · rw [ha, hb]
  · exfalso
    rw [ha, Function.update_self, Function.update_of_ne hb] at hab
    exact hv b hb hab.symm
  · exfalso
    rw [hb, Function.update_self, Function.update_of_ne ha] at hab
    exact hv a ha hab
  · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
    exact hY hab

/-- **One strip is one signed board determinant** with injective labels. -/
theorem jumpAt_single_board {s : ℕ} {L : ℕ} (hL : 1 ≤ L) (X Y : Fin s → ℤ) (hX : Injective X)
    (hY : Injective Y) (e : ℕ)
    (hone : (∃ j₀, Y j₀ = e ∧ (∀ k, Y k ≠ e + L) ∧ ∀ i, X i = L + e → ∃ k, X k = e) ∨
      (∃ i₀, X i₀ = L + e ∧ (∀ k, X k ≠ e) ∧ ∀ j, Y j = e → ∃ k, Y k = e + L)) :
    ∃ (X' Y' : Fin s → ℤ) (s₀ : ℤ), Injective X' ∧ Injective Y' ∧ (s₀ = 1 ∨ s₀ = -1) ∧
      jumpAt L X Y e = (s₀ : CompleteRing) * boardDet X' Y' := by
  rcases hone with ⟨j₀, hj₀, hnot, hout⟩ | ⟨i₀, hi₀, hnot, hin⟩
  · refine ⟨X, Function.update Y j₀ (e + L), 1, hX,
      injective_update_of_not_mem hY j₀ (fun k _ => hnot k), Or.inl rfl, ?_⟩
    rw [jumpAt_inner hL X Y hY e j₀ hj₀ hout]; simp
  · refine ⟨Function.update X i₀ e, Y, -1, injective_update_of_not_mem hX i₀
      (fun k _ => hnot k), hY, Or.inr rfl, ?_⟩
    rw [jumpAt_outer hL X Y hX e i₀ hi₀ hin]; simp

end SkewRibbonPeriod
