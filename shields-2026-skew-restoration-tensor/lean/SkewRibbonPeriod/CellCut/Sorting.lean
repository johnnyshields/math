-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Sorting.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Sorting.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Sorting.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.BoardMatrix
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Sorting the labels of a board determinant

Supports `thm:cell-cut` in `shields-2026-skew-ribbon-period.tex` (`app:cell-cut`): a replacement
determinant `ℛ_x` or `𝒞_y` is taken in the original order of the labels, so it is the determinant
of the sorted board up to a sign, and it vanishes when a label is duplicated.

For injective `X, Y` there are permutations `σ, τ` sorting both lists into strictly decreasing
order, and `boardDet X Y = ± boardDet (X ∘ σ) (Y ∘ τ)`.  A repeated row or column label gives zero.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative

theorem boardDet_row_perm {s : ℕ} (X Y : Fin s → ℤ) (σ : Equiv.Perm (Fin s)) :
    boardDet (X ∘ σ) Y = ((Equiv.Perm.sign σ : ℤ) : CompleteRing) * boardDet X Y := by
  unfold boardDet
  have : boardMat (X ∘ σ) Y = (boardMat X Y).submatrix σ id := by
    ext i j; simp [boardMat]
  rw [this, Matrix.det_permute]

theorem boardDet_col_perm {s : ℕ} (X Y : Fin s → ℤ) (τ : Equiv.Perm (Fin s)) :
    boardDet X (Y ∘ τ) = ((Equiv.Perm.sign τ : ℤ) : CompleteRing) * boardDet X Y := by
  unfold boardDet
  have : boardMat X (Y ∘ τ) = (boardMat X Y).submatrix id τ := by
    ext i j; simp [boardMat]
  rw [this, Matrix.det_permute']

/-- A repeated row label gives a vanishing determinant. -/
theorem boardDet_eq_zero_of_row {s : ℕ} (X Y : Fin s → ℤ) {i j : Fin s} (hij : i ≠ j)
    (h : X i = X j) : boardDet X Y = 0 := by
  unfold boardDet
  exact Matrix.det_zero_of_row_eq hij (by ext k; simp [boardMat, h])

/-- A repeated column label gives a vanishing determinant. -/
theorem boardDet_eq_zero_of_col {s : ℕ} (X Y : Fin s → ℤ) {i j : Fin s} (hij : i ≠ j)
    (h : Y i = Y j) : boardDet X Y = 0 := by
  unfold boardDet
  exact Matrix.det_zero_of_column_eq hij (by intro k; simp [boardMat, h])

/-- An injective list is sorted into strictly decreasing order by a permutation. -/
theorem exists_sort_strictAnti {s : ℕ} (X : Fin s → ℤ) (hX : Function.Injective X) :
    ∃ σ : Equiv.Perm (Fin s), StrictAnti (X ∘ σ) := by
  refine ⟨Tuple.sort (fun i => -X i), ?_⟩
  have hm := Tuple.monotone_sort (fun i => -X i)
  have hinj : Function.Injective (X ∘ Tuple.sort (fun i => -X i)) :=
    hX.comp (Tuple.sort _).injective
  intro a b hab
  have h1 : -X (Tuple.sort (fun i => -X i) a) ≤ -X (Tuple.sort (fun i => -X i) b) :=
    hm hab.le
  have h2 : X (Tuple.sort (fun i => -X i) b) ≠ X (Tuple.sort (fun i => -X i) a) :=
    fun h => hab.ne (hinj h.symm)
  simp only [Function.comp_apply]
  omega

/-- **Sorted form of a board determinant** with injective labels. -/
theorem boardDet_sorted {s : ℕ} (X Y : Fin s → ℤ) (hX : Function.Injective X)
    (hY : Function.Injective Y) :
    ∃ (σ τ : Equiv.Perm (Fin s)) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ StrictAnti (X ∘ σ) ∧
      StrictAnti (Y ∘ τ) ∧ boardDet X Y = (ε : CompleteRing) * boardDet (X ∘ σ) (Y ∘ τ) := by
  obtain ⟨σ, hσ⟩ := exists_sort_strictAnti X hX
  obtain ⟨τ, hτ⟩ := exists_sort_strictAnti Y hY
  refine ⟨σ, τ, (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ), ?_, hσ, hτ, ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h' | h' <;> simp [h, h']
  · rw [boardDet_col_perm, boardDet_row_perm]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h' | h' <;> simp [h, h']

/-- A strictly decreasing board with a row `ξ_i < ζ_i` has vanishing determinant: the `i + 1`
columns `c ≤ i` would need `i + 1` distinct rows above `i`. -/
theorem boardDet_eq_zero_of_lt {k : ℕ} (ξ ζ : Fin k → ℤ) (hξ : StrictAnti ξ) (hζ : Antitone ζ)
    (i : Fin k) (hi : ξ i < ζ i) : boardDet ξ ζ = 0 := by
  unfold boardDet
  rw [Matrix.det_apply']
  apply Finset.sum_eq_zero
  intro σ _
  have hex : ∃ c, ξ (σ c) < ζ c := by
    by_contra hcon
    push Not at hcon
    have hmaps : ∀ c ∈ Finset.Iic i, σ c ∈ Finset.Iio i := by
      intro c hc
      have hc' : c ≤ i := Finset.mem_Iic.mp hc
      have h1 : ζ i ≤ ζ c := hζ hc'
      have h2 := hcon c
      simp only [Finset.mem_Iio]
      by_contra hge
      push Not at hge
      have : ξ (σ c) ≤ ξ i := hξ.antitone hge
      omega
    have hcard := Finset.card_le_card_of_injOn σ hmaps (σ.injective.injOn)
    simp at hcard
  obtain ⟨c, hc⟩ := hex
  have : boardMat ξ ζ (σ c) c = 0 := by
    simp only [boardMat, Matrix.of_apply]
    exact complete_of_neg (by omega)
  have hp : ∏ i, boardMat ξ ζ (σ i) i = 0 := Finset.prod_eq_zero (Finset.mem_univ c) this
  rw [hp, mul_zero]

end SkewRibbonPeriod
