-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Core/GapCoarsening.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Core/GapCoarsening.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Core/GapCoarsening.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Coarsening

/-!
# The interval-cycle expansion with explicit `h_1` powers

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), `eq:cell-coarsenings`.

For a board whose adjacent gaps `x_{k+1} - y_k` are `0` or `1`, and whose interior rows satisfy
`x_{k+2} < y_k` (the row inequality `r_i > g_{i-1} + g_i`), the Jacobi--Trudi matrix is upper
Hessenberg, and the board determinant is the signed sum over contiguous partitions of
`h_{q_B}` times `h_1` to the number of gap-one edges inside the block, with
`q_B = x_i - y_{j-1}`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset

/-- The block weight of a board whose gaps are `0` or `1`: the corner entry times a power of
`h_1` counting the gap-one edges inside the block. -/
theorem blockWt_gapOne {s : ℕ} (xs ys : ℕ → ℤ)
    (hg : ∀ k, k + 1 < s → xs (k + 1) - ys k = 0 ∨ xs (k + 1) - ys k = 1)
    (i j : ℕ) (hj : j ≤ s) :
    blockWt (fun r c => complete (xs r - ys c)) i j =
      complete (xs i - ys (j - 1)) *
        (complete 1) ^ ((Finset.Ico i (j - 1)).filter (fun k => xs (k + 1) - ys k = 1)).card := by
  unfold blockWt
  congr 1
  rw [← Finset.prod_const, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro k hk
  have hk' := (Finset.mem_Ico.mp hk).2
  rcases hg k (by omega) with h | h
  · simp [h, complete_zero]
  · simp [h]

theorem cutProd_congr {R : Type*} [CommRing R] (a b : ℕ → ℕ → R) :
    ∀ l : List ℕ, (∀ p ∈ l.zip l.tail, blockWt a p.2 p.1 = blockWt b p.2 p.1) →
      cutProd a l = cutProd b l := by
  intro l
  induction l with
  | nil => intro _; simp [cutProd]
  | cons x t ih =>
    intro h
    cases t with
    | nil => simp [cutProd]
    | cons y u =>
      rw [cutProd_cons_cons, cutProd_cons_cons]
      rw [h (x, y) (by simp), ih (fun p hp =>
        h p (by rw [List.tail_cons, List.zip_cons_cons]; exact List.mem_cons_of_mem _ hp))]

/-- The block weight `h_{q_B} h_1^{(gap-one edges in B)}` of the block `[i, j)` of a board. -/
noncomputable def gapWt (xs ys : ℕ → ℤ) (i j : ℕ) : CompleteRing :=
  complete (xs i - ys (j - 1)) *
    (complete 1) ^ ((Finset.Ico i (j - 1)).filter (fun k => xs (k + 1) - ys k = 1)).card

theorem le_of_mem_cutList {N : ℕ} {K : Finset ℕ} (hK : K ⊆ Finset.Ioo 0 N) {a : ℕ}
    (ha : a ∈ cutList K N) : a ≤ N := by
  unfold cutList at ha
  simp only [List.mem_cons, List.mem_append, Finset.mem_sort] at ha
  rcases ha with h | h | h
  · omega
  · exact (Finset.mem_Ioo.mp (hK h)).2.le
  · rcases h with h | h
    · omega
    · simp at h

/-- **Interval-cycle expansion with `h_1` powers** (`eq:cell-coarsenings`): a board whose
Jacobi--Trudi matrix is upper Hessenberg, whose column labels are nonnegative, and whose adjacent
gaps `x_{k+1} - y_k` are `0` or `1` has determinant the signed sum, over the contiguous partitions
of its rows, of the products of `h_{q_B} h_1^{(gap-one edges in B)}`. -/
theorem boardDet_gapForm {s : ℕ} (hs : 1 ≤ s) (X Y : Fin s → ℤ) (hY : ∀ j, 0 ≤ Y j)
    (hH : ∀ i j : Fin s, (j : ℕ) + 1 < i → X i < Y j)
    (hg : ∀ k : ℕ, k + 1 < s → extX X (k + 1) - extY Y k = 0 ∨ extX X (k + 1) - extY Y k = 1) :
    boardDet X Y = ∑ K ∈ (Finset.Ioo 0 s).powerset,
      (-1 : CompleteRing) ^ (s - 1 - K.card) *
        (((cutList K s).zip (cutList K s).tail).map
          fun p => gapWt (extX X) (extY Y) p.2 p.1).prod := by
  rw [boardDet_eq_sum_partitions hs X Y hY hH]
  apply Finset.sum_congr rfl
  intro K hK
  rw [Finset.mem_powerset] at hK
  congr 1
  unfold cutProd
  congr 1
  apply List.map_congr_left
  intro p hp
  have hp1 : p.1 ∈ cutList K s := (List.of_mem_zip hp).1
  exact blockWt_gapOne (extX X) (extY Y) hg p.2 p.1 (le_of_mem_cutList hK hp1)

end SkewRibbonPeriod
