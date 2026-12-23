/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewParityWord.Layers
import SkewParityWord.Example.Residuals

/-!
# The closing example of the run-size section

Formalizes `shields-2026-skew-parity-word.tex`, «Run sizes and maximizing deletions»
(`sec:batches`), the closing paragraph about the pair `cellF`, `cellZ` of `sec:reduction`: the
length-three starts are `A_3 = {0, 1, 2, 4}` on `cellF` and `{0, 2, 3, 4}` on `cellZ`, and the
unique four-vertex path in the length-two layer occupies the starts `0` through `3` on `cellF` and
`2` through `5` on `cellZ`.

The displacements `d_i = b_i - 2 i` of the sorted targets are computed (`cellF_disp`, `cellZ_disp`)
from the explicit sorted lists of the targets, through `FlagPair.b_eq_getElem_of_target`.  The
layers are `FlagPair.layerStarts`.  The graph on `A_2` has an edge `i — i + 1` for each
`i ∈ A_3`, so a path is a maximal run of consecutive members of `A_3`; `IsPathRun E i m` says that
`i, …, i + m - 2` lie in `E` while `i + m - 1` and `i - 1` do not, which is the path on the `m`
vertices `i, …, i + m - 1`.  The words recovering the run sizes, and the last-even signed sum, are
statements of the paper's prose that carry no further claim here.

Sorry-free.
-/

namespace SkewParityWord.Example

open Finset

variable {N r : ℕ}

/-- The sorted target of `G` read off an increasing list of its elements. -/
theorem FlagPair.b_eq_getElem_of_target (G : FlagPair N r) (l : List ℕ) (hl : l.SortedLT)
    (hlen : l.length = N + 1) (ht : G.target = l.toFinset) (i : Fin (N + 1)) :
    G.b i = l[i.val]'(by omega) := by
  unfold FlagPair.b
  have hf := Finset.orderEmbOfFin_unique (s := G.target) G.card_target
    (f := fun i : Fin (N + 1) ↦ l[i.val]'(by omega))
    (fun i ↦ by rw [ht]; exact List.mem_toFinset.mpr (List.getElem_mem _))
    (fun i j hij ↦ hl.strictMono_get (show (⟨i.val, by omega⟩ : Fin l.length) <
      ⟨j.val, by omega⟩ from hij))
  exact (congrFun hf i).symm

/-- The displacements `d_i` of a pair whose target is the increasing list `l`. -/
theorem FlagPair.disp_eq_getElem_of_target (G : FlagPair N r) (l : List ℕ) (hl : l.SortedLT)
    (hlen : l.length = N + 1) (ht : G.target = l.toFinset) (i : ℕ) :
    G.disp i = if h : i < N + 1 then l[i]'(by omega) - 2 * i else 0 := by
  unfold FlagPair.disp
  by_cases h : i < N + 1
  · simp only [h, dite_true]
    rw [FlagPair.b_eq_getElem_of_target G l hl hlen ht]
  · simp [h]

theorem cellF_target : cellF.target = [3, 6, 7, 8, 11, 12, 14, 15].toFinset := by decide
theorem cellZ_target : cellZ.target = [3, 4, 7, 10, 11, 12, 14, 15].toFinset := by decide

/-- The displacements of `cellF`: `(3, 4, 3, 2, 3, 2, 2, 1)`, and `0` beyond the frame. -/
theorem cellF_disp (i : ℕ) : cellF.disp i = [3, 4, 3, 2, 3, 2, 2, 1].getD i 0 := by
  rw [FlagPair.disp_eq_getElem_of_target cellF [3, 6, 7, 8, 11, 12, 14, 15] (by decide) rfl
    cellF_target]
  by_cases h : i < 8
  · interval_cases i <;> rfl
  · have h' : ¬ i < 7 + 1 := h
    simp only [h', dite_false]
    rw [List.getD_eq_default _ _ (by simp; omega)]

/-- The displacements of `cellZ`: `(3, 2, 3, 4, 3, 2, 2, 1)`, and `0` beyond the frame. -/
theorem cellZ_disp (i : ℕ) : cellZ.disp i = [3, 2, 3, 4, 3, 2, 2, 1].getD i 0 := by
  rw [FlagPair.disp_eq_getElem_of_target cellZ [3, 4, 7, 10, 11, 12, 14, 15] (by decide) rfl
    cellZ_target]
  by_cases h : i < 8
  · interval_cases i <;> rfl
  · have h' : ¬ i < 7 + 1 := h
    simp only [h', dite_false]
    rw [List.getD_eq_default _ _ (by simp; omega)]

/-- The length-three starts: `A_3 = {0, 1, 2, 4}` on `cellF`. -/
theorem layerStarts_three_cellF : cellF.layerStarts 3 = {0, 1, 2, 4} := by
  have : cellF.layerStarts 3 = (range 8).filter fun i ↦ 3 ≤ [3, 4, 3, 2, 3, 2, 2, 1].getD i 0 := by
    unfold FlagPair.layerStarts
    exact Finset.filter_congr fun i _ ↦ by rw [cellF_disp]
  rw [this]
  decide

/-- The length-three starts: `A_3 = {0, 2, 3, 4}` on `cellZ`. -/
theorem layerStarts_three_cellZ : cellZ.layerStarts 3 = {0, 2, 3, 4} := by
  have : cellZ.layerStarts 3 = (range 8).filter fun i ↦ 3 ≤ [3, 2, 3, 4, 3, 2, 2, 1].getD i 0 := by
    unfold FlagPair.layerStarts
    exact Finset.filter_congr fun i _ ↦ by rw [cellZ_disp]
  rw [this]
  decide

/-- The length-two layer is `{0, …, 6}` on `cellF`.

**No consumer here:** states the length-two layer of the closing example of `sec:batches`; nothing
builds on it. -/
theorem layerStarts_two_cellF : cellF.layerStarts 2 = range 7 := by
  have : cellF.layerStarts 2 = (range 8).filter fun i ↦ 2 ≤ [3, 4, 3, 2, 3, 2, 2, 1].getD i 0 := by
    unfold FlagPair.layerStarts
    exact Finset.filter_congr fun i _ ↦ by rw [cellF_disp]
  rw [this]
  decide

/-- The length-two layer is `{0, …, 6}` on `cellZ`.

**No consumer here:** a companion form of `layerStarts_two_cellF` for `cellZ`. -/
theorem layerStarts_two_cellZ : cellZ.layerStarts 2 = range 7 := by
  have : cellZ.layerStarts 2 = (range 8).filter fun i ↦ 2 ≤ [3, 2, 3, 4, 3, 2, 2, 1].getD i 0 := by
    unfold FlagPair.layerStarts
    exact Finset.filter_congr fun i _ ↦ by rw [cellZ_disp]
  rw [this]
  decide

/-- The path on the `m` vertices `i, …, i + m - 1` of the graph on `A_j` with an edge `i — i + 1`
for each `i ∈ A_{j+1} = E`: its `m - 1` edges are present, and it is maximal. -/
def IsPathRun (E : Finset ℕ) (i m : ℕ) : Prop :=
  (∀ t < m - 1, i + t ∈ E) ∧ i + (m - 1) ∉ E ∧ (i = 0 ∨ i - 1 ∉ E)

instance (E : Finset ℕ) (i m : ℕ) : Decidable (IsPathRun E i m) := by
  unfold IsPathRun; infer_instance

/-- The unique four-vertex path of the length-two layer of `cellF` has starts `0, …, 3`.

**No consumer here:** states the four-vertex path of the closing example of `sec:batches`; nothing
builds on it. -/
theorem fourPath_cellF (i : ℕ) : IsPathRun (cellF.layerStarts 3) i 4 ↔ i = 0 := by
  rw [layerStarts_three_cellF]
  constructor
  · intro h
    have hi : i ∈ ({0, 1, 2, 4} : Finset ℕ) := by simpa using h.1 0 (by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> first | rfl | (exfalso; revert h; decide)
  · rintro rfl
    decide

/-- The unique four-vertex path of the length-two layer of `cellZ` has starts `2, …, 5`.

**No consumer here:** a companion form of `fourPath_cellF` for `cellZ`. -/
theorem fourPath_cellZ (i : ℕ) : IsPathRun (cellZ.layerStarts 3) i 4 ↔ i = 2 := by
  rw [layerStarts_three_cellZ]
  constructor
  · intro h
    have hi : i ∈ ({0, 2, 3, 4} : Finset ℕ) := by simpa using h.1 0 (by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> first | rfl | (exfalso; revert h; decide)
  · rintro rfl
    decide

end SkewParityWord.Example
