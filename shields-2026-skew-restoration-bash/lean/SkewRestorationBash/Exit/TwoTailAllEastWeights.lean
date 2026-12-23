/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.ZeroCapTwoWindows
import SkewRestorationBash.Exit.RowSetWords
import SkewRestorationBash.Exit.MateOmitsRow

/-!
# The weight of a true cap with one extra column

A true cap of the all-east mate has the full row list of its head and the proper columns of the
head together with one extra column \(u\).  Its flag weight (the sum of its row positions minus the
sum of its column positions) is the area of the head minus \(u\).

The paper (`rs:spanning-zero`): "Replacing column 0 by \(u\) subtracts exactly \(u\) from
determinant weight in its actual indexed square matrix."

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (rowSet colSet)
open SkewRibbonPeriod (betaX betaY)

/-- **The weight of a cap with one extra column.** -/
theorem zero_cap_weight {m w : ℕ} {D : Diagram} (U : BetaDiagram (m + 1)) (hU : U.Connected)
    (hUs : SkewCoframeRigidity.Coframe.span U = w) (hsp : span (betaRealize U hU) = w)
    (C : OneTailActualCap D w) (hsh : ZeroCapShape w m U C.rows C.cols) (u : ℕ)
    (hu : u ∈ C.cols.map Fin.valEmbedding)
    (hcol : colSet U = (C.cols.map Fin.valEmbedding).erase u) :
    oneTailFlagWeight C.rows C.cols = ((betaRealize U hU).card : ℤ) - u := by
  classical
  let I := OneTailClosedFlags.ofSpan (betaRealize U hU) (betaRealize_connected U hU) hsp
  have hI := I.weight_eq_area (betaRealize_connected U hU)
  have hmemX : ∀ i : Fin (w + 1), i ∈ I.rows ↔ i.val ∈ insert w (rowSet U) := by
    intro i
    simp only [I, OneTailClosedFlags.ofSpan, Finset.mem_filter, Finset.mem_univ, true_and]
    change (i.val : ℤ) ∈ betaX (betaRealize U hU) ↔ _
    rw [betaRealize_mem_betaX]
    have e : (∃ i', U.row i' - U.col (Fin.last m) = (i.val : ℤ)) ↔ (i.val : ℤ) ∈ Xpos U := by
      unfold Xpos; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rw [e]
    have := Xpos_mem_iff U i.val
    rw [hUs] at this
    exact this
  have hmemY : ∀ i : Fin (w + 1), i ∈ I.cols ↔ i.val = 0 ∨ i.val ∈ colSet U := by
    intro i
    simp only [I, OneTailClosedFlags.ofSpan, Finset.mem_filter, Finset.mem_univ, true_and]
    change (i.val : ℤ) ∈ betaY (betaRealize U hU) ↔ _
    rw [betaRealize_mem_betaY]
    have e : (∃ i', U.col i' - U.col (Fin.last m) = (i.val : ℤ)) ↔ (i.val : ℤ) ∈ Ypos U := by
      unfold Ypos; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rw [e]
    exact Ypos_mem_iff U i.val
  have key : ∀ (S : Finset (Fin (w + 1))) (i : Fin (w + 1)),
      i ∈ S ↔ i.val ∈ S.map Fin.valEmbedding := by
    intro S i
    constructor
    · intro h; exact Finset.mem_map_of_mem _ h
    · intro h
      obtain ⟨j, hj, e⟩ := Finset.mem_map.mp h
      have : j = i := Fin.ext e
      rwa [← this]
  have hrows : C.rows = I.rows := by
    ext i
    rw [key, hsh.1, hmemX]
  -- the columns
  have hS : ∑ i ∈ C.cols, (i.val : ℤ) = ∑ x ∈ C.cols.map Fin.valEmbedding, (x : ℤ) := by
    rw [Finset.sum_map]; rfl
  have hS' : ∑ x ∈ C.cols.map Fin.valEmbedding, (x : ℤ) = (u : ℤ) + ∑ x ∈ colSet U, (x : ℤ) := by
    rw [hcol, ← Finset.add_sum_erase _ _ hu]
  have hmapI : I.cols.map Fin.valEmbedding = insert 0 (colSet U) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, e⟩ := Finset.mem_map.mp hx
      have := (hmemY i).mp hi
      rw [Fin.valEmbedding_apply] at e
      rw [Finset.mem_insert]
      rcases this with h | h
      · exact Or.inl (e ▸ h)
      · exact Or.inr (e ▸ h)
    · intro hx
      rw [Finset.mem_insert] at hx
      rcases hx with h | h
      · exact Finset.mem_map.mpr ⟨0, (hmemY 0).mpr (Or.inl rfl), h.symm⟩
      · obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
        have hlt : x < w + 1 := by
          rw [← hj]
          have := SkewCoframeRigidity.Coframe.colPos_lt_span U j
          omega
        exact Finset.mem_map.mpr ⟨⟨x, hlt⟩, (hmemY ⟨x, hlt⟩).mpr (Or.inr h), rfl⟩
  have h0 : 0 ∉ colSet U := fun h => by have := colSet_pos U h; omega
  have hSI : ∑ i ∈ I.cols, (i.val : ℤ) = ∑ x ∈ colSet U, (x : ℤ) := by
    have : ∑ i ∈ I.cols, (i.val : ℤ) = ∑ x ∈ I.cols.map Fin.valEmbedding, (x : ℤ) := by
      rw [Finset.sum_map]; rfl
    rw [this, hmapI, Finset.sum_insert h0]
    simp
  unfold oneTailFlagWeight at hI ⊢
  rw [hrows, hS, hS', ← hI, hSI]
  ring

end SkewRestorationBash
