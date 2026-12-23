/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Alternative.ExtensionEx
import SkewRibbonPeriod.Alternative.Mix10Sets
import SkewRibbonPeriod.Coincident.Clock.SpliceUnits

/-!
# The Hall observer of a parent as a column-extension contraction

Formalizes `shields-2026-skew-ribbon-period.tex`, section "An alternative geometric realization of
the scalar" (`app:alternative`, `prop:alternative-scalar`, mixed state `10`, and
`lem:column-extension`): "the whole Hall scalar is exactly the contraction in
`eq:extension-inclusion`".

`splice_hall_ext` is the Hall version of `splice_contact_dir`.  For the parent labels `rowsH`,
`colsH` with top `N` and bottom `0`, the Hall observer of the parent (`hall_wSum_eq_zero`) is the
pairing of the restricted coframes (`hallSum_eq_pairing`).  The right restricted coframe, normalized
at global column `0` (`Rh 0 = 1`), annihilates every row of the first window `Ê` and lives on its
columns plus the deleted column `v`; the left restricted coframe, normalized at global row
`m = N - s` (`Lh N = 1`), is the column-`t` contact vector of the last window `F̂`.  Hence a vanishing Hall
observer gives `Z_F̂ ⊆ Z_Ê` under the extension domain `Z_F̂ ∖ Z_Ê ⊂ (t, v)`.  No division by a
coframe entry occurs, so no further board has to be nonvanishing.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset Contacts Response HahnSeries

section Splice

variable {X Y ZE ZF rowsH colsH : Finset ℤ} {N : ℤ} {s : ℕ} {t v : ℤ}

/-- **The Hall observer of a parent is a column-extension contraction of its two windows.**  The
first window has rows `X ∪ Z_E = rowsE10 rowsH (N - s)` and columns `Y ∪ Z_E`, with the column `v`
deleted from `colsE colsH (N - s)`; the last window is `rowsF`, `colsFg` with contact column `t`.
Under the extension domain, a vanishing Hall zero of the normalized function gives
`Z_F ⊆ Z_E`. -/
theorem splice_hall_ext (HH : Heights rowsH colsH N) (hN : N ∈ rowsH) (h0 : 0 ∈ colsH)
    (hs : 1 ≤ s) (hsN : (s : ℤ) < N) (hc : (colsH.erase 0).card = (rowsH.erase N).card)
    (S : ExtStanding X Y ZE ZF (N - s) t v) (hdom : ∀ z ∈ ZF \ ZE, t < z ∧ z < v)
    (hEr : X ∪ ZE = Alt.rowsE10 rowsH (N - s)) (hEc : insert v (Y ∪ ZE) = colsE colsH (N - s))
    (hFr : X ∪ ZF = rowsF rowsH s) (hFc : Y ∪ ZF = colsFg colsH s t)
    (hDz : fracDer (Response.hallDer s)
      (srcF (desc (rowsH.erase N) rfl) (desc (colsH.erase 0) hc) N) = 0) :
    ZF ⊆ ZE := by
  classical
  have hrowsH : ∀ x ∈ rowsH, x ≤ N := fun x hx => (HH.X_sub x hx).2
  have hcolsH : ∀ y ∈ colsH, 0 ≤ y := fun y hy => (HH.Y_sub y hy).1
  have fH := heights_proper_feas HH hN h0
  obtain ⟨hr, hneg, hExnz, H⟩ := column_extension_ex S hdom {(rowsH.erase N, colsH.erase 0)}
    (by intro q hq; rw [mem_singleton] at hq; rw [hq]; exact fH)
  have dH : (lMat (desc (rowsH.erase N) rfl) (desc (colsH.erase 0) hc) (hSeries hr)).det ≠ 0 :=
    properDet_ne_zero hr hc (hExnz (rowsH.erase N, colsH.erase 0) (mem_singleton_self _))
  have hmN : N - (s : ℤ) + s = N := by ring
  have hm0 : 0 ≤ N - (s : ℤ) := by omega
  refine (H (restR (Rh hr hc) (N - s)) (restL (Lh hr hc) s) ?_ ?_ ?_ ?_ ?_ ?_).mp ?_
  · intro j hj
    rw [hEc] at hj
    exact restR_supp hr h0 hc hj
  · intro i hi
    rw [hEc]
    refine restR_row_g hr hneg h0 hs hc dH (r := N - s + 1) ?_ ?_ hsN
    · rw [hEr, Alt.rowsE10] at hi
      exact mem_insert_of_mem hi
    · rw [hEr, Alt.mem_rowsE10] at hi
      omega
  · simp only [restR, if_pos hm0]
    exact coframeR_zero (I := desc (rowsH.erase N) rfl) (C := desc (colsH.erase 0) hc)
      (hSeries hr)
  · intro i hi
    rw [hFr] at hi
    exact restL_supp hr hN hc hi
  · intro j hj hjt
    rw [hFr]
    rw [hFc] at hj
    exact restL_col_g hr hneg hN hs hc dH hj hjt
  · simp only [restL, if_pos hm0, hmN]
    exact coframeL_N (I := desc (rowsH.erase N) rfl) (C := desc (colsH.erase 0) hc)
      (hSeries hr)
  · have hRU : rowsF rowsH s ⊆ (X ∪ ZE) ∪ (X ∪ ZF) := by
      rw [← hFr]; exact subset_union_right
    have hCU : colsE colsH (N - s) ⊆ insert v ((Y ∪ ZE) ∪ (Y ∪ ZF)) := by
      rw [← hEc]
      exact insert_subset_insert _ subset_union_left
    have hw : wSum (desc (rowsH.erase N) rfl) (desc (colsH.erase 0) hc) N (hSeries hr)
        (fun z => hSeries hr (z - s)) = 0 :=
      hall_wSum_eq_zero (desc (rowsH.erase N) rfl) (desc (colsH.erase 0) hc) N hneg hs hDz dH
    rw [hallSum_eq_pairing hr hneg hN h0 hrowsH hcolsH hc hRU hCU] at hw
    exact hw

end Splice

end SkewRibbonPeriod
