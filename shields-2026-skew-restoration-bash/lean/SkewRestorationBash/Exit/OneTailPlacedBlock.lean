/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.LeastCrossing

/-!
# A placed positive component has no inner cut

A placed positive component of a beta diagram with endpoints \(q<t\) has a square cut at
neither of the positions \(q+1,\dots,t\): the adjacent-row overlap of its connected reference
forbids it.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewCoframeRigidity SkewCoframeRigidity.Coframe SkewCofactorIndependence
open SkewAreaInduction

theorem placed_no_inner_cut {n q t L : ℕ} {D : BetaDiagram (n + 1)}
    (h : PlacedPositiveComponent D q t) (hqL : q < L) (hLt : L ≤ t) :
    ¬ HasSquareCutBefore (rowPos D) (colPos D) L := by
  classical
  intro hc
  obtain ⟨m, E, hEc, hEn, ht, -, -, e, er, ec⟩ := h
  have hr0 : E.row 0 = (span E : ℤ) := row_zero_eq E hEn
  -- the first flag lies beyond the cut
  have hcol0 : (L : ℤ) ≤ q + E.col 0 := by
    by_contra hlt
    have hr : (rowPos D (e 0).val : ℤ) = q + E.row 0 := er 0
    have hrow : ¬ rowPos D (e 0).val < L := by
      intro hh
      have : ((rowPos D (e 0).val : ℕ) : ℤ) < L := by exact_mod_cast hh
      omega
    apply hrow
    rw [hc]
    have hcc : (colPos D (e 0).val : ℤ) = q + E.col 0 := ec 0
    have : ((colPos D (e 0).val : ℕ) : ℤ) < L := by omega
    exact_mod_cast this
  let S := (Finset.univ : Finset (Fin (m + 1))).filter (fun i => (L : ℤ) ≤ q + E.col i)
  have hS : S.Nonempty := ⟨0, by simp [S, hcol0]⟩
  let i := S.max' hS
  have hi : (L : ℤ) ≤ q + E.col i := by
    have := Finset.max'_mem S hS
    simpa [S] using this
  by_cases hlast : i = Fin.last m
  · have h0 : E.col (Fin.last m) = 0 := hEn
    rw [hlast, h0] at hi
    omega
  · have him : i.val < m := by
      have := i.isLt
      have hne : i.val ≠ m := fun h => hlast (Fin.ext h)
      omega
    let j : Fin (m + 1) := ⟨i.val + 1, by omega⟩
    have hjS : j ∉ S := by
      intro hj
      have := Finset.le_max' S j hj
      have : j.val ≤ i.val := this
      simp [j] at this
    have hjc : ¬ (L : ℤ) ≤ q + E.col j := by simpa [S] using hjS
    have hconn := hEc.2 i (by omega)
    have hrow : (L : ℤ) ≤ q + E.row j := by
      have : E.col i ≤ E.row j := hconn
      omega
    have hrr : (rowPos D (e j).val : ℤ) = q + E.row j := er j
    have hcc : (colPos D (e j).val : ℤ) = q + E.col j := ec j
    have h1 : ¬ rowPos D (e j).val < L := by
      intro hh
      have : ((rowPos D (e j).val : ℕ) : ℤ) < L := by exact_mod_cast hh
      omega
    have h2 : ¬ colPos D (e j).val < L := fun hh => h1 ((hc _).2 hh)
    apply hjc
    have : (L : ℤ) ≤ ((colPos D (e j).val : ℕ) : ℤ) := by exact_mod_cast not_lt.mp h2
    omega

end SkewRestorationBash
