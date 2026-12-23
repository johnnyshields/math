/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/CompInvBoard.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.InteriorRows
import SkewRestorationClock.Cell.CrossB20
import SkewRestorationClock.Cell.CellStartOfComp
import SkewRestorationClock.Cell.TwoStartsFixed

/-!
# The proper inverse of a component is the proper board of its profile

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`: "border the proper cell inverse") and «Whole components and the two end windows»
(`lem:windows`).

`blk_compInv_eq`: for a positive component `[g, y]` of the proper flags of `P`, the window of
`compInv (properPaddedInverse P) g y` at `[g, y]` is the proper padded inverse of the profile
`compProfile` of the component.  Both are padded inverses of the same Toeplitz square with the same
selected columns and rows: the flags of the profile are those of `P` on `[g, y]` with the column `0`
and the row `y` removed (`compProfile_flags_iff`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Cell SkewRestorationClock.Ribbon
  SkewRestorationClock.Words Matrix PowerSeries Finset

theorem blk_compInv_eq {n : ℕ} (P : Profile n) {g y : ℕ} (hgy : g < y) (hy : y ≤ Prof.span P)
    (hpc : IsPosComp (profRows P, profCols P) g y) :
    Operators.blk (compInv (Prof.properPaddedInverse P) (⟨g, by omega⟩ : Fin (Prof.span P + 1))
        (⟨y, by omega⟩ : Fin (Prof.span P + 1))) g g (Prof.span (compProfile hpc) + 1) =
      Prof.properPaddedInverse (compProfile hpc) := by
  have hsY : Prof.span (compProfile hpc) = y - g := span_compProfile (h := hpc)
  have hcut := cuts_of_posComp P hgy hy hpc
  have hcomp := compData_of_posComp P hgy hy hpc hcut.1 hcut.2
  set G : Fin (Prof.span P + 1) := ⟨g, by omega⟩ with hG
  set Y' : Fin (Prof.span P + 1) := ⟨y, by omega⟩ with hY'
  set S := Prof.span (compProfile hpc) with hS
  have hyS : (Y' : ℕ) = (G : ℕ) + S := by simp only [hG, hY']; omega
  have hh' : IsPaddedInverse (mulMat (Prof.span P) (jtSeries : LambdaField⟦X⟧)) (compInv
      (Prof.properPaddedInverse P) G Y')
      (((Finset.univ.image (Prof.properCol P)) ∩ Icc G Y').erase G)
      (((Finset.univ.image (Prof.properRow P)) ∩ Icc G Y').erase Y') := by
    rw [← toep_eq_mulMat_gen]; exact hcomp.compInv_isPaddedInverse
  have hw : (G : ℕ) + (S + 1) ≤ Prof.span P + 1 := by simp only [hG]; omega
  have hpad := isPaddedInverse_blk hh' hw (compInv_isCut_left _ G Y')
    (by have := compInv_isCut_right (Prof.properPaddedInverse P) G Y'
        rwa [show (G : ℕ) + (S + 1) = (Y' : ℕ) + 1 by omega])
  have hY := Prof.isPaddedInverse_properPaddedInverse (compProfile hpc)
  obtain ⟨hR, hC⟩ := compProfile_flags_iff P hpc
  have colP : ∀ k : Fin (Prof.span P + 1), k ∈ Finset.univ.image (Prof.properCol P) ↔
      (k : ℕ) ∈ profCols P := fun k =>
    (mem_posSet_iff k.2).symm.trans (mem_posSet_properCol P (k : ℕ))
  have rowP : ∀ k : Fin (Prof.span P + 1), k ∈ Finset.univ.image (Prof.properRow P) ↔
      (k : ℕ) ∈ profRows P := fun k =>
    (mem_posSet_iff k.2).symm.trans (mem_posSet_properRow P (k : ℕ))
  have colY : ∀ k : Fin (S + 1), k ∈ Finset.univ.image (Prof.properCol (compProfile hpc)) ↔
      (k : ℕ) ∈ profCols (compProfile hpc) := fun k =>
    (mem_posSet_iff k.2).symm.trans (mem_posSet_properCol (compProfile hpc) (k : ℕ))
  have rowY : ∀ k : Fin (S + 1), k ∈ Finset.univ.image (Prof.properRow (compProfile hpc)) ↔
      (k : ℕ) ∈ profRows (compProfile hpc) := fun k =>
    (mem_posSet_iff k.2).symm.trans (mem_posSet_properRow (compProfile hpc) (k : ℕ))
  have hset1 : (Finset.univ.filter fun j : Fin (S + 1) =>
      winEmb (G : ℕ) S hw j ∈ ((Finset.univ.image (Prof.properCol P)) ∩ Icc G Y').erase G) =
      Finset.univ.image (Prof.properCol (compProfile hpc)) := by
    ext x
    have hx := x.2
    rw [colY x]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_inter,
      Finset.mem_Icc, winEmb, ne_eq, Fin.ext_iff, Fin.le_def, hG, hY']
    rw [colP]
    by_cases hxS : (x : ℕ) = S
    · have h1 : ¬ ((x : ℕ) ∈ profCols (compProfile hpc)) := fun h => by
        have := cols_lt_span (P := compProfile hpc) h; omega
      have h2 : g + (x : ℕ) = y := by omega
      have h3 : ¬ (g + (x : ℕ) ∈ profCols P) := by rw [h2]; exact (posComp_b hpc).2
      simp only [h1, h3, false_iff]
      tauto
    · have := (hC x (by omega))
      rw [this]
      constructor
      · rintro ⟨h1, h2, -, -⟩; exact ⟨fun h => h1 (by omega), h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2, by omega, by omega⟩
  have hset2 : (Finset.univ.filter fun j : Fin (S + 1) =>
      winEmb (G : ℕ) S hw j ∈ ((Finset.univ.image (Prof.properRow P)) ∩ Icc G Y').erase Y') =
      Finset.univ.image (Prof.properRow (compProfile hpc)) := by
    ext x
    have hx := x.2
    rw [rowY x]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_inter,
      Finset.mem_Icc, winEmb, ne_eq, Fin.ext_iff, Fin.le_def, hG, hY']
    rw [rowP]
    by_cases hxS : (x : ℕ) = S
    · have h1 : ¬ ((x : ℕ) ∈ profRows (compProfile hpc)) := fun h => by
        have := rows_lt_span (P := compProfile hpc) h; omega
      constructor
      · rintro ⟨hne, -, -, -⟩
        exact absurd (by omega) hne
      · intro h; exact absurd h h1
    · have := (hR x (by omega))
      rw [this]
      constructor
      · rintro ⟨-, h2, -, -⟩; exact h2
      · intro h2; exact ⟨by omega, h2, by omega, by omega⟩
  rw [hset1, hset2] at hpad
  exact hpad.unique hY

end SkewRestorationClock.Grid
