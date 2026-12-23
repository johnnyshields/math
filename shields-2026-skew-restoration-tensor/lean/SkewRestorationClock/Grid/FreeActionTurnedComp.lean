/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionTurnedComp.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.CompStartGen
import SkewRestorationClock.Grid.FreeActionComponentFlags
import SkewRestorationClock.Cell.CompDataGeneral

/-!
# The turned head at the end of a large component of any span has native positive rows

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, second sentence: "the covered principal `P`-block has native positive rows") and
`lem:cell-blocks` (`eq:cell-blocks`, first head) for a component of span `y - g = l p + w`.

`headDev_turned_of_comp`: a positive component `[g, y]` of the proper flags of `P` with `g + p ≤ y`,
the window flags of the first and last windows and the turned cuts at `w + 1` and `p`, gives
`headDev (antiT L) p w a = 0` for `a p = span - y` (the turned read starts a large interval at
`span - y`; `start_rows_initial_gen`).  `lem_free_action_native_of_end` removes the one-cell
hypothesis of `lem_free_action_native_of_oneCell`: the mirror head is the end head of a large
component of any span.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell SkewRestorationClock.Compensation SkewRestorationClock.Domino
  PowerSeries Matrix

theorem headDev_turned_of_comp {n p w a g y : ℕ} (P : Profile n) (hgy : g < y)
    (hy : y ≤ Prof.span P) (hpc : IsPosComp (profRows P, profCols P) g y)
    (hS : g + p ≤ y) (hwp : w < p) (ha : a * p = Prof.span P - y)
    (cwT : IsCut (antiT (Prof.properPaddedInverse P)) (w + 1))
    (cpT : IsCut (antiT (Prof.properPaddedInverse P)) p)
    (hC : ∀ c, 1 ≤ c → c < p → (c ∈ profCols P ↔ g + c ∈ profCols P))
    (hI : ∀ c, c < p → (c ∈ profRows P ↔ g + c ∈ profRows P))
    (hCT : ∀ c, 1 ≤ c → c < p → (Prof.span P - c ∈ profRows P ↔ y - c ∈ profRows P))
    (hIT : ∀ c, c < p → (Prof.span P - c ∈ profCols P ↔ y - c ∈ profCols P)) :
    Cell.headDev (antiT (Prof.properPaddedInverse P)) p w a = 0 := by
  have hcomp := compData_of_posComp P hgy hy hpc (cuts_of_posComp P hgy hy hpc).1
    (cuts_of_posComp P hgy hy hpc).2
  have posC : ∀ c, c ≤ Prof.span P →
      (c ∈ posSet (Finset.univ.image (Prof.properCol P)) ↔ c ∈ profCols P) :=
    fun c hc => Cell.mem_posSet_properCol P hc
  have posI : ∀ c, c ≤ Prof.span P →
      (c ∈ posSet (Finset.univ.image (Prof.properRow P)) ↔ c ∈ profRows P) :=
    fun c hc => Cell.mem_posSet_properRow P hc
  have hrev : ((⟨y, by omega⟩ : Fin (Prof.span P + 1)).rev : ℕ) = Prof.span P - y := by
    simp only [Fin.val_rev]; omega
  have hR := compData_rev hcomp
  have hCt : ∀ c, 1 ≤ c → c < p → (c ∈ posSet ((Finset.univ.image (Prof.properRow P)).map
        Fin.revPerm.toEmbedding) ↔
      (((⟨y, by omega⟩ : Fin (Prof.span P + 1)).rev : Fin _) : ℕ) + c ∈
        posSet ((Finset.univ.image (Prof.properRow P)).map Fin.revPerm.toEmbedding)) :=
    fun c h1 h2 => by
    rw [hrev, mem_posSet_map_rev (by omega), mem_posSet_map_rev (by omega),
      show Prof.span P - (Prof.span P - y + c) = y - c by omega]
    exact (posI _ (by omega)).trans ((hCT c h1 h2).trans (posI _ (by omega)).symm)
  have hIt : ∀ c, c < p → (c ∈ posSet ((Finset.univ.image (Prof.properCol P)).map
        Fin.revPerm.toEmbedding) ↔
      (((⟨y, by omega⟩ : Fin (Prof.span P + 1)).rev : Fin _) : ℕ) + c ∈
        posSet ((Finset.univ.image (Prof.properCol P)).map Fin.revPerm.toEmbedding)) :=
    fun c h2 => by
    rw [hrev, mem_posSet_map_rev (by omega), mem_posSet_map_rev (by omega),
      show Prof.span P - (Prof.span P - y + c) = y - c by omega]
    exact (posC _ (by omega)).trans ((hIT c h2).trans (posC _ (by omega)).symm)
  have h0C' : (0 : Fin (Prof.span P + 1)) ∉ (Finset.univ.image (Prof.properRow P)).map
      Fin.revPerm.toEmbedding := by
    have := Prof.properPadded_last_notMem P
    intro h
    obtain ⟨z, hz, hz0⟩ := Finset.mem_map.mp h
    have : z = Fin.last _ := by
      have := congrArg Fin.rev hz0
      simpa using this
    exact Prof.properPadded_last_notMem P (this ▸ hz)
  have hagree := compU_turn_low_eq hcomp (S := y - g) (p := p) (by show y = g + (y - g); omega)
    (by omega) (by omega) cpT
    (by rw [Fin.rev_zero]; exact Prof.properPadded_last_notMem P)
    (fun c h1 hc => by
      show Prof.span P - c ∈ posSet (Finset.univ.image (Prof.properRow P)) ↔
        y - c ∈ posSet (Finset.univ.image (Prof.properRow P))
      rw [Cell.mem_posSet_properRow P (by omega), Cell.mem_posSet_properRow P (by omega)]
      exact hCT c h1 hc)
    (fun c hc => by
      show Prof.span P - c ∈ posSet (Finset.univ.image (Prof.properCol P)) ↔
        y - c ∈ posSet (Finset.univ.image (Prof.properCol P))
      rw [Cell.mem_posSet_properCol P (by omega), Cell.mem_posSet_properCol P (by omega)]
      exact hIT c hc)
  have hcA := isCut_compInv_of_board_gen hR (p := p) (w := w) (d := w + 1)
    (by simp only [Fin.val_rev]; omega) (by omega) (by omega) h0C' cwT hCt hIt
  have hgc := (cuts_of_posComp P hgy hy hpc).1
  have hrows := start_rows_initial_gen hR h0C' hwp (by simp only [Fin.val_rev]; omega)
    (fun k hk => hagree k hk) hcA cwT hCt hIt (by simp only [Fin.val_rev]; omega)
  rw [headDev_zero_iff_rows]
  intro i hi k
  have := hrows i hi k
  rw [hrev] at this
  rw [ha]
  simp only [Matrix.sub_apply, this, sub_self]

end SkewRestorationClock.Grid
