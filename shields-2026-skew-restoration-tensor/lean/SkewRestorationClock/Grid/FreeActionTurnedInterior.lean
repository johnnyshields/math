/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionTurnedInterior.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.CompStartGen
import SkewRestorationClock.Grid.FreeActionComponentFlags
import SkewRestorationClock.Grid.InteriorRows
import SkewRestorationClock.Cell.CompDataGeneral

/-!
# The turned head interior to a large component, from the three inputs

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, second sentence: "both triangular multipliers for `P` use the same already extended
ratio") and `lem:strip`.

`headDev_turned_interior_of_inputs`: a positive component `[g, y]` of the proper flags of `P` with
`g + p ≤ y`, the window flags and the turned cuts, and a head `a` of the turned board with
`a p = (span - y) + k p`, `k p + w ≤ y - g`, interior to the reflected component.  If `U_A / U` of the
reflected component is gridded below `k p + w + 1` (`hG`) and the component's own projection has no
later input on its positive rows (`hNL`, `hlow`) and the same positive rows at the heads
`(span - y) + k p` and `span - y` (`hY`), then `headDev (antiT L) p w a = 0` (`interior_rows_of_inputs`).
The four hypotheses are stated on the actual turned board; none is proved here.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

set_option maxHeartbeats 1600000

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell SkewRestorationClock.Compensation SkewRestorationClock.Domino
  PowerSeries Matrix

theorem headDev_turned_interior_of_inputs {n p w a g y k : ℕ} (P : Profile n) (hgy : g < y)
    (hy : y ≤ Prof.span P) (hpc : IsPosComp (profRows P, profCols P) g y)
    (hS : g + p ≤ y) (hwp : w < p)
    (cwT : IsCut (antiT (Prof.properPaddedInverse P)) (w + 1))
    (cpT : IsCut (antiT (Prof.properPaddedInverse P)) p)
    (hC : ∀ c, 1 ≤ c → c < p → (c ∈ profCols P ↔ g + c ∈ profCols P))
    (hI : ∀ c, c < p → (c ∈ profRows P ↔ g + c ∈ profRows P))
    (hCT : ∀ c, 1 ≤ c → c < p → (Prof.span P - c ∈ profRows P ↔ y - c ∈ profRows P))
    (hIT : ∀ c, c < p → (Prof.span P - c ∈ profCols P ↔ y - c ∈ profCols P))
    (hk : a * p = (Prof.span P - y) + k * p)
    (hG : GriddedBelow p (k * p + w + 1)
      (compU jtSeries (antiT (Prof.properPaddedInverse P)) (⟨y, by omega⟩ : Fin (Prof.span P + 1)).rev
          (⟨g, by omega⟩ : Fin (Prof.span P + 1)).rev *
        (uSer jtSeries (antiT (Prof.properPaddedInverse P)))⁻¹))
    (hlow : ∀ a' b : ℕ, a' < Prof.span P - y → Prof.span P - y ≤ b →
      Operators.ext (childProj (antiT (Prof.properPaddedInverse P)) (⟨y, by omega⟩ : Fin (Prof.span P + 1)).rev
        (⟨g, by omega⟩ : Fin (Prof.span P + 1)).rev) a' b = 0)
    (hNL : ∀ k' ≤ k, ∀ i : ℕ, 1 ≤ i → i ≤ w → ∀ l : ℕ, Prof.span P - y + k' * p + w + 1 ≤ l →
      Operators.ext (childProj (antiT (Prof.properPaddedInverse P)) (⟨y, by omega⟩ : Fin (Prof.span P + 1)).rev
        (⟨g, by omega⟩ : Fin (Prof.span P + 1)).rev) (Prof.span P - y + k' * p + i) l = 0)
    (hY : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j : Fin (w + 1),
      Operators.blk (childProj (antiT (Prof.properPaddedInverse P)) (⟨y, by omega⟩ : Fin (Prof.span P + 1)).rev
        (⟨g, by omega⟩ : Fin (Prof.span P + 1)).rev) (Prof.span P - y + k * p) (Prof.span P - y + k * p) (w + 1) i j =
      Operators.blk (childProj (antiT (Prof.properPaddedInverse P)) (⟨y, by omega⟩ : Fin (Prof.span P + 1)).rev
        (⟨g, by omega⟩ : Fin (Prof.span P + 1)).rev) (Prof.span P - y) (Prof.span P - y) (w + 1) i j)
    (hkw : k * p + w ≤ y - g) :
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
  have hrevy' : ((⟨y, by omega⟩ : Fin (Prof.span P + 1)).rev : ℕ) = Prof.span P - y := by
    simp only [Fin.val_rev]; omega
  have hrows := interior_rows_of_inputs hR h0C' (by omega) hwp (by simp only [Fin.val_rev]; omega)
    (by simp only [Fin.val_rev]; omega) (by simp only [Fin.val_rev]; omega) hG (fun a' b h1 h2 => hlow a' b (by rw [← hrevy']; exact h1) (by rw [← hrevy']; exact h2))
    (fun k' hk' i0 h1 h2 l hl => by rw [hrevy']; exact hNL k' hk' i0 h1 h2 l (by rw [← hrevy']; exact hl))
    (fun i0 hi0 j0 => by rw [hrevy']; exact hY i0 hi0 j0) hcA cwT
    hCt hIt
  rw [headDev_zero_iff_rows]
  intro i hi k2
  have := hrows i hi k2
  rw [hrev] at this
  rw [hk]
  simp only [Matrix.sub_apply, this, sub_self]

end SkewRestorationClock.Grid
