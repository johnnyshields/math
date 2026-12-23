/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/MateFirst.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.MateHeads
import SkewRestorationClock.Strip.WordsWindows

/-!
# The initial head of a board from the selection of its first window

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`).

`initial_head_eq_of_sel`: two padded inverses with the cut at `w + 1` whose selections agree at the
positions `≤ w` have equal initial head blocks.  The blocks of the boards are the padded inverses
of the common window selection (`isPaddedInverse_blk`), so they agree; the gauges agree below
`w + 1` (`unitU_gauge_prefix`); the heads are then equal (`initial_head_eq_of_window`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Strip
  Matrix PowerSeries

/-- Low selections that agree at the positions `≤ w` give equal window selections at `0`. -/
theorem winSel_zero_eq {m s w : ℕ} (hw₁ : 0 + (w + 1) ≤ m + 1) (hw₂ : 0 + (w + 1) ≤ s + 1)
    {C : Finset (Fin (m + 1))} {D : Finset (Fin (s + 1))}
    (h : ∀ c < w + 1, c ∈ posSet C ↔ c ∈ posSet D) :
    winSel 0 w hw₁ C = winSel 0 w hw₂ D := by
  ext j
  have a1 := mem_posSet_winSel_zero hw₁ C j.2
  have a2 := mem_posSet_winSel_zero hw₂ D j.2
  have mem : ∀ S : Finset (Fin (w + 1)), j ∈ S ↔ (j : ℕ) ∈ posSet S := fun S =>
    ⟨fun hj => ⟨j.2, hj⟩, fun ⟨_, hj⟩ => hj⟩
  rw [mem, mem, a1, a2]
  exact h j j.2

/-- **The initial heads of two boards with the same low selections agree.** -/
theorem initial_head_eq_of_sel {m s w : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hY : IsPaddedInverse (mulMat s jtSeries) LY CY IY) (h0Y : (0 : Fin (s + 1)) ∉ CY)
    (hw₁ : 0 + (w + 1) ≤ m + 1) (hw₂ : 0 + (w + 1) ≤ s + 1)
    (c : IsCut L (0 + (w + 1))) (cY : IsCut LY (0 + (w + 1)))
    (hlowC : ∀ c < w + 1, c ∈ posSet C ↔ c ∈ posSet CY)
    (hlowI : ∀ ρ < w + 1, ρ ∈ posSet I ↔ ρ ∈ posSet IY) :
    Operators.blk (projOp m L jtSeries) 0 0 (w + 1) =
      Operators.blk (projOp s LY jtSeries) 0 0 (w + 1) := by
  have hA1 := isPaddedInverse_blk hL hw₁ (isCut_zero' L) c
  have hA2 := isPaddedInverse_blk hY hw₂ (isCut_zero' LY) cY
  have hC := winSel_zero_eq hw₁ hw₂ hlowC
  have hI := winSel_zero_eq hw₁ hw₂ hlowI
  have hb : Operators.blk L 0 0 (w + 1) = Operators.blk LY 0 0 (w + 1) := by
    have h2' : IsPaddedInverse (mulMat w jtSeries) (Operators.blk LY 0 0 (w + 1))
        (winSel 0 w hw₁ C) (winSel 0 w hw₁ I) := by
      rw [hC, hI]; exact hA2
    exact hA1.unique h2'
  have h0A : (0 : Fin (w + 1)) ∉ winSel 0 w hw₁ C := zero_notMem_winSel_zero hw₁ h0
  have g1 := unitU_gauge_prefix hL hA1 h0 h0A (by omega)
    (fun c hc => (mem_posSet_winSel_zero hw₁ C hc).symm)
    (fun c hc => (mem_posSet_winSel_zero hw₁ I hc).symm)
  have g2 := unitU_gauge_prefix hY hA2 h0Y (zero_notMem_winSel_zero hw₂ h0Y) (by omega)
    (fun c hc => (mem_posSet_winSel_zero hw₂ CY hc).symm)
    (fun c hc => (mem_posSet_winSel_zero hw₂ IY hc).symm)
  have hU : ∀ n, n ≤ w → coeff n (unitU m L jtSeries) = coeff n (unitU s LY jtSeries) := by
    intro n hn
    rw [g1 n hn, g2 n hn, hb]
  have hU0 : constantCoeff (unitU m L jtSeries) ≠ 0 := by
    rw [Domino.constantCoeff_unitU hL h0]; exact one_ne_zero
  have hV0 : constantCoeff (unitU s LY jtSeries) ≠ 0 := by
    rw [Domino.constantCoeff_unitU hY h0Y]; exact one_ne_zero
  exact initial_head_eq_of_window L LY (by omega) (by omega) hb c cY hU hU0 hV0

end SkewRestorationClock.Cell
