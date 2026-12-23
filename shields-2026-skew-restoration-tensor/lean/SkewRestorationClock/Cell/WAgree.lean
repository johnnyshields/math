/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/WAgree.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.MateFirst
import SkewRestorationClock.Windows.BordersWinUAgree

/-!
# The series `W` of a board from the selections of its two end windows

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:windows`, `lem:cell-blocks`).

`unitU_prefix_eq_of_sel`: the forward gauge of a padded inverse with the cut at `w + 1` agrees
through degree `w` with that of any other such board whose selection agrees at the positions `≤ w`.
`boardW_prefix_eq_of_sel`: the series `W = H U^+ U^-` of two boards agree through degree `w` when
both the boards and their turns have the cut at `w + 1` and the low selections agree for the two
readings.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Strip
  Matrix PowerSeries

theorem unitU_prefix_eq_of_sel {m s w : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hY : IsPaddedInverse (mulMat s jtSeries) LY CY IY) (h0Y : (0 : Fin (s + 1)) ∉ CY)
    (hw₁ : 0 + (w + 1) ≤ m + 1) (hw₂ : 0 + (w + 1) ≤ s + 1)
    (c : IsCut L (0 + (w + 1))) (cY : IsCut LY (0 + (w + 1)))
    (hlowC : ∀ c < w + 1, c ∈ posSet C ↔ c ∈ posSet CY)
    (hlowI : ∀ ρ < w + 1, ρ ∈ posSet I ↔ ρ ∈ posSet IY) :
    ∀ n, n ≤ w → coeff n (unitU m L jtSeries) = coeff n (unitU s LY jtSeries) := by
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
  intro n hn
  rw [g1 n hn, g2 n hn, hb]

/-- **The series `W` of two boards agree through degree `w`.** -/
theorem boardW_prefix_eq_of_sel {m s w : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hl : Fin.last m ∉ I)
    (hY : IsPaddedInverse (mulMat s jtSeries) LY CY IY) (h0Y : (0 : Fin (s + 1)) ∉ CY)
    (hlY : Fin.last s ∉ IY)
    (hw₁ : 0 + (w + 1) ≤ m + 1) (hw₂ : 0 + (w + 1) ≤ s + 1)
    (c : IsCut L (0 + (w + 1))) (cY : IsCut LY (0 + (w + 1)))
    (ct : IsCut (antiT L) (0 + (w + 1))) (ctY : IsCut (antiT LY) (0 + (w + 1)))
    (hlowC : ∀ c < w + 1, c ∈ posSet C ↔ c ∈ posSet CY)
    (hlowI : ∀ ρ < w + 1, ρ ∈ posSet I ↔ ρ ∈ posSet IY)
    (hlowC' : ∀ c < w + 1, c ∈ posSet (I.map Fin.revPerm.toEmbedding) ↔
      c ∈ posSet (IY.map Fin.revPerm.toEmbedding))
    (hlowI' : ∀ ρ < w + 1, ρ ∈ posSet (C.map Fin.revPerm.toEmbedding) ↔
      ρ ∈ posSet (CY.map Fin.revPerm.toEmbedding)) :
    ∀ i, i ≤ w → coeff i (boardW m L jtSeries) = coeff i (boardW s LY jtSeries) := by
  have hL' := isPaddedInverse_antiT hL
  have hY' := isPaddedInverse_antiT hY
  have h0t : (0 : Fin (m + 1)) ∉ I.map Fin.revPerm.toEmbedding := by
    intro h; rw [mem_map_rev, Fin.rev_zero] at h; exact hl h
  have h0tY : (0 : Fin (s + 1)) ∉ IY.map Fin.revPerm.toEmbedding := by
    intro h; rw [mem_map_rev, Fin.rev_zero] at h; exact hlY h
  have g1 := unitU_prefix_eq_of_sel hL h0 hY h0Y hw₁ hw₂ c cY hlowC hlowI
  have g2 := unitU_prefix_eq_of_sel hL' h0t hY' h0tY hw₁ hw₂ ct ctY hlowC' hlowI'
  intro i hi
  unfold boardW wOf
  exact coeff_mul_congr (B := w + 1) (fun _ _ => rfl)
    (fun k hk => coeff_mul_congr (B := w + 1) (fun j hj => g1 j (by omega))
      (fun j hj => g2 j (by omega)) hk) (by omega)

end SkewRestorationClock.Cell
