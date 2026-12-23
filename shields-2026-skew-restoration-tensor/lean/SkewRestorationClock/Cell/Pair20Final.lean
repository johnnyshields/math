/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/Pair20Final.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.Pair20Mate
import SkewRestorationClock.Cell.Pair20SrcW
import SkewRestorationClock.Cell.Pair20MateGram

/-!
# The border data of the positive read at the `N = 20` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`).

`pair_freeFirst_final` is `FreeFirstBorderDataAt` at the pair for the read `σ = 1`, with the
multiplier `W` of the proper board of the mate.  Proved at the pair: the equality of the Schur
functions, the occurrences, the child boards and their cuts and selections, `hcap`, the linear form
of `pairF`, `Hmate` against the head identifications of `E`, and every agreement of `W` through
degree `w`.  Supplied: the end heads `E` of the mate with `hEA1`, `hB1` (the initial head and
`B_1^+` are the heads of the proper board of the mate), `hEnd` (the terminal heads of `E` are the
blocks at `p` of the child board and of its turn), and the letter-freeness of the head matrices.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words Matrix PowerSeries MvPolynomial

/-- The multiplier `W = H U^+ U^-` of the proper board of the mate. -/
noncomputable abbrev pairW : LambdaField⟦X⟧ :=
  boardW (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries

theorem pairW_const : constantCoeff pairW ≠ 0 := by
  have hY := Prof.isPaddedInverse_properPaddedInverse pairMate
  have h0 := Prof.properPadded_zero_notMem pairMate
  have hY' := isPaddedInverse_antiT hY
  unfold pairW boardW
  refine constantCoeff_wOf (by rw [constantCoeff_jtSeries]; exact one_ne_zero) ?_ ?_
  · rw [Domino.constantCoeff_unitU hY h0]; exact one_ne_zero
  · rw [Domino.constantCoeff_unitU hY' (by
      intro h
      rw [mem_map_rev, Fin.rev_zero] at h
      exact Prof.properPadded_last_notMem pairMate h)]
    exact one_ne_zero

/-- The child boards of the source and of the mate are equal. -/
theorem pair_child_eq (O₁ : ProfileOcc pairSrc pairF 5) (O₂ : ProfileOcc pairMate pairF 5)
    {k k' : ℕ} (hk : k < O₁.r) (hk' : k' < O₂.r)
    {LY LY' : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY CY' IY' : Finset (Fin (5 + 1))}
    (h : IsChildBoard O₁.mate k LY CY IY) (h' : IsChildBoard O₂.mate k' LY' CY' IY') :
    LY = LY' := by
  obtain ⟨e1, e2⟩ := pairSrc_childSel O₁ hk h
  obtain ⟨e1', e2'⟩ := pairG_childSel O₂ hk' h'
  have h2 : IsPaddedInverse (mulMat 5 jtSeries) LY' CY IY := by
    rw [e1, e2, ← e1', ← e2']; exact h'.1
  exact h.1.unique h2

/-- **The border data of the positive read at the pair.** -/
theorem pair_freeFirst_final {S : ℕ+}
    (O₁ : ProfileOcc pairSrc pairF 5) (O₂ : ProfileOcc pairMate pairF 5)
    (hO₂ : ∃ i, i < O₂.r ∧ O₂.a (i + 1) = 6)
    (E : EndHeads LambdaField 2 pairW)
    (B1 : ℤˣ → Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField)
    (hB : ∀ i k, LetterFree S (B1 1 i k)) (hT : ∀ τ i k, LetterFree S (E.T τ i k))
    (hρ : ∀ j, LetterFree S (rhoRow 2 pairW j / rhoRow 2 pairW (Fin.last 2)))
    (hEA1 : E.A 1 = Operators.blk
      (projOp (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries) 0 0 (2 + 1))
    (hB1 : B1 1 = Operators.blk
      (projOp (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries) 3 3 (2 + 1))
    (hEnd : ∀ LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField,
      IsPaddedInverse (mulMat 5 jtSeries) LY ({⟨1, by omega⟩, ⟨3, by omega⟩} : Finset (Fin (5 + 1)))
        ({⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin (5 + 1))) →
      E.T 1 = Operators.blk (projOp 5 LY jtSeries) 3 3 (2 + 1) ∧
      E.T (-1) = Operators.blk (projOp 5 (antiT LY) jtSeries) 3 3 (2 + 1)) :
    FreeFirstBorderDataAt pairF S (O₂.mate.e 0) 3 E B1 1 := by
  obtain ⟨LYm, CYm, IYm, hm⟩ := pairG_childBoard_exists O₂ O₂.r_pos
  obtain ⟨LY0, CY0, IY0, h0⟩ := pairSrc_childBoard_exists
    (pair_basic pairSchur).2.2.1 O₁ O₁.r_pos
  have hL : LY0 = LYm := pair_child_eq O₁ O₂ O₁.r_pos O₂.r_pos h0 hm
  have hWm : ∀ i, i ≤ 2 → coeff i (boardW 5 LYm jtSeries) = coeff i pairW :=
    (pairG_window_heads O₂ O₂.r_pos hm).2
  refine pair_freeFirst_one pairSchur O₁ O₂ hO₂ pairW_const E B1 hB hT hρ
    (fun i hi => pairG_hWag i hi) hEA1 hB1
    (fun LY CY IY h i hi => (pairG_window_heads O₂ O₂.r_pos h).2 i hi)
    (fun LY CY IY h => ?_) (fun i hi => ?_)
  · obtain ⟨e1, e2⟩ := pairSrc_childSel O₁ O₁.r_pos h
    have hp := h.1
    rw [e1, e2] at hp
    obtain ⟨t1, t2⟩ := hEnd LY hp
    refine ⟨t1, t2, fun i hi => ?_⟩
    rw [pair_child_eq O₁ O₂ O₁.r_pos O₂.r_pos h hm]
    exact hWm i hi
  · have := (pairSrc_window_heads O₁ O₁.r_pos h0).2 i hi
    rw [← this, hL]
    exact hWm i hi

end SkewRestorationClock.Cell
