/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/B20RotMate.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.B20RotFree
import SkewRestorationClock.Cell.B20RotMateGram
import SkewRestorationClock.Cell.MateFirst

/-!
# The mate side of the half-turn of the `N = 20` pair, read `σ = +1`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`, the read `σ = -1` of the pair `(b20Partner, b20Mate)`).

`b20R_hmate_one`: the head sum of the first mate border is `B_1^+` plus `E.T (-1)` on `R_0`, with
the identifications of the mate (`hEA1`, `hB1`, `hgramM`) as named inputs.  `b20R_child_eq`: the
child boards of the source and of the mate are equal.  `b20R_freeFirst_final`: the border data of
the positive read of the half-turn pair with the end heads `E` supplied.


It witnesses the mate side of the border data of the read `σ = -1`. The conclusion of the first-head
argument at `b20Mate` is `b20Mate_firstHeadBetween_direct` (`N20bFirstDirect`), by computation; the
hypotheses of the consumers are what an instance tests.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words Matrix PowerSeries MvPolynomial

/-- **`Hmate` at the pair, read `σ = 1`**: the head sum of the first mate border is `B_1^+` plus
`E.T (-1)` on `R_0`.  `hEA1`: the initial head of `E` is the initial head of the proper board;
`hB1`: `B_1^+` is the head of the proper board at `p`; `hgramM`: the series `W` agrees with the
board of the first child through degree `w`. -/
theorem b20R_hmate_one {f : Lambda} (O₂ : ProfileOcc b20MateR f 5) {W : LambdaField⟦X⟧}
    (E : EndHeads LambdaField 2 W) (B1 : ℤˣ → Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField)
    (hEA1 : E.A 1 = Operators.blk
      (projOp (Prof.span b20MateR) (Prof.properPaddedInverse b20MateR) jtSeries) 0 0 (2 + 1))
    (hB1 : B1 1 = Operators.blk
      (projOp (Prof.span b20MateR) (Prof.properPaddedInverse b20MateR) jtSeries) 3 3 (2 + 1))
    (hgramM : ∀ (LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField)
      (CY IY : Finset (Fin (5 + 1))), IsChildBoard O₂.mate 0 LY CY IY →
      ∀ i, i ≤ 2 → coeff i (boardW 5 LY jtSeries) = coeff i W) :
    ∀ (B₂ : BorderHeads jtSeries (O₂.mate.e 0) (Prof.span b20MateR + 1) (O₂.a 1 - 1) 5)
      (hpt : 3 + 2 ≤ O₂.a 1 - 1) (hps : 3 + 2 ≤ 5), B₂.L = Prof.properPaddedInverse b20MateR →
      (∃ (LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField) (CY IY : Finset (Fin (5 + 1))),
        IsChildBoard O₂.mate 0 LY CY IY ∧ B₂.Y = antiT LY) →
      ∀ x, rhoRow 2 W ⬝ᵥ x = 0 →
        B₂.headSum 3 2 hpt hps *ᵥ x = B1 1 *ᵥ x + E.T (-1) *ᵥ x := by
  intro B₂ hpt hps hBL ⟨LY, CY, IY, hch, hBY⟩ x _
  obtain ⟨h0Y, hlY⟩ := ischild_zero_last O₂.mate O₂.r_pos hch
  have hcut := b20RG_childCuts O₂ O₂.r_pos hch
  have key := hmate_first E B₂ hpt hps rfl hch.1 h0Y hlY hcut hcut hBY (hgramM LY CY IY hch)
    (by rw [hBL]; exact hEA1) (by rw [hBL]; exact (b20RG_window_heads O₂ O₂.r_pos hch).1)
    B1 (by rw [hBL]; exact hB1)
  rw [key, Matrix.add_mulVec]


/-- **`b20R_freeFirst` for the read `σ = 1`**, with `Hmate` replaced by the identifications of the
mate (`hEA1`, `hB1`, `hgramM`). -/
theorem b20R_freeFirst_one {S : ℕ+} {W : LambdaField⟦X⟧}
    (O₁ : ProfileOcc b20PartnerR pairF 5) (O₂ : ProfileOcc b20MateR pairF 5)
    (hW0 : constantCoeff W ≠ 0)
    (E : EndHeads LambdaField 2 W) (B1 : ℤˣ → Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField)
    (hB : ∀ i k, LetterFree S (B1 1 i k)) (hT : ∀ τ i k, LetterFree S (E.T τ i k))
    (hρ : ∀ j, LetterFree S (rhoRow 2 W j / rhoRow 2 W (Fin.last 2)))
    (hWag : ∀ i, i ≤ 2 →
      coeff i (boardW (Prof.span (compProfile b20MateR_comp))
        (Prof.properPaddedInverse (compProfile b20MateR_comp)) jtSeries) = coeff i W)
    (hEA1 : E.A 1 = Operators.blk
      (projOp (Prof.span b20MateR) (Prof.properPaddedInverse b20MateR) jtSeries) 0 0 (2 + 1))
    (hB1 : B1 1 = Operators.blk
      (projOp (Prof.span b20MateR) (Prof.properPaddedInverse b20MateR) jtSeries) 3 3 (2 + 1))
    (hgramM : ∀ (LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField)
      (CY IY : Finset (Fin (5 + 1))), IsChildBoard O₂.mate 0 LY CY IY →
      ∀ i, i ≤ 2 → coeff i (boardW 5 LY jtSeries) = coeff i W)
    (hEnd : ∀ (LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField) (CY IY : Finset (Fin (5 + 1))),
      IsChildBoard O₁.mate 0 LY CY IY →
      E.T 1 = Operators.blk (projOp 5 LY jtSeries) 3 3 (2 + 1) ∧
      E.T (-1) = Operators.blk (projOp 5 (antiT LY) jtSeries) 3 3 (2 + 1) ∧
      (∀ i, i ≤ 2 → coeff i (boardW 5 LY jtSeries) = coeff i W))
    (hgramP : ∀ i, i ≤ 2 →
      coeff i (boardW (Prof.span b20PartnerR) (Prof.properPaddedInverse b20PartnerR) jtSeries) =
        coeff i W) :
    FreeFirstBorderDataAt pairF S (O₂.mate.e 0) 3 E B1 1 :=
  b20R_freeFirst O₁ O₂ hW0 E B1 1 hB hT hρ hWag
    (b20R_hmate_one O₂ E B1 hEA1 hB1 hgramM) hEnd hgramP


/-- The child boards of the source and of the mate are equal. -/
theorem b20R_child_eq (O₁ : ProfileOcc b20PartnerR pairF 5) (O₂ : ProfileOcc b20MateR pairF 5)
    {k k' : ℕ} (hk : k < O₁.r) (hk' : k' < O₂.r)
    {LY LY' : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY CY' IY' : Finset (Fin (5 + 1))}
    (h : IsChildBoard O₁.mate k LY CY IY) (h' : IsChildBoard O₂.mate k' LY' CY' IY') :
    LY = LY' := by
  obtain ⟨e1, e2⟩ := b20RSrc_childSel O₁ hk h
  obtain ⟨e1', e2'⟩ := b20RG_childSel O₂ hk' h'
  have h2 : IsPaddedInverse (mulMat 5 jtSeries) LY' CY IY := by
    rw [e1, e2, ← e1', ← e2']; exact h'.1
  exact h.1.unique h2

/-- **The border data of the positive read at the pair.** -/
theorem b20R_freeFirst_final {S : ℕ+}
    (O₁ : ProfileOcc b20PartnerR pairF 5) (O₂ : ProfileOcc b20MateR pairF 5)
    (E : EndHeads LambdaField 2 b20RW)
    (B1 : ℤˣ → Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField)
    (hB : ∀ i k, LetterFree S (B1 1 i k)) (hT : ∀ τ i k, LetterFree S (E.T τ i k))
    (hρ : ∀ j, LetterFree S (rhoRow 2 b20RW j / rhoRow 2 b20RW (Fin.last 2)))
    (hEA1 : E.A 1 = Operators.blk
      (projOp (Prof.span b20MateR) (Prof.properPaddedInverse b20MateR) jtSeries) 0 0 (2 + 1))
    (hB1 : B1 1 = Operators.blk
      (projOp (Prof.span b20MateR) (Prof.properPaddedInverse b20MateR) jtSeries) 3 3 (2 + 1))
    (hEnd : ∀ LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField,
      IsPaddedInverse (mulMat 5 jtSeries) LY ({⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin (5 + 1)))
        ({⟨2, by omega⟩, ⟨4, by omega⟩} : Finset (Fin (5 + 1))) →
      E.T 1 = Operators.blk (projOp 5 LY jtSeries) 3 3 (2 + 1) ∧
      E.T (-1) = Operators.blk (projOp 5 (antiT LY) jtSeries) 3 3 (2 + 1)) :
    FreeFirstBorderDataAt pairF S (O₂.mate.e 0) 3 E B1 1 := by
  obtain ⟨LYm, CYm, IYm, hm⟩ := b20RG_childBoard_exists rfl O₂ O₂.r_pos
  obtain ⟨LY0, CY0, IY0, h0⟩ := b20RSrc_childBoard_exists
    b20R_basic.2.2.1 O₁ O₁.r_pos
  have hL : LY0 = LYm := b20R_child_eq O₁ O₂ O₁.r_pos O₂.r_pos h0 hm
  have hWm : ∀ i, i ≤ 2 → coeff i (boardW 5 LYm jtSeries) = coeff i b20RW :=
    (b20RG_window_heads O₂ O₂.r_pos hm).2
  refine b20R_freeFirst_one O₁ O₂ b20RW_const E B1 hB hT hρ
    (fun i hi => b20RG_hWag i hi) hEA1 hB1
    (fun LY CY IY h i hi => (b20RG_window_heads O₂ O₂.r_pos h).2 i hi)
    (fun LY CY IY h => ?_) (fun i hi => ?_)
  · obtain ⟨e1, e2⟩ := b20RSrc_childSel O₁ O₁.r_pos h
    have hp := h.1
    rw [e1, e2] at hp
    obtain ⟨t1, t2⟩ := hEnd LY hp
    refine ⟨t1, t2, fun i hi => ?_⟩
    rw [b20R_child_eq O₁ O₂ O₁.r_pos O₂.r_pos h hm]
    exact hWm i hi
  · have := (b20RSrc_window_heads O₁ O₁.r_pos h0).2 i hi
    rw [← this, hL]
    exact hWm i hi


end SkewRestorationClock.Cell
