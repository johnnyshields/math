/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/Pair20Mate.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.Pair20Free
import SkewRestorationClock.Cell.MateFirst

/-!
# The mate side of the `N = 20` pair, read `σ = 1`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`).

For every `ProfileOcc` `O` of a span-5 prime on `pairMate` (`p = 3`, `w = 2`, span `20`):
`pairMate_childSel` (child selections `{1, 3}`, `{2, 3}`), `pairMate_childCuts`, the cut of the
proper board at `3`, `pairMate_first_head` (the initial head of the proper board is that of the
first child board) and `pair_hmate_one`: the head sum of the first mate border is `B_1^+` plus
`E.T (-1)` on `R_0`, with the identifications of the mate (`hEA1`, `hB1`, `hgramM`) as named inputs.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words Matrix PowerSeries

/-- The selection of a child board of the mate. -/
theorem pairMate_childSel {f : Lambda} (O : ProfileOcc pairMate f 5) {k : ℕ} (hk : k < O.r)
    {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (h : IsChildBoard O.mate k LY CY IY) :
    CY = {⟨1, by omega⟩, ⟨3, by omega⟩} ∧ IY = {⟨2, by omega⟩, ⟨3, by omega⟩} := by
  have hs := O.e_eq k hk
  have hst := pairMate_start O hk
  have hcols := pairMate_cols
  have hrows := pairMate_rows
  constructor
  · ext ⟨x, hx⟩
    have := h.2.1 x hx
    change (⟨x, hx⟩ ∈ CY ↔ O.a (k + 1) + x ∈
      window (OccFlags.Qc (profCols pairMate) O.r O.a) (O.a (k + 1)) (O.e k + 1)) at this
    rw [O.flags.window_Qc_iff hk] at this
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq]
    rw [this, hcols]
    rcases hst with h3 | h9
    · rw [h3]; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    · rw [h9]; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  · ext ⟨x, hx⟩
    have := h.2.2 x hx
    change (⟨x, hx⟩ ∈ IY ↔ O.a (k + 1) + x ∈
      window (OccFlags.Qr (profRows pairMate) O.r O.e) (O.a (k + 1)) (O.e k + 1)) at this
    rw [O.flags.window_Qr_iff hk] at this
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq]
    rw [this, hrows]
    rcases hst with h3 | h9
    · rw [h3] at hs ⊢; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    · rw [h9] at hs ⊢; simp only [Finset.mem_insert, Finset.mem_singleton]; omega

theorem pairMate_hAt : hAt (profRows pairMate, profCols pairMate) (2 + 1) = 0 ∧
    hAt (profRows pairMate, profCols pairMate) (8 + 1) = 1 ∧
    hAt (profRows pairMate, profCols pairMate) (14 + 1) = 1 := by
  rw [pairMate_rows, pairMate_cols]
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem pairMate_height (k : ℕ) (hk : k < 20) :
    hAt (profRows pairMate, profCols pairMate) (k + 1) = heightB pairMate.cells k - 1 :=
  hAt_eq_heightB pairMate (fun h => by have := cols_pos _ h; omega) (profRows_zero_notMem _)
    (by rw [pairMate_span]; exact hk)

/-- Each child board of the mate has the cut at `3 = w + 1 = p`. -/
theorem pairMate_childCuts {f : Lambda} (O : ProfileOcc pairMate f 5) {k : ℕ} (hk : k < O.r)
    {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (h : IsChildBoard O.mate k LY CY IY) : IsCut LY 3 := by
  have hs := O.e_eq k hk
  have hst := pairMate_start O hk
  have hc := O.flags.comp k hk
  refine childBoard_isCut_of_height O hk h (by norm_num) (by norm_num) ?_
  have hb : O.e k < Prof.span pairMate := by rw [pairMate_span]; omega
  rw [heightB_compProfile pairMate hc hb (j := 3 - 1) (by omega)]
  obtain ⟨-, h9, h15⟩ := pairMate_hAt
  rcases hst with h3 | h9'
  · have := pairMate_height 8 (by norm_num)
    rw [h3]; norm_num; omega
  · have := pairMate_height 14 (by norm_num)
    rw [h9']; norm_num; omega

/-- The proper board of the mate has the cut at `3`. -/
theorem pairMate_cut3 : IsCut (Prof.properPaddedInverse pairMate) 3 := by
  obtain ⟨h3, -, -⟩ := pairMate_hAt
  refine isCut_properPadded_generic pairMate (by norm_num) (by rw [pairMate_span]; norm_num) ?_
  have := pairMate_height 2 (by norm_num)
  show heightB pairMate.cells 2 = 1
  omega

/-- **The initial head of the proper board of the mate is that of its first child board.** -/
theorem pairMate_first_head {f : Lambda} (O : ProfileOcc pairMate f 5) (hk : 0 < O.r)
    {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (h : IsChildBoard O.mate 0 LY CY IY) :
    Operators.blk (projOp (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries)
        0 0 (2 + 1) = Operators.blk (projOp 5 LY jtSeries) 0 0 (2 + 1) := by
  obtain ⟨e1, e2⟩ := pairMate_childSel O hk h
  have hsp : Prof.span pairMate = 20 := pairMate_span
  refine initial_head_eq_of_sel (Prof.isPaddedInverse_properPaddedInverse pairMate)
    (Prof.properPadded_zero_notMem pairMate) h.1 (ischild_zero_last O.mate hk h).1
    (by rw [hsp]; norm_num) (by norm_num) pairMate_cut3 (pairMate_childCuts O hk h) ?_ ?_
  · intro c hc
    rw [posSet_imgCol pairMate (by rw [hsp]; omega), pairMate_cols, e1]
    simp only [posSet, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq]
    interval_cases c <;> simp
  · intro c hc
    rw [posSet_imgRow pairMate (by rw [hsp]; omega), pairMate_rows, e2]
    simp only [posSet, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq]
    interval_cases c <;> simp

/-- **`Hmate` at the pair, read `σ = 1`**: the head sum of the first mate border is `B_1^+` plus
`E.T (-1)` on `R_0`.  `hEA1`: the initial head of `E` is the initial head of the proper board;
`hB1`: `B_1^+` is the head of the proper board at `p`; `hgramM`: the series `W` agrees with the
board of the first child through degree `w`. -/
theorem pair_hmate_one {f : Lambda} (O₂ : ProfileOcc pairMate f 5) {W : LambdaField⟦X⟧}
    (E : EndHeads LambdaField 2 W) (B1 : ℤˣ → Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField)
    (hEA1 : E.A 1 = Operators.blk
      (projOp (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries) 0 0 (2 + 1))
    (hB1 : B1 1 = Operators.blk
      (projOp (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries) 3 3 (2 + 1))
    (hgramM : ∀ (LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField)
      (CY IY : Finset (Fin (5 + 1))), IsChildBoard O₂.mate 0 LY CY IY →
      ∀ i, i ≤ 2 → coeff i (boardW 5 LY jtSeries) = coeff i W) :
    ∀ (B₂ : BorderHeads jtSeries (O₂.mate.e 0) (Prof.span pairMate + 1) (O₂.a 1 - 1) 5)
      (hpt : 3 + 2 ≤ O₂.a 1 - 1) (hps : 3 + 2 ≤ 5), B₂.L = Prof.properPaddedInverse pairMate →
      (∃ (LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField) (CY IY : Finset (Fin (5 + 1))),
        IsChildBoard O₂.mate 0 LY CY IY ∧ B₂.Y = antiT LY) →
      ∀ x, rhoRow 2 W ⬝ᵥ x = 0 →
        B₂.headSum 3 2 hpt hps *ᵥ x = B1 1 *ᵥ x + E.T (-1) *ᵥ x := by
  intro B₂ hpt hps hBL ⟨LY, CY, IY, hch, hBY⟩ x _
  obtain ⟨h0Y, hlY⟩ := ischild_zero_last O₂.mate O₂.r_pos hch
  have hcut := pairMate_childCuts O₂ O₂.r_pos hch
  have key := hmate_first E B₂ hpt hps rfl hch.1 h0Y hlY hcut hcut hBY (hgramM LY CY IY hch)
    (by rw [hBL]; exact hEA1) (by rw [hBL]; exact (pairMate_first_head O₂ O₂.r_pos hch))
    B1 (by rw [hBL]; exact hB1)
  rw [key, Matrix.add_mulVec]


/-- **`pair_freeFirst` for the read `σ = 1`**, with `Hmate` replaced by the identifications of the
mate (`hEA1`, `hB1`, `hgramM`). -/
theorem pair_freeFirst_one (hM : PairSchur) {S : ℕ+} {W : LambdaField⟦X⟧}
    (O₁ : ProfileOcc pairSrc pairF 5) (O₂ : ProfileOcc pairMate pairF 5)
    (hO₂ : ∃ i, i < O₂.r ∧ O₂.a (i + 1) = 6)
    (hW0 : constantCoeff W ≠ 0)
    (E : EndHeads LambdaField 2 W) (B1 : ℤˣ → Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField)
    (hB : ∀ i k, LetterFree S (B1 1 i k)) (hT : ∀ τ i k, LetterFree S (E.T τ i k))
    (hρ : ∀ j, LetterFree S (rhoRow 2 W j / rhoRow 2 W (Fin.last 2)))
    (hWag : ∀ i, i ≤ 2 →
      coeff i (boardW (Prof.span (compProfile pairMate_comp1))
        (Prof.properPaddedInverse (compProfile pairMate_comp1)) jtSeries) = coeff i W)
    (hEA1 : E.A 1 = Operators.blk
      (projOp (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries) 0 0 (2 + 1))
    (hB1 : B1 1 = Operators.blk
      (projOp (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries) 3 3 (2 + 1))
    (hgramM : ∀ (LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField)
      (CY IY : Finset (Fin (5 + 1))), IsChildBoard O₂.mate 0 LY CY IY →
      ∀ i, i ≤ 2 → coeff i (boardW 5 LY jtSeries) = coeff i W)
    (hEnd : ∀ (LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField) (CY IY : Finset (Fin (5 + 1))),
      IsChildBoard O₁.mate 0 LY CY IY →
      E.T 1 = Operators.blk (projOp 5 LY jtSeries) 3 3 (2 + 1) ∧
      E.T (-1) = Operators.blk (projOp 5 (antiT LY) jtSeries) 3 3 (2 + 1) ∧
      (∀ i, i ≤ 2 → coeff i (boardW 5 LY jtSeries) = coeff i W))
    (hgramP : ∀ i, i ≤ 2 →
      coeff i (boardW (Prof.span pairSrc) (Prof.properPaddedInverse pairSrc) jtSeries) =
        coeff i W) :
    FreeFirstBorderDataAt pairF S (O₂.mate.e 0) 3 E B1 1 :=
  pair_freeFirst hM O₁ O₂ hO₂ hW0 E B1 1 hB hT hρ hWag
    (pair_hmate_one O₂ E B1 hEA1 hB1 hgramM) hEnd hgramP

end SkewRestorationClock.Cell
