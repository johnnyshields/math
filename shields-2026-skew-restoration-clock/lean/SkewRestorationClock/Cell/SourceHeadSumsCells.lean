/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.FreeFirstSetting
import SkewRestorationClock.Cell.SourceLastCell

/-!
# `SourceHeadSums` when the source cells carry the board of the mate's cell

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`): "On the source a free neutral head and the terminal head act
alike on `R_0`, and the terminal sum is common by `lem:paired`."

`sourceHeadSums_of_cells`: if every child board of the source occurrence is one board `LYm` (the
source cells and the mate's first cell are translates of one diagram), and the initial head of
`LYm` agrees off the first row with the head of the source board at the end window `a`, then
`SourceHeadSums` holds for `Tsum = E.T 1 + E.T (-1)`, `E.T (±1)` the terminal heads of `LYm` and of
its turn, provided the first source occurrence does not open where the first mate occurrence does.
The interior shape is the sum of the two terminal heads of the cell (`headSum_eq`), the last shape is
`hsrc_last_cell`, and the first shape does not occur.

The hypotheses are stronger than what `lem:windows`
gives (a single diagram `K` with `s_K = s_E`, not `K = E`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Grid SkewRestorationClock.Ribbon
  Matrix PowerSeries

/-- **`SourceHeadSums` from equal source cells.** -/
theorem sourceHeadSums_of_cells {n₁ n₂ p w s a : ℕ} {f : Lambda} {P₁ : Profile n₁}
    {P₂ : Profile n₂} (St : Setting p w s f P₁ P₂) (hsw : p + w = s)
    (hne : St.O₁.a 1 ≠ St.O₂.a 1) {W : LambdaField⟦X⟧} (E : EndHeads LambdaField w W)
    {LYm : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField}
    (hLY : ∀ (k : ℕ) (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
      (CY IY : Finset (Fin (s + 1))), k < St.O₁.r → IsChildBoard St.O₁.mate k LY CY IY → LY = LYm)
    (cY1 : IsCut LYm (w + 1)) (cY2 : IsCut LYm p)
    (hgramY : ∀ i, i ≤ w → coeff i (boardW s LYm jtSeries) = coeff i W)
    (hT1 : E.T 1 = Operators.blk (projOp s LYm jtSeries) p p (w + 1))
    (hT2 : E.T (-1) = Operators.blk (projOp s (antiT LYm) jtSeries) p p (w + 1))
    (hmwa : a + (w + 1) + p = Prof.span P₁ + 1)
    (c1 : IsCut (Prof.properPaddedInverse P₁) a)
    (c2 : IsCut (Prof.properPaddedInverse P₁) (a + (w + 1)))
    (k1 : IsCut (antiT (Prof.properPaddedInverse P₁)) p)
    (k2 : IsCut (antiT (Prof.properPaddedInverse P₁)) (p + (w + 1)))
    (hgramP : ∀ i, i ≤ w →
      coeff i (boardW (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) = coeff i W)
    (hcap : InitialCap (Operators.blk (projOp s LYm jtSeries) 0 0 (w + 1))
      (Operators.blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) a a (w + 1))) :
    SourceHeadSums St W (E.T 1 + E.T (-1)) := by
  refine ⟨fun h => absurd h hne, ?_, ?_⟩
  · intro B₁ hpt hps ⟨k, LYl, LYr, CYl, IYl, CYr, IYr, hlt, hchl, hchr, hBL, hBY⟩ x hx
    have hl : LYl = LYm := hLY k LYl CYl IYl (by omega) hchl
    have hr' : LYr = LYm := hLY (k + 1) LYr CYr IYr hlt hchr
    rw [headSum_eq, hBL, hBY, hl, hr', hT1, hT2]
  · intro B₁ hpt hps hBL ⟨k, LYk, CYk, IYk, hrk, hchk, hBY⟩ x hx
    have hl : LYk = LYm := hLY k LYk CYk IYk (by omega) hchk
    subst hl
    obtain ⟨h0Y, hlY⟩ := ischild_zero_last St.O₁.mate (k := k) (by change k < St.O₁.r; omega) hchk
    exact hsrc_last_cell E (Prof.isPaddedInverse_properPaddedInverse P₁)
      (Prof.properPadded_zero_notMem P₁) (Prof.properPadded_last_notMem P₁) B₁ hpt hps hBL hmwa
      c1 c2 k1 k2 hgramP hchk.1 h0Y hlY hsw cY1 cY2 hBY hgramY hcap hT1 hT2 x hx

end SkewRestorationClock.Cell
