/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/SourceHeadSumsChart.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.SourceHeadSumsNeutral
import SkewRestorationClock.Cell.SourceCellsChart
import SkewRestorationClock.Cell.SourceLastCell

/-!
# `SourceHeadSums` for equal source cells: the interior and last shapes without neutrality

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`): "On the source a free neutral head and the terminal head act
alike on `R_0`, and the terminal sum is common by `lem:paired`."

`cell_terminal_sum_common`: two cell boards (the cuts of a cell at `w + 1` and `p`) with the same
terminal value have the same sum `T_+ + T_-` of terminal heads, as matrices: `T_+ = (A_-)^*`,
`T_- = (A_+)^*` and the sums `A_+ + A_-` agree.

`sourceHeadSums_interior_of_equal_cells`: when all child boards of the source are one board `LS`, the
head sum of an interior border is `T_+(LS) + T_-(LS)`, which is that of the mate's cell: no
neutrality of the source cell is used (the earlier `hN` is not needed).

`sourceHeadSums_last_of_cap`: the last shape needs only that the head of the source board at the
end window agrees off the first row with the initial head of `LS`; `hsrc_last_cell` with the sum
identity.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Grid SkewRestorationClock.Ribbon
  Matrix PowerSeries

/-- **The terminal sums of two cell boards with the same terminal value agree.** -/
theorem cell_terminal_sum_common {p w s : ℕ} (hs : p + w = s)
    {LS LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField}
    {CS IS CY IY : Finset (Fin (s + 1))}
    (hS : IsPaddedInverse (mulMat s jtSeries) LS CS IS)
    (hY : IsPaddedInverse (mulMat s jtSeries) LY CY IY)
    (h0S : (0 : Fin (s + 1)) ∉ CS) (h0Y : (0 : Fin (s + 1)) ∉ CY)
    (hlS : Fin.last s ∉ IS) (hlY : Fin.last s ∉ IY)
    (cS1 : IsCut LS (w + 1)) (cS2 : IsCut LS p) (cY1 : IsCut LY (w + 1)) (cY2 : IsCut LY p)
    (hχ : coeff s (valueV s LS jtSeries) = coeff s (valueV s LY jtSeries)) :
    Operators.blk (projOp s LS jtSeries) p p (w + 1) +
        Operators.blk (projOp s (antiT LS) jtSeries) p p (w + 1) =
      Operators.blk (projOp s LY jtSeries) p p (w + 1) +
        Operators.blk (projOp s (antiT LY) jtSeries) p p (w + 1) := by
  have hsum := cell_initial_sum_common hS hY h0S h0Y hlS hlY hχ w
  have hg := cell_gram_common hS hY hlS hlY hχ
  have hgram : gram w (boardW s LS jtSeries) = gram w (boardW s LY jtSeries) :=
    gram_congr (fun n hn => hg n (by omega))
  have tS := cell_initial_turn_head hs hS h0S hlS cS1 cS2
  have tY := cell_initial_turn_head hs hY h0Y hlY cY1 cY2
  have hW0 := constantCoeff_boardW_ne_zero hS h0S hlS
  have hG := isUnit_det_gram (w := w) hW0
  have hGs := gram_symm (w := w) (K := LambdaField) (boardW s LS jtSeries)
  have hW0' := constantCoeff_boardW_ne_zero hY h0Y hlY
  have hG' := isUnit_det_gram (w := w) hW0'
  have hGs' := gram_symm (w := w) (K := LambdaField) (boardW s LY jtSeries)
  -- `T_+ = (A_-)^*` from the duality for the turned board
  have dS : Operators.blk (projOp s LS jtSeries) p p (w + 1) =
      adj (gram w (boardW s LS jtSeries)) (Operators.blk (projOp s (antiT LS) jtSeries) 0 0 (w + 1)) := by
    rw [tS, adj_adj hG hGs]
  have dY : Operators.blk (projOp s LY jtSeries) p p (w + 1) =
      adj (gram w (boardW s LY jtSeries)) (Operators.blk (projOp s (antiT LY) jtSeries) 0 0 (w + 1)) := by
    rw [tY, adj_adj hG' hGs']
  have hc1 := child_turn_head hs hS h0S hlS cS1 cS2
  have hc2 := child_turn_head hs hY h0Y hlY cY1 cY2
  calc Operators.blk (projOp s LS jtSeries) p p (w + 1) +
        Operators.blk (projOp s (antiT LS) jtSeries) p p (w + 1)
      = adj (gram w (boardW s LS jtSeries)) (Operators.blk (projOp s LS jtSeries) 0 0 (w + 1) +
          Operators.blk (projOp s (antiT LS) jtSeries) 0 0 (w + 1)) := by
        rw [dS, hc1, ← adj_add]; exact congrArg _ (add_comm _ _)
    _ = adj (gram w (boardW s LY jtSeries)) (Operators.blk (projOp s LY jtSeries) 0 0 (w + 1) +
          Operators.blk (projOp s (antiT LY) jtSeries) 0 0 (w + 1)) := by rw [hgram, hsum]
    _ = _ := by rw [dY, hc2, ← adj_add]; exact congrArg _ (add_comm _ _)

/-- **The interior conjunct of `SourceHeadSums` for equal source cells, without neutrality.** -/
theorem sourceHeadSums_interior_of_equal_cells {n₁ n₂ p w s : ℕ} {f : Lambda} {P₁ : Profile n₁}
    {P₂ : Profile n₂} (St : Setting p w s f P₁ P₂) (hsw : p + w = s) {W : LambdaField⟦X⟧}
    {LS LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (hchY : IsChildBoard St.O₂.mate 0 LY CY IY)
    (hLS : ∀ (k : ℕ) (L : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
      (C I : Finset (Fin (s + 1))), k < St.O₁.r → IsChildBoard St.O₁.mate k L C I → L = LS)
    (cS1 : IsCut LS (w + 1)) (cS2 : IsCut LS p) (cY1 : IsCut LY (w + 1)) (cY2 : IsCut LY p)
    (hχ : coeff s (valueV s LS jtSeries) = coeff s (valueV s LY jtSeries)) :
    ∀ (B₁ : BorderHeads jtSeries (St.O₂.mate.e 0) (s + 1) s s)
      (hpt : p + w ≤ s) (hps : p + w ≤ s),
    (∃ (k : ℕ) (LYl LYr : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
        (CYl IYl CYr IYr : Finset (Fin (s + 1))),
      k + 1 < St.O₁.r ∧ IsChildBoard St.O₁.mate k LYl CYl IYl ∧
        IsChildBoard St.O₁.mate (k + 1) LYr CYr IYr ∧ B₁.L = LYl ∧ B₁.Y = antiT LYr) →
    ∀ x, rhoRow w W ⬝ᵥ x = 0 → B₁.headSum p w hpt hps *ᵥ x =
      (Operators.blk (projOp s LY jtSeries) p p (w + 1) +
        Operators.blk (projOp s (antiT LY) jtSeries) p p (w + 1)) *ᵥ x := by
  intro B₁ hpt hps ⟨k, LYl, LYr, CYl, IYl, CYr, IYr, hlt, hchl, hchr, hBL, hBY⟩ x _
  have hl : LYl = LS := hLS k LYl CYl IYl (by omega) hchl
  have hr : LYr = LS := hLS (k + 1) LYr CYr IYr hlt hchr
  obtain ⟨h0S, hlS⟩ := ischild_zero_last St.O₁.mate (k := k) (by change k < St.O₁.r; omega) hchl
  obtain ⟨h0Y, hlY⟩ := ischild_zero_last St.O₂.mate St.O₂.r_pos hchY
  have hYS : IsPaddedInverse (mulMat s jtSeries) LS CYl IYl := by rw [← hl]; exact hchl.1
  rw [headSum_eq, hBL, hBY, hl, hr, cell_terminal_sum_common hsw hYS hchY.1 h0S h0Y hlS hlY cS1 cS2
    cY1 cY2 hχ]

/-- **The last conjunct of `SourceHeadSums` for equal source cells**, from the cap of the head of the
source board at the end window `a` against the initial head of the cell. -/
theorem sourceHeadSums_last_of_cap {n₁ n₂ p w s a : ℕ} {f : Lambda} {P₁ : Profile n₁}
    {P₂ : Profile n₂} (St : Setting p w s f P₁ P₂) (hsw : p + w = s) {W : LambdaField⟦X⟧}
    {LS LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (hchY : IsChildBoard St.O₂.mate 0 LY CY IY)
    (hLS : ∀ (k : ℕ) (L : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
      (C I : Finset (Fin (s + 1))), k < St.O₁.r → IsChildBoard St.O₁.mate k L C I → L = LS)
    (cS1 : IsCut LS (w + 1)) (cS2 : IsCut LS p) (cY1 : IsCut LY (w + 1)) (cY2 : IsCut LY p)
    (hχ : coeff s (valueV s LS jtSeries) = coeff s (valueV s LY jtSeries))
    (hgramY : ∀ i, i ≤ w → coeff i (boardW s LY jtSeries) = coeff i W)
    (hmwa : a + (w + 1) + p = Prof.span P₁ + 1)
    (c1 : IsCut (Prof.properPaddedInverse P₁) a)
    (c2 : IsCut (Prof.properPaddedInverse P₁) (a + (w + 1)))
    (k1 : IsCut (antiT (Prof.properPaddedInverse P₁)) p)
    (k2 : IsCut (antiT (Prof.properPaddedInverse P₁)) (p + (w + 1)))
    (hgramP : ∀ i, i ≤ w →
      coeff i (boardW (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) = coeff i W)
    (hcap : InitialCap (Operators.blk (projOp s LS jtSeries) 0 0 (w + 1))
      (Operators.blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) a a (w + 1))) :
    ∀ (B₁ : BorderHeads jtSeries (St.O₂.mate.e 0) (Prof.span P₁ + 1) (St.O₂.mate.e 0 - s - 1) s)
      (hpt : p + w ≤ St.O₂.mate.e 0 - s - 1) (hps : p + w ≤ s),
      B₁.L = antiT (Prof.properPaddedInverse P₁) →
    (∃ (k : ℕ) (LYk : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
        (CYk IYk : Finset (Fin (s + 1))),
      St.O₁.r = k + 1 ∧ IsChildBoard St.O₁.mate k LYk CYk IYk ∧ B₁.Y = LYk) →
    ∀ x, rhoRow w W ⬝ᵥ x = 0 → B₁.headSum p w hpt hps *ᵥ x =
      (Operators.blk (projOp s LY jtSeries) p p (w + 1) +
        Operators.blk (projOp s (antiT LY) jtSeries) p p (w + 1)) *ᵥ x := by
  intro B₁ hpt hps hBL ⟨k, LYk, CYk, IYk, hrk, hchk, hBY⟩ x hx
  have hl : LYk = LS := hLS k LYk CYk IYk (by omega) hchk
  obtain ⟨h0S, hlS⟩ := ischild_zero_last St.O₁.mate (k := k) (by change k < St.O₁.r; omega) hchk
  obtain ⟨h0Y, hlY⟩ := ischild_zero_last St.O₂.mate St.O₂.r_pos hchY
  have hYS : IsPaddedInverse (mulMat s jtSeries) LS CYk IYk := by rw [← hl]; exact hchk.1
  have hgramS : ∀ i, i ≤ w → coeff i (boardW s LS jtSeries) = coeff i W := fun i hi =>
    (cell_gram_common hYS hchY.1 hlS hlY hχ i (by omega)).trans (hgramY i hi)
  have hLp := Prof.isPaddedInverse_properPaddedInverse P₁
  have hBY' : B₁.Y = LS := hBY.trans hl
  have hU : constantCoeff (unitU (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) ≠ 0 := by
    rw [Domino.constantCoeff_unitU hLp (Prof.properPadded_zero_notMem P₁)]; exact one_ne_zero
  obtain ⟨hL', h0', -⟩ := Ribbon.board_antiT hLp (Prof.properPadded_zero_notMem P₁)
    (Prof.properPadded_last_notMem P₁)
  have hU' : constantCoeff
      (unitU (Prof.span P₁) (antiT (Prof.properPaddedInverse P₁)) jtSeries) ≠ 0 := by
    rw [Domino.constantCoeff_unitU hL' h0']; exact one_ne_zero
  have key := blk_projOp_antiT_adj (w := w) (m := Prof.span P₁) (a := a) (a' := p) hmwa c1 c2 k1 k2
    hU hU'
  have key' : Operators.blk (projOp (Prof.span P₁) (antiT (Prof.properPaddedInverse P₁)) jtSeries)
        p p (w + 1) =
      adj (gram w (boardW (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries))
        (Operators.blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) a a
          (w + 1)) := by
    unfold boardW wOf
    rw [← mul_assoc]
    exact key
  have hturn := child_turn_head hsw hYS h0S hlS cS1 cS2
  have hsum := cell_terminal_sum_common hsw hYS hchY.1 h0S h0Y hlS hlY cS1 cS2 cY1 cY2 hχ
  rw [← hsum, headSum_eq, hBL, key', hBY', hturn, gram_congr hgramP, gram_congr hgramS,
    Matrix.add_mulVec, Matrix.add_mulVec, end_pair_action (W := W) _ _ hcap x hx]
  exact add_comm _ _

end SkewRestorationClock.Cell
