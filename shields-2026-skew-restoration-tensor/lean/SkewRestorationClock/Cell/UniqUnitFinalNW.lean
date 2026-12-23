/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/UniqUnitFinalNW.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.StopStartNW
import SkewRestorationClock.Cell.FreeStopChartStartRef
import SkewRestorationClock.Cell.UniqUnitFinal
import SkewRestorationClock.Cell.UniqFirstInputs
import SkewRestorationClock.Cell.UniqUnitRunFirst
import SkewRestorationClock.Cell.UniqUnitRunNW
import SkewRestorationClock.Cell.UniqUnitFinalFirst

/-!
# The `0`-diagonal of `lem:unique-end` for a single unit signature

Formalizes `shields-2026-skew-restoration-clock.tex`, «Heads» (`lem:unique-end`, `d = 0`) and «Admitting a mark on
a single copy» (`prop:admission`).

`uniqueEndDiag_unit_final_first`: `hUnit` of `prop_admission_two_free` (`UniqueEndDiag D 0` from `SrcAbove D 0` and
`SrcDiffer D 0`) in the cell setting, from the inputs `hlastU` (the last column of the gauged difference of the
first head and the terminal head vanishes at the rows `0 < x < w`) and `hrzj2` (the first rows of the two readings of
the mate agree above `0` at the windows `j p`, `2 ≤ j < k`).  The `(0, 0)` entries of the two readings of the mate
differ because the paired sum of the first rows is that of the source and the entries are unit indicators
(`head_diag_unit`).

The comparison of the first and last words of the source and of the mate, and the identification of their initial blocks (`HiniBlocks`), are not used: the stop and the heads are computed from the paired sums (`stopAt_of_starts_nw`, `hsrc_hm_at_window_nw`, `lem_free_stop_chart_start_ref`) and the initial-triple sum (`initial_triple_sum_all`) stands in for the identification.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

set_option maxHeartbeats 1600000 in
theorem uniqueEndDiag_unit_final_nw {r kk p w M k : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kk)
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hspan : Prof.span P₂ = Prof.span P₁) (hk2 : 2 ≤ k) (hkM : k < M)
    (hsK : Prof.span K = p + w)
    (hini : ∀ j, j < p → wordX P₂.cells j = wordX K.cells j ∧ wordY P₂.cells j = wordY K.cells j)
    (hterm : ∀ c, c < p → wordX P₂.cells (Prof.span P₂ - c) = wordX K.cells (p + w - c) ∧
      wordY P₂.cells (Prof.span P₂ - c) = wordY K.cells (p + w - c))
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hKwin : ∀ g, IsPosComp (profRows P₂, profCols P₂) g (g + (p + w)) →
      (∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols P₂ ↔ x ∈ profCols K)) ∧
        (∀ x, x < p + w → (g + x ∈ profRows P₂ ↔ x ∈ profRows K)))
    (hearlyP : ∀ a l, LargeComp P₂ p w a l → k ≤ a)
    (hearlyT : ∀ a l, LargeComp P₂ p w a l → k ≤ M - (a + l))
    (hattain : (∃ l, LargeComp P₂ p w k l) ∨ ∃ a l, LargeComp P₂ p w a l ∧ a + l = M - k)
    (hTotU : ∀ (D : EnterBoardData (Prof.span P₁) w p), D.LF = Prof.properPaddedInverse P₁ →
      D.LH = castBoard P₂ hspan → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ)), MateTotalsUnit D heF hwF')
    (hwpos : 0 < w)
    (D : EnterBoardData (Prof.span P₁) w p) (hLF : D.LF = Prof.properPaddedInverse P₁)
    (hLH : D.LH = castBoard P₂ hspan)
    {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
      ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
    (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
      ((eF c : Fin (Prof.span P₁ + 1)) : ℕ))
    (hA : SrcAbove D heF hwF' 0) (hD : SrcDiffer D heF hwF' 0)
    (hrzj2 : ∀ j, 2 ≤ j → j < k → ∀ i : Fin (w + 1), 0 < (i : ℕ) →
      (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (j * p) (j * p) (w + 1) -
        Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (j * p) (j * p)
          (w + 1)) 0 i = 0)
    (hlastU : ∀ x : Fin (w + 1), 0 < (x : ℕ) → (x : ℕ) < w →
      (Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) p p (w + 1) -
        Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) (M * p) (M * p) (w + 1)) x
        (Fin.last w) = 0) :
    UniqueEndDiag D 0 := by
  classical
  subst hwid
  subst hM
  have hrS : ∀ y : Fin (χ.ω.width + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow heF hwF' D.hF D.hws D.cF1 D.cF2).L 0 y = 0 := fun y hy => (hA y hy).1
  have hrT : ∀ y : Fin (χ.ω.width + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF')
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 y = 0 := fun y hy => (hA y hy).2
  obtain ⟨e, he, hweak⟩ := Windows.exists_sorted_weak_pairing D.hH
  have hvar : ∀ k, 1 ≤ k → k ≤ Prof.span P₁ →
      ∃ Dk : DerL, IsVariation Dk (Prof.span P₁) jtSeries ((X : LambdaField⟦X⟧) ^ k) :=
    fun k hk1 hkm => by
      obtain ⟨Dk, hD⟩ := Ribbon.exists_variation (Prof.span P₁) k hk1 hkm
      exact ⟨Dk, hD⟩
  obtain ⟨hrowP, hrowM⟩ := mate_row0_vanish (d := 0) he hweak D.hH D.h0H D.hlastH heF hwF' D.hF
    D.h0F D.hlastF D.hχ D.hws D.hs1 D.cH1 D.cH2 D.cK1 D.cK2 D.cF1 D.cF2 D.cG1 D.cG2 D.cH0 D.cK0
    D.cF0 D.cG0 hvar hrS hrT
  obtain ⟨hL', h0', hlast'⟩ := board_antiT D.hH D.h0H D.hlastH
  obtain ⟨hF', h0F', hlastF'⟩ := board_antiT D.hF D.h0F D.hlastF
  -- the `(0, 0)` entries of a head are unit indicators, and the gauge does not change them
  have g00 : ∀ {L : Matrix (Fin (Prof.span P₁ + 1)) (Fin (Prof.span P₁ + 1)) LambdaField}
      {C' I' : Finset (Fin (Prof.span P₁ + 1))}
      (hL : IsPaddedInverse (mulMat (Prof.span P₁) jtSeries) L C' I') (h0 : 0 ∉ C')
      (hw : p + (χ.ω.width + 1) ≤ Prof.span P₁ + 1) (c1 : IsCut L p)
      (c2 : IsCut L (p + (χ.ω.width + 1)))
      (hrow : ∀ y : Fin (χ.ω.width + 1), 0 < (y : ℕ) →
        Operators.blk L p p (χ.ω.width + 1) 0 y = 0),
      Operators.blk (projOp (Prof.span P₁) L jtSeries) p p (χ.ω.width + 1) 0 0 =
        Operators.blk L p p (χ.ω.width + 1) 0 0 := by
    intro L C' I' hL h0 hw c1 c2 hrow
    have hU : constantCoeff (unitU (Prof.span P₁) L jtSeries) = 1 :=
      Domino.constantCoeff_unitU hL h0
    have hu : constantCoeff ((unitU (Prof.span P₁) L jtSeries)⁻¹) = 1 := by
      rw [PowerSeries.constantCoeff_inv, hU]; simp
    have hv : constantCoeff (jtSeries * unitU (Prof.span P₁) L jtSeries) = 1 := by
      rw [map_mul, constantCoeff_jtSeries, hU]; simp
    rw [blk_projOp_head L hw c1 c2]
    have := gauge_row0 _ _ hu hv 0 (Operators.blk L p p (χ.ω.width + 1)) hrow
    unfold dDiag at this
    simpa using this
  have v01 : ∀ (H : HeadBoard χ.ω.width), (∀ y : Fin (χ.ω.width + 1), 0 < (y : ℕ) → H.L 0 y = 0) →
      H.L 0 0 = 0 ∨ H.L 0 0 = 1 := by
    intro H hrow
    have := head_diag_unit H 0 (fun y hy => hrow y (by simpa using hy))
    rw [this]
    split_ifs <;> simp
  have hSa := v01 (HeadBoard.ofWindow heF hwF' D.hF D.hws D.cF1 D.cF2) hrS
  have hSb := v01 (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF')
    (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2) hrT
  have hMa := v01 (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2) hrowP
  have hMb := v01 (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak) hL' D.hws
    D.cK1 D.cK2) hrowM
  have hf := (enter_observed_first D.hF D.hH D.h0F D.h0H D.hlastF D.hlastH D.hχ D.hws D.cF1 D.cF2
    D.cF0 D.cG1 D.cG2 D.cG0 D.cH1 D.cH2 D.cH0 D.cK1 D.cK2 D.cK0 D.hs1 hvar).1
  have hsum := dDiag_sum_of_first (a := p) (b := 0) (by omega) hf
  have d00 : ∀ P : Matrix (Fin (Prof.span P₁ + 1)) (Fin (Prof.span P₁ + 1)) LambdaField,
      dDiag (Operators.blk P p p (χ.ω.width + 1)) 0 0 = Operators.blk P p p (χ.ω.width + 1) 0 0 := by
    intro P; unfold dDiag; rw [dif_pos (by omega)]; rfl
  rw [d00, d00, d00, d00] at hsum
  rw [g00 D.hH D.h0H D.hws D.cH1 D.cH2 hrowP, g00 hL' h0' D.hws D.cK1 D.cK2 hrowM,
    g00 D.hF D.h0F D.hws D.cF1 D.cF2 hrS, g00 hF' h0F' D.hws D.cG1 D.cG2 hrT] at hsum
  have hrd0 : (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p)
        (χ.ω.width + 1) -
      Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (1 * p) (1 * p)
        (χ.ω.width + 1)) 0 ⟨0, by omega⟩ ≠ 0 := by
    rw [one_mul, ← hLH, Matrix.sub_apply]
    change Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) p p (χ.ω.width + 1) 0 0 -
      Operators.blk (projOp (Prof.span P₁) (antiT D.LH) jtSeries) p p (χ.ω.width + 1) 0 0 ≠ 0
    rw [g00 D.hH D.h0H D.hws D.cH1 D.cH2 hrowP, g00 hL' h0' D.hws D.cK1 D.cK2 hrowM]
    change (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2).L 0 0 -
      (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak) hL' D.hws D.cK1 D.cK2).L 0 0
      ≠ 0
    have hD' : (HeadBoard.ofWindow heF hwF' D.hF D.hws D.cF1 D.cF2).L 0 0 ≠
        (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF')
          (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 0 := hD
    change (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2).L 0 0 +
      (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak) hL' D.hws D.cK1 D.cK2).L 0 0
      = (HeadBoard.ofWindow heF hwF' D.hF D.hws D.cF1 D.cF2).L 0 0 +
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF')
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 0 at hsum
    generalize (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2).L 0 0 = c at *
    generalize (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak) hL' D.hws D.cK1
      D.cK2).L 0 0 = d' at *
    generalize (HeadBoard.ofWindow heF hwF' D.hF D.hws D.cF1 D.cF2).L 0 0 = a at *
    generalize (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF')
      (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 0 = b at *
    rcases hSa with rfl | rfl <;> rcases hSb with rfl | rfl <;> rcases hMa with rfl | rfl <;>
      rcases hMb with rfl | rfl <;> first | exact absurd rfl hD' | (norm_num at hsum; done) | norm_num
  have hrunU := unit_run_of_cell_nw K hS hχ hch hper rfl rfl hspan hk2 hkM hsK hini hterm hcells hKwin
    hearlyP hearlyT hattain hwpos D hLF hLH heF hwF' hrS hrT hrzj2 hrd0
  exact uniqueEndDiag_unit_of_cell_noWords K hS hχ hch hper rfl rfl hspan hk2 hkM hsK hini hterm hcells hKwin
    hearlyP hearlyT hattain hwpos D hLF hLH heF hwF' hrS hrT hlastU hrunU hD
    (hTotU D hLF hLH heF hwF')


end SkewRestorationClock.Cell
