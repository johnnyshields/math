/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/AdmCellCorners.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.AdmCellMain
import SkewRestorationClock.Cell.TiedNrCell
import SkewRestorationClock.Operators.HeadsCornerStat

/-!
# The corners of the mate heads at the first window from the first rows of the source heads

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:free-stop` and `prop:admission`): "Its first row is zero since the two corners vanish by
nonspanning and terminal clipping."

`mateCorners_zero_of_src`: in the cell setting, if the bare first rows of the two source heads at the
window `p` vanish above `d < w` (`SrcAbove`), both source corners `(0, w)` vanish, so do both corners
of the mate heads at the window `p` (the unordered pair of mate corners is the pair of source corners,
`source_mate_corner_pair`), and the corners of the projections are the corners of the boards
(`corner_projOp_blk`).  These are the corner hypotheses of the stop branch.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words

theorem mateCorners_zero_of_src {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hspan : Prof.span P₂ = Prof.span P₁)
    (D : EnterBoardData (Prof.span P₁) w p) (hLF : D.LF = Prof.properPaddedInverse P₁)
    (hLH : D.LH = castBoard P₂ hspan) {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
      ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
    (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
      ((eF c : Fin (Prof.span P₁ + 1)) : ℕ))
    (d : Fin (w + 1)) (hd0 : 0 < (d : ℕ)) (hdw : (d : ℕ) < w) (hA : SrcAbove D heF hwF' d) :
    Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p)
        (w + 1) 0 (Fin.last w) = 0 ∧
      Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (1 * p)
        (1 * p) (w + 1) 0 (Fin.last w) = 0 := by
  classical
  subst hwid
  subst hM
  have hchart : IsProperLegalOfPitch χ p := ⟨hχ, hper⟩
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := hchart.span_data hch
  have hsp : Prof.span P₁ = span χ.D * p + χ.ω.width := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hp1 : 1 ≤ p := by omega
  have hMp2 : 2 * p ≤ span χ.D * p := Nat.mul_le_mul_right p hM2
  have cF1 : IsCut (Prof.properPaddedInverse P₁) p := hLF ▸ D.cF1
  have cF2 : IsCut (Prof.properPaddedInverse P₁) (p + (χ.ω.width + 1)) := hLF ▸ D.cF2
  have cG1 : IsCut (antiT (Prof.properPaddedInverse P₁)) p := hLF ▸ D.cG1
  have cG2 : IsCut (antiT (Prof.properPaddedInverse P₁)) (p + (χ.ω.width + 1)) := hLF ▸ D.cG2
  have hcp := heights_of_cut4 P₁ (q := p) hp1 (by omega) cF1 cG1
  have hcpw := heights_of_cut4 P₁ (q := p + (χ.ω.width + 1)) (by omega) (by omega) cF2 cG2
  have wc1 : WinCuts P₁ P₂ hspan (1 * p) (1 * p + (χ.ω.width + 1)) := by
    refine winCuts_of_heights P₁ P₂ hS hspan (Or.inr ⟨by omega, by omega, ?_, ?_⟩)
      ⟨by omega, by omega, ?_, ?_⟩
    · simpa using hcp.1
    · rw [one_mul]; exact hcp.2
    · rw [show 1 * p + (χ.ω.width + 1) - 1 = p + χ.ω.width by omega]
      have := hcpw.1
      rwa [show p + (χ.ω.width + 1) - 1 = p + χ.ω.width by omega] at this
    · rw [show 1 * p + (χ.ω.width + 1) = p + (χ.ω.width + 1) by omega]; exact hcpw.2
  have hpair := source_mate_corner_pair p P₁ P₂ hS 1 hspan wc1 (by omega) (by omega)
  obtain ⟨a1, a2⟩ := hA (Fin.last χ.ω.width) (by simp; omega)
  have sP : Operators.blk (Prof.properPaddedInverse P₁) (1 * p) (1 * p) (χ.ω.width + 1) 0
      (Fin.last χ.ω.width) = 0 := by
    rw [one_mul, ← hLF]; exact a1
  have sM : Operators.blk (antiT (Prof.properPaddedInverse P₁)) (1 * p) (1 * p) (χ.ω.width + 1) 0
      (Fin.last χ.ω.width) = 0 := by
    rw [one_mul, ← hLF]; exact a2
  have mP : Operators.blk (castBoard P₂ hspan) (1 * p) (1 * p) (χ.ω.width + 1) 0
      (Fin.last χ.ω.width) = 0 ∧
      Operators.blk (antiT (castBoard P₂ hspan)) (1 * p) (1 * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 := by
    rcases hpair with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨e1.symm.trans sP, e2.symm.trans sM⟩
    · exact ⟨e2.symm.trans sM, e1.symm.trans sP⟩
  obtain ⟨hL', h0', -⟩ := board_antiT D.hH D.h0H D.hlastH
  refine ⟨?_, ?_⟩
  · have h := mP.1
    rw [one_mul, ← hLH] at h ⊢
    rw [corner_projOp_blk D.hH D.h0H D.hws D.cH1 D.cH2]
    exact h
  · have h := mP.2
    rw [one_mul, ← hLH] at h ⊢
    rw [corner_projOp_blk hL' h0' D.hws D.cK1 D.cK2]
    exact h

end SkewRestorationClock.Cell
