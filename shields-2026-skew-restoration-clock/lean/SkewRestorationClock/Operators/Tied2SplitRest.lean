/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Domino.ZeroCornerAssembly
import SkewRestorationClock.Operators.HeadsBothDelta

/-!
# `RibbonSplitRest` for a proper legal chart: the part closed by `lem:neighbors`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`, third case, tex lines 423 to 427).

`splitRest_hboth_at`: for a proper legal chart `χ` of pitch `p` with ribbon outer, a profile `PH`
with the Schur function of `PF` and a head split `S` whose heads are the actual projection blocks of
the mate and its turn, the identity `X_{j + 1} = X_1` holds at every `j` such that both mate reads
have corner zero at the windows `p` and `(j + 1) p` and exactly one mate read has a nonzero corner
at `j p` (`δ_j ≠ 0`).  The source's one spanning read, the source inclusions, the heights, the
nondegenerate conjugates and the equality of the two end blocks are derived by
`neighbors_both_blocks_of_chart_delta`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words PowerSeries Matrix

theorem splitRest_hboth_at {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) (hD : IsRibbon χ.D) {r : ℕ} (PF PH : Profile (r + 1)) (v : ℤ × ℤ)
    (hFeq : F = translate v PF.cells) (hS : PF.schur = PH.schur) (hw0 : 0 < χ.ω.width)
    (hm : Prof.span PH = Prof.span PF)
    (S : HeadSplit χ.ω.width
      (jtSeries * unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries *
        unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) (span χ.D))
    (hSB : ∀ j, 1 ≤ j → j < span χ.D →
      S.Bp j = blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) (j * p)
        (j * p) (χ.ω.width + 1) ∧
      S.Bm j = blk (projOp (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries)
        (j * p) (j * p) (χ.ω.width + 1))
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j + 1 < span χ.D)
    (zj : blk (hm ▸ Prof.properPaddedInverse PH) (1 * p) (1 * p) (χ.ω.width + 1) 0
      (Fin.last χ.ω.width) = 0)
    (zj' : blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (1 * p) (1 * p) (χ.ω.width + 1) 0
      (Fin.last χ.ω.width) = 0)
    (zk : blk (hm ▸ Prof.properPaddedInverse PH) ((j + 1) * p) ((j + 1) * p) (χ.ω.width + 1) 0
      (Fin.last χ.ω.width) = 0)
    (zk' : blk (antiT (hm ▸ Prof.properPaddedInverse PH)) ((j + 1) * p) ((j + 1) * p)
      (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0)
    (hdelta : (blk (hm ▸ Prof.properPaddedInverse PH) (j * p) (j * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) = 0 ∧
        blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (j * p) (j * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) ≠ 0) ∨
      (blk (hm ▸ Prof.properPaddedInverse PH) (j * p) (j * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) ≠ 0 ∧
        blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (j * p) (j * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) = 0)) :
    S.X (j + 1) = S.X 1 := by
  obtain ⟨CF, IF, CH, IH, hFb, hHb, h0F, h0H, hlF, hlH, hK⟩ := span_head_boards PF PH hS hm
  have hWc : constantCoeff (jtSeries * unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH)
        jtSeries * unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) ≠
      0 := by
    obtain ⟨hL', h0', -⟩ := board_antiT hHb h0H hlH
    rw [map_mul, map_mul, constantCoeff_unitU _ _ (hHb.row_eq_zero 0 h0H),
      constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0')]
    simp [constantCoeff_jtSeries]
  have hconcl := neighbors_both_blocks_of_chart_delta hχ hF hD PF PH v hFeq hS hm hw0 hj1 hj2 zj
    zj' zk zk' hdelta
  have e1 := (hSB 1 le_rfl (by omega)).1
  have e2 := (hSB (j + 1) (by omega) hj2).1
  have f1 := (hSB 1 le_rfl (by omega)).2
  have f2 := (hSB (j + 1) (by omega) hj2).2
  rcases hconcl with h | h
  · exact hboth_plain hWc S e1 e2 h
  · exact hboth_minus hWc S f1 f2 h

end SkewRestorationClock.Domino
