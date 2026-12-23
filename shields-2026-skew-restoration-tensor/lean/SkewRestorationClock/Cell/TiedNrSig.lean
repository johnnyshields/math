/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TiedNrSig.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopChartSig
import SkewRestorationClock.Cell.FreeStopCases
import SkewRestorationClock.Operators.Tied2CaseSplit

/-!
# The tied signature of the source from the bare first rows

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`): "If both top signatures coincide at positive span [...]".

`readSig_of_sourceTied`: if the bare first rows of the two source heads at the window `s` vanish above
`d > 0` and agree and are nonzero at `d` (`SourceTied`), then both reads have the initial signature of
span `d` (the cut after the leading component and the nonzero corner of the block of size `d + 1`), with
equal corners, and the bare first rows vanish above `d` as entries of the window blocks.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon

/-- **The tied signature of the two source reads from the bare first rows.** -/
theorem readSig_of_sourceTied {m w s : ℕ} (D : EnterBoardData m w s) {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : D.CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ))
    (hST : SourceTied D heF hwF) :
    ∃ d : ℕ, 0 < d ∧ d ≤ w ∧ ReadSig D.LF s d ∧ ReadSig (antiT D.LF) s d ∧
      Operators.blk D.LF s s (d + 1) 0 (Fin.last d) = Operators.blk (antiT D.LF) s s (d + 1) 0 (Fin.last d) ∧
      ∀ y : ℕ, d < y → y ≤ w → Operators.blk D.LF s s (y + 1) 0 (Fin.last y) = 0 ∧
        Operators.blk (antiT D.LF) s s (y + 1) 0 (Fin.last y) = 0 := by
  obtain ⟨d, hd0, habove, hdd, hne⟩ := hST
  obtain ⟨hF2, h0F2, hlF2⟩ := board_antiT D.hF D.h0F D.hlastF
  have heFT := turnPair_mono eF heF
  have hwFT := turnPair_weak eF hwF
  have hdw : (d : ℕ) < w + 1 := d.2
  -- the entries of the window blocks
  have eP : (HeadBoard.ofWindow heF hwF D.hF D.hws D.cF1 D.cF2).L 0 d =
      Operators.blk D.LF s s (w + 1) 0 d := rfl
  have eT : (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
      (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 d =
      Operators.blk (antiT D.LF) s s (w + 1) 0 d := rfl
  have vP : ∀ y : Fin (w + 1), (d : ℕ) < y → Operators.blk D.LF s s (w + 1) 0 y = 0 := fun y hy =>
    (habove y hy).1
  have vT : ∀ y : Fin (w + 1), (d : ℕ) < y → Operators.blk (antiT D.LF) s s (w + 1) 0 y = 0 := fun y hy =>
    (habove y hy).2
  have noP : ∀ d', (d : ℕ) < d' → d' ≤ w → ¬ ReadSig D.LF s d' := by
    intro d' h1 h2 hR
    have := hR.2
    rw [← blk_row0_eq_corner D.LF s w d' (by omega)] at this
    exact this (vP ⟨d', by omega⟩ h1)
  have noT : ∀ d', (d : ℕ) < d' → d' ≤ w → ¬ ReadSig (antiT D.LF) s d' := by
    intro d' h1 h2 hR
    have := hR.2
    rw [← blk_row0_eq_corner (antiT D.LF) s w d' (by omega)] at this
    exact this (vT ⟨d', by omega⟩ h1)
  have hneP : Operators.blk D.LF s s (w + 1) 0 d ≠ 0 := by rw [← eP]; exact hne
  have hneT : Operators.blk (antiT D.LF) s s (w + 1) 0 d ≠ 0 := by
    rw [← eT, ← hdd]; exact hne
  have rP := (row0_ne_zero_iff_readSig heF hwF D.hF D.cF1 D.cF2 hd0 hdw noP).mp hneP
  have rT := (row0_ne_zero_iff_readSig heFT hwFT hF2 D.cG1 D.cG2 hd0 hdw noT).mp hneT
  refine ⟨d, hd0, by omega, rP, rT, ?_, fun y hy1 hy2 => ⟨?_, ?_⟩⟩
  · rw [← blk_row0_eq_corner D.LF s w d hdw, ← blk_row0_eq_corner (antiT D.LF) s w d hdw, ← eP, ← eT]
    exact hdd
  · rw [← blk_row0_eq_corner D.LF s w y (by omega)]; exact vP ⟨y, by omega⟩ hy1
  · rw [← blk_row0_eq_corner (antiT D.LF) s w y (by omega)]; exact vT ⟨y, by omega⟩ hy1

end SkewRestorationClock.Cell
