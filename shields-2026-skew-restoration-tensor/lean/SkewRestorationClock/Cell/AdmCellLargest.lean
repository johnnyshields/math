/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/AdmCellLargest.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.AdmCellMain
import SkewRestorationClock.Cell.FreeStopChartSig

/-!
# The greatest signature at the first window from the first rows of the source heads

Formalizes `shields-2026-skew-restoration-clock.tex`, «Heads» (nonspanning heads) and
`prop:admission`: the greatest beginning span of the first rows of the two source heads.

`largestOnceAt_of_src`: if the bare first rows of the two source heads at the window `s` vanish above
`d` (`SrcAbove`) and differ at `d` (`SrcDiffer`), `0 < d`, then a greatest signature of span `d`
occurs exactly once at the window `s` of the pair of reads (`LargestOnceAt`).  A larger signature
would put a nonzero corner into a block of the first row above `d`; at `d` one of the two first rows is
nonzero, which is a signature (`row0_ne_zero_iff_readSig`); if both reads had it with equal corners the
two first rows would agree at `d`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon PowerSeries Matrix

theorem largestOnceAt_of_src {m w s : ℕ} (D : EnterBoardData m w s) {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : D.CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ))
    (d : Fin (w + 1)) (hd0 : 0 < (d : ℕ)) (hA : SrcAbove D heF hwF d) (hD : SrcDiffer D heF hwF d) :
    LargestOnceAt D.LF (antiT D.LF) s w d := by
  obtain ⟨hL', h0', hl'⟩ := board_antiT D.hF D.h0F D.hlastF
  have hP : Operators.blk D.LF s s (w + 1) 0 d ≠ Operators.blk (antiT D.LF) s s (w + 1) 0 d := hD
  have hno : ∀ d' : ℕ, (d : ℕ) < d' → d' ≤ w → ¬ ReadSig D.LF s d' ∧ ¬ ReadSig (antiT D.LF) s d' := by
    intro d' h1 h2
    obtain ⟨a1, a2⟩ := hA ⟨d', by omega⟩ h1
    have b1 : Operators.blk D.LF s s (w + 1) 0 ⟨d', by omega⟩ = 0 := a1
    have b2 : Operators.blk (antiT D.LF) s s (w + 1) 0 ⟨d', by omega⟩ = 0 := a2
    rw [blk_row0_eq_corner _ s w d' (by omega)] at b1 b2
    exact ⟨fun h => h.2 b1, fun h => h.2 b2⟩
  have hnoP : ∀ d' : ℕ, (d : ℕ) < d' → d' ≤ w → ¬ ReadSig D.LF s d' := fun d' a b => (hno d' a b).1
  have hnoM : ∀ d' : ℕ, (d : ℕ) < d' → d' ≤ w → ¬ ReadSig (antiT D.LF) s d' := fun d' a b => (hno d' a b).2
  have iP := row0_ne_zero_iff_readSig heF hwF D.hF D.cF1 D.cF2 hd0 d.2 hnoP
  have iM := row0_ne_zero_iff_readSig (turnPair_mono eF heF) (turnPair_weak eF hwF) hL' D.cG1 D.cG2
    hd0 d.2 hnoM
  have hP' : Operators.blk D.LF s s (w + 1) 0 ⟨d, d.2⟩ ≠
      Operators.blk (antiT D.LF) s s (w + 1) 0 ⟨d, d.2⟩ := hP
  refine ⟨hd0, by have := d.2; omega, ?_, hno, ?_⟩
  · by_cases hz : Operators.blk D.LF s s (w + 1) 0 ⟨d, d.2⟩ = 0
    · right
      apply iM.mp
      intro h0
      exact hP' (hz.trans h0.symm)
    · exact Or.inl (iP.mp hz)
  · rintro ⟨-, -, hc⟩
    rw [← blk_row0_eq_corner _ s w d d.2, ← blk_row0_eq_corner _ s w d d.2] at hc
    exact hP' hc

end SkewRestorationClock.Cell
