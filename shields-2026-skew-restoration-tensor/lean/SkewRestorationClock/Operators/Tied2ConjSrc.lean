/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2ConjSrc.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2Eq
import SkewRestorationClock.Operators.ConjIncl
import SkewRestorationClock.Operators.TiedMiddleSource

/-!
# Stationary source windows pass to the conjugate board

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "In each source read the leading interval is stationary at sites
`1, …, M`."

`conj_winSel_eq`: two windows of a board with the same selection have the same window selections on
any conjugate board.  `sourceResidueRowB_congr`: the residue condition `SourceResidueRowB` depends on
the board only through the principal blocks of the window, so two windows with the same principal
blocks (`blk_eq_of_winSel`) satisfy it together.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **Equal window selections pass to the conjugate selection.** -/
theorem conj_winSel_eq {k k' m a b w : ℕ} (hwa : a + (w + 1) ≤ k + 1) (hwb : b + (w + 1) ≤ k + 1)
    (hwac : a + (w + 1) ≤ k' + 1) (hwbc : b + (w + 1) ≤ k' + 1) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (ham : a + (w + 1) ≤ m) (hbm : b + (w + 1) ≤ m) {S : Finset (Fin (k + 1))}
    {Sc : Finset (Fin (k' + 1))}
    (hrel : ∀ y : ℕ, y ∈ natSet Sc ↔ 1 ≤ y ∧ y + 1 ≤ m ∧ y ∉ natSet S)
    (h : winSel a w hwa S = winSel b w hwb S) :
    winSel a w hwac Sc = winSel b w hwbc Sc := by
  ext x
  have hx := x.2
  have e1 : x ∈ winSel a w hwa S ↔ x ∈ winSel b w hwb S := by rw [h]
  rw [mem_winSel_iff, mem_winSel_iff] at e1
  rw [mem_winSel_iff, mem_winSel_iff, hrel, hrel]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by omega, by omega, fun h4 => h3 (e1.mpr h4)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by omega, by omega, fun h4 => h3 (e1.mp h4)⟩

/-- **The source residue condition at two windows with the same principal blocks.** -/
theorem sourceResidueRowB_congr {m a b w : ℕ}
    {LF : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} (ι : LambdaField →+* LaurentSeries KK)
    (h1 : blk LF a a (w + 1) = blk LF b b (w + 1))
    (h2 : blk (antiT LF) a a (w + 1) = blk (antiT LF) b b (w + 1))
    (h : SourceResidueRowB LF a w ι) : SourceResidueRowB LF b w ι := by
  unfold SourceResidueRowB at h ⊢
  rw [← h1, ← h2]
  exact h

end SkewRestorationClock.Operators
