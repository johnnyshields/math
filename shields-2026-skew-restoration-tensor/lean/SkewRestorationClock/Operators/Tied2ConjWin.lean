/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2ConjWin.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.ConjWindow
import SkewRestorationClock.Operators.WindowProfile
import SkewRestorationClock.Operators.HeadsSrcCorner

/-!
# The conjugate of a spanning window

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): the rows of the leading window are the columns of the conjugate board.

If the window `[a, a + w]` of a board with selection `(C, I)` is the full padded inverse of a profile
`P` of span `w` and the selection `(Cc, Ic)` of a second board is the conjugate selection
(`hrelC`, `hrelI`), then the window selection of the second board is that of `conjProfile P`, and its
window block, when the window is cut, is the full padded inverse of `conjProfile P`
(`conj_win_head`).  `conj_win_corner` is the value of the corner of that block, `χ⁻¹` of the conjugate
profile.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **The window selection and window block of a conjugate board.** -/
theorem conj_win_head {k k' m a w n : ℕ} (P : Profile n) (hs : Prof.span P = w) (hw0 : 0 < w)
    (hw : a + (w + 1) ≤ k + 1) (hwc : a + (w + 1) ≤ k' + 1) (ha1 : 1 ≤ a)
    (hbm : a + (w + 1) ≤ m) {C I : Finset (Fin (k + 1))} {Cc Ic : Finset (Fin (k' + 1))}
    (hCs : winSel a w hw C = insert 0 (Prof.selC P w))
    (hIs : winSel a w hw I = insert (Fin.last w) (Prof.selI P w))
    (hrelC : ∀ y : ℕ, y ∈ natSet Cc ↔ 1 ≤ y ∧ y + 1 ≤ m ∧ y ∉ natSet I)
    (hrelI : ∀ y : ℕ, y ∈ natSet Ic ↔ 1 ≤ y ∧ y + 1 ≤ m ∧ y ∉ natSet C)
    {Lc : Matrix (Fin (k' + 1)) (Fin (k' + 1)) LambdaField}
    (hLc : IsPaddedInverse (mulMat k' jtSeries) Lc Cc Ic) (c1 : IsCut Lc a)
    (c2 : IsCut Lc (a + (w + 1))) :
    winSel a w hwc Cc = insert 0 (Prof.selC (conjProfile P) w) ∧
      winSel a w hwc Ic = insert (Fin.last w) (Prof.selI (conjProfile P) w) ∧
      ∃ h : Prof.span (conjProfile P) = w,
        blk Lc a a (w + 1) = h ▸ Prof.fullPaddedInverse (conjProfile P) := by
  have hspQP : Prof.span (conjProfile P) = w := by
    have : Prof.span (conjProfile P) = Prof.span P := (isConjOf_conjProfile P).2.2
    omega
  have hCsc : winSel a w hwc Cc = insert 0 (Prof.selC (conjProfile P) w) :=
    win_conj_C P hs hw0 hw hwc ha1 hbm hIs hrelC
  have hIsc : winSel a w hwc Ic = insert (Fin.last w) (Prof.selI (conjProfile P) w) :=
    win_conj_I P hs hw0 hw hwc ha1 hbm hCs hrelI
  refine ⟨hCsc, hIsc, hspQP, ?_⟩
  have hb := isPaddedInverse_blk hLc hwc c1 c2
  have hb' : IsPaddedInverse (mulMat w jtSeries) (blk Lc a a (w + 1))
      (insert 0 (Prof.selC (conjProfile P) w))
      (insert (Fin.last w) (Prof.selI (conjProfile P) w)) := by
    rw [← hCsc, ← hIsc]; exact hb
  exact padded_unique hb' (full_window_data (conjProfile P) hspQP)

/-- **The corner of the window block of a conjugate board** is `χ⁻¹` of the conjugate profile. -/
theorem conj_win_corner {k' a w n : ℕ} (P : Profile n) (hspQP : Prof.span (conjProfile P) = w)
    {Lc : Matrix (Fin (k' + 1)) (Fin (k' + 1)) LambdaField}
    (hb : blk Lc a a (w + 1) = hspQP ▸ Prof.fullPaddedInverse (conjProfile P)) :
    blk Lc a a (w + 1) 0 (Fin.last w) =
      (coeff w (valueV w (hspQP ▸ Prof.properPaddedInverse (conjProfile P)) jtSeries))⁻¹ :=
  corner_of_spanning hb

end SkewRestorationClock.Operators
