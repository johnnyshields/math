/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2WinCutsConj.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2RowsInit

/-!
# The cuts of the conjugate boards from the cuts of the boards

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): the rows of a window are the columns of the conjugate board.

`winCuts_conj`: the four boards of `PF`, `PH` have cuts at `a` and `b` iff the four boards of the
conjugate profiles do (a cut of the proper board is the height `1` of the word, and the conjugate has
the same heights, `heightB_conj_iff`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **`WinCuts` of the conjugate pair from `WinCuts` of the pair.** -/
theorem winCuts_conj {r r' s s' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (QF : Profile (s + 1)) (QH : Profile (s' + 1)) (hQF : IsConjOf QF PF)
    (hS : PF.schur = PH.schur) (hSc : QF.schur = QH.schur) (hm : Prof.span PH = Prof.span PF)
    (hmc : Prof.span QH = Prof.span QF) {a b : ℕ} (ha : a = 0 ∨ (1 ≤ a ∧ a ≤ Prof.span PF))
    (hb1 : 1 ≤ b) (hb : b ≤ Prof.span PF) (h : WinCuts PF PH hm a b) : WinCuts QF QH hmc a b := by
  have hspF : Prof.span QF = Prof.span PF := hQF.2.2
  obtain ⟨⟨ca, cb, caa, cba⟩, -⟩ := id h
  obtain ⟨hb1', hb2'⟩ := heights_of_cut4 PF hb1 hb cb cba
  have cj : ∀ q, q < Prof.span PF → (heightB QF.cells q = 1 ↔ heightB PF.cells q = 1) := fun q hq =>
    heightB_conj_iff hQF hq
  refine winCuts_of_heights QF QH hSc hmc ?_ ⟨hb1, by omega, (cj _ (by omega)).mpr hb1', ?_⟩
  · rcases ha with rfl | ⟨ha1, ha2⟩
    · exact Or.inl rfl
    · obtain ⟨ha1', ha2'⟩ := heights_of_cut4 PF ha1 ha2 ca caa
      exact Or.inr ⟨ha1, by omega, (cj _ (by omega)).mpr ha1', by
        rw [hspF]; exact (cj _ (by omega)).mpr ha2'⟩
  · rw [hspF]; exact (cj _ (by omega)).mpr hb2'

end SkewRestorationClock.Operators
