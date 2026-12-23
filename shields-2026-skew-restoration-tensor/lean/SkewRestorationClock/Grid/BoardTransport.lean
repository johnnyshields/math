/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/BoardTransport.lean (dependency closure of the cell admission)
import SkewRestorationClock.Grid.PrivateBitsChain

/-!
# The selection of a padded inverse is determined by the matrix

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`eq:flags`: `(L M_𝓗)_{jj} = [j ∈ C]`, `(M_𝓗 L)_{jj} = [j ∈ I]`).

By `eq:flags` the sets `C`, `I` of a padded inverse `L` of `M` are read off the diagonals of
`L M` and `M L`, so a padded inverse determines its selection (`IsPaddedInverse.sel_unique`).  The
board returned by an existential statement (as in `Ribbon.chart_private_flags`) for the proper
padded inverse of a profile therefore has the selection `properCol`, `properRow`
(`privateWindowsStationary_of_board`): the stationarity of its windows is
`PrivateWindowsStationary`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon

section Unique

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n] {M L : Matrix n n K}
  {C I C' I' : Finset n}

/-- **A padded inverse determines its selection.** -/
theorem IsPaddedInverse.sel_unique (h : IsPaddedInverse M L C I) (h' : IsPaddedInverse M L C' I') :
    C = C' ∧ I = I' := by
  constructor
  · ext j
    have e := (h.flags_left j).symm.trans (h'.flags_left j)
    by_cases hj : j ∈ C <;> by_cases hj' : j ∈ C' <;> simp_all
  · ext j
    have e := (h.flags_right j).symm.trans (h'.flags_right j)
    by_cases hj : j ∈ I <;> by_cases hj' : j ∈ I' <;> simp_all

end Unique

/-- **The windows of the returned board are the windows of the proper padded inverse.**  If a board
`hm ▸ L_P` with selection `(CH, IH)` has stationary private windows, so does the proper padded
inverse of the profile: `PrivateWindowsStationary P p w M`. -/
theorem privateWindowsStationary_of_board {n : ℕ} (P : Profile n) {m : ℕ} (hm : Prof.span P = m)
    {CH IH : Finset (Fin (m + 1))}
    (hH : IsPaddedInverse (mulMat m jtSeries) (hm ▸ Prof.properPaddedInverse P) CH IH)
    (p w M : ℕ)
    (hstat : ∀ i, i + 1 < M → ∀ (hw1 : (w + 1) + i * p + (p - w - 2 + 1) ≤ m + 1)
      (hw2 : (w + 1) + (i + 1) * p + (p - w - 2 + 1) ≤ m + 1),
      winSel ((w + 1) + (i + 1) * p) (p - w - 2) hw2 CH =
          winSel ((w + 1) + i * p) (p - w - 2) hw1 CH ∧
        winSel ((w + 1) + (i + 1) * p) (p - w - 2) hw2 IH =
          winSel ((w + 1) + i * p) (p - w - 2) hw1 IH) :
    PrivateWindowsStationary P p w M := by
  subst hm
  obtain ⟨hC, hI⟩ := IsPaddedInverse.sel_unique (Prof.isPaddedInverse_properPaddedInverse P) hH
  subst hC hI
  exact hstat

end SkewRestorationClock.Grid
