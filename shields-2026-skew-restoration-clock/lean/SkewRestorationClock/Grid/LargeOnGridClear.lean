/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Strip.WordsGridBase
import SkewRestorationClock.Grid.LargeOnGridComposite

/-!
# `LargeOnGrid` of the mate of a composite source from the clearance of the heights

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof) and «Whole components and the two end windows» (`lem:windows`,
first clause).

`largeOnGrid_of_clear` is `largeOnGrid_of_gridBase` with the hypothesis `GridBase` replaced by
`Strip.HeadClear` (the head phases `r < w` of the interior blocks have height at least `2`) and
`Strip.PrivateClear` (the private phases `w < r < p - 1` of the interior blocks have height at
least `2`) of the composite `ω ∘ D`.  Neither follows from the legality of `ω`
(`Grid.not_gridBase_row`).  `Strip.privateClear_of_inner` gives `PrivateClear` when the inner has
height at least `2` at every phase `w < r < p - 1`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Windows

theorem largeOnGrid_of_clear {n₂ p w m : ℕ} {P₁ : Profile (m + 1)} {P₂ : Profile n₂}
    {ω : SkewGluing.MarkedInner} (hω : ω.IsLegal) (hper : ω.period = p) (hwid : ω.width = w)
    {D : SkewGluing.Diagram} (hD : SkewGluing.IsConnectedSkew D) (hcard : 2 ≤ D.card)
    (hcells : P₁.cells = ω.compose D) (hp2 : 2 ≤ p) (hw : w < p) (hM : P₁.schur = P₂.schur)
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det)
    {M : ℕ} (hspD : span D = M) (hH : Strip.HeadClear (ω.compose D) p w M)
    (hC : Strip.PrivateClear (ω.compose D) p w M) :
    LargeOnGrid P₂ p w :=
  largeOnGrid_of_gridBase hω hper hwid hD hcard hcells hp2 hw hM hP hspD
    (hwid ▸ Strip.gridBase_of_clear (by omega) hw hH hC)

end SkewRestorationClock.Grid
