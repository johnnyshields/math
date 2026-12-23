/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TotalsFor.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.UniqFirstInputs

/-!
# The totals of the mate as a hypothesis on a pair of profiles

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`: "Only the total `m + 1` need agree with the owning initial cap at this point.").

`HTot P₁ P₂ hspan p w` and `HTotU P₁ P₂ hspan p w` are the hypotheses `hTot` and `hTotU` of the
first-words chain (`prop_admission_two_free_cases_first`, `uniqueEndDiag_unit_closed_first`, ...), for the
source `P₁` and the mate `P₂`: for every board data `D` with `D.LF` the proper board of the source and
`D.LH` that of the mate, every weak pairing `eF` of the source, `MateTotals D heF hwF' d c` (resp.
`MateTotalsUnit D heF hwF'`).  Both carry the premise of the branch inside `MateTotals`: the first head of
the source starts the color at the local position `0` in exactly one of its two reads (resp. the first
rows of the two source heads differ at `(0, 0)`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows

/-- **`hTot` of the first-words chain for a source and a mate.** -/
def HTot {r : ℕ} (P₁ P₂ : Profile (r + 1)) (hspan : Prof.span P₂ = Prof.span P₁) (p w : ℕ) : Prop :=
  ∀ (D : EnterBoardData (Prof.span P₁) w p), D.LF = Prof.properPaddedInverse P₁ →
    D.LH = castBoard P₂ hspan → ∀ {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
      ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
    (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
      ((eF c : Fin (Prof.span P₁ + 1)) : ℕ)) (d c : ℕ), 0 < d → c + d = w →
    MateTotals D heF hwF' d c

/-- **`hTotU` of the first-words chain for a source and a mate.** -/
def HTotU {r : ℕ} (P₁ P₂ : Profile (r + 1)) (hspan : Prof.span P₂ = Prof.span P₁) (p w : ℕ) : Prop :=
  ∀ (D : EnterBoardData (Prof.span P₁) w p), D.LF = Prof.properPaddedInverse P₁ →
    D.LH = castBoard P₂ hspan → ∀ {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
      ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
    (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
      ((eF c : Fin (Prof.span P₁ + 1)) : ℕ)), MateTotalsUnit D heF hwF'

end SkewRestorationClock.Cell
