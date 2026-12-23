/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Statements/FiberNew.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Statements.Headline

/-!
# `thm:fiber`, without the lower joint package

Formalizes `shields-2026-skew-restoration-clock.tex`, «Introduction» (`sec:intro`, `thm:fiber`):
"Let `F = D ∘_ω E` be a proper legal source-minimal chart of pitch `p`.  The connected Schur class
of `F` is `𝓕(ω, s_D)`.  For every connected `H` with `s_H = s_F`, the inner of any proper legal
pitch-`p` chart of `H` is a translate of `E` or `E*`.  Both factors of the prescribed presentation
have area between two and `|F| - 1`."

`ThmFiberNew` is the statement: three conjuncts, the class equals the fiber, the inner of every
proper legal pitch-`p` chart of a connected Schur mate is a translate of `E` or of its half-turn,
and the areas of the two factors.  It has no hypothesis on a lower area.

Sorry-free.
-/

namespace SkewRestorationClock

open SkewGluing

/-- **`thm:fiber`.**  Let `F = D ∘_ω E` be a proper legal source-minimal chart of pitch `p`.  The
connected Schur class of `F` (read up to translation) is the prescribed marked fiber
`𝓕(ω, s_D)`.  For every connected `H` with `s_H = s_F`, the inner of any proper legal pitch-`p`
chart of `H` is a translate of `E` or of `E*`.  Both factors have area between two and
`|F| - 1`. -/
def ThmFiberNew : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsSourceMinimal F →
    {H | connectedClass (cellSchur F) H} = markedFiber χ.ω (cellSchur χ.D) ∧
    (∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F →
      ∀ χ' : Chart, IsProperLegalOfPitch χ' p → χ'.IsChartOf H →
        ∃ t : ℤ × ℤ, χ'.ω.E = translate t χ.ω.E ∨ χ'.ω.E = translate t (rotate χ.ω.E)) ∧
    (2 ≤ χ.D.card ∧ χ.D.card < F.card ∧ 2 ≤ χ.ω.E.card ∧ χ.ω.E.card < F.card)

end SkewRestorationClock
