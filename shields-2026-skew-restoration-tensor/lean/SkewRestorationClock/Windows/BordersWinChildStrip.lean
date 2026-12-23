/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinChildStrip.lean (dependency closure of the cell admission)
import SkewRestorationClock.Windows.BordersWinIdent
import SkewRestorationClock.Grid.BorderEnds

/-!
# The turned input of a child of the mate has the strip shape

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`) and the strip formula (`eq:strip`) for the turned board of the component `ω ∘ A`.

`Setting.childTurned_strip`: let the component `k` of the mate (`compProfile (O₂.flags.comp k _)`) be
the profile of `ω ∘ A`, `A` a connected outer of span `m` with `n ≤ m p`, `R` a connected row outer
of span `N ≥ m`.  Then for every board `LY` of the occurrence (`IsChildBoard O₂.mate k LY CY IY`)
and `j < n`, `[z^j] U_{LY^*} = [z^j] U_{ω ∘ R}^* · l'(z^p)` with one `l'` for all `LY`
(`Strip.strip_formula_turned`).  It is the `hchild` shape of `Grid.borderData_of_strips`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words PowerSeries

variable {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

namespace Setting

variable (S : Setting p w s f P₁ P₂)

/-- **The turned input of a child of the mate has the strip shape below `n`.** -/
theorem childTurned_strip {ω : MarkedInner} {R A : Diagram} {N m n s₁ t₁ : ℕ}
    {Hc' l' : LambdaField⟦X⟧} (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hR : IsConnectedSkew R) (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hph' : ω.rotate.HasPhases s₁ t₁)
    (hσ' : coeff s₁ (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) ≠ 0)
    (hHc' : ∀ i, coeff i Hc' = coeff (i * p + s₁)
        (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) /
      coeff s₁ (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)))
    (hA : IsConnectedSkew A) (hspA : span A = m) (hmN : m ≤ N) (hnm : n ≤ m * p)
    (hl0 : coeff 0 l' = 1)
    (hlY : ∀ j, 1 ≤ j → j < m → wordY (rotate A) j = 0 → coeff j l' = 0)
    (hlX : ∀ j, j < m → wordX (rotate A) j = 1 → coeff j (Hc' * l') = 0)
    {k : ℕ} (hk : k < S.O₂.r)
    (hcp : cellProfile (ω.compose A) = ⟨_, compProfile (S.O₂.flags.comp k hk)⟩)
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (hY : IsChildBoard S.O₂.mate k LY CY IY) :
    ∀ j, j < n → coeff j (unitU s (antiT LY) jtSeries) =
      coeff j (unitU (Prof.span (cellProfile (ω.compose R)).2) (antiT (bdL (ω.compose R)))
        jtSeries * gridExpand p l') := by
  intro j hj
  have e2 := strip_formula_turned hω hp hf hph' hA hR hspA hspR hmN hRrow hσ' hHc' hl0 hlY hlX
    j (lt_of_lt_of_le hj hnm)
  rw [(childBoard_unitU S.O₂ hk hY).2,
    Domino.unitU_rotate (compProfile (S.O₂.flags.comp k hk)), ← turnedU_of_cellProfile hcp]
  exact e2

end Setting

end SkewRestorationClock.Windows
