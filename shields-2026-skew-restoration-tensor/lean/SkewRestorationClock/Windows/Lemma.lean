/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/Lemma.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Windows.Statement

/-!
# The assembly of `lem:windows`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "All large intervals on `H` open on the pitch grid and close at phase `w`.  Their
first and last `p`-diagonal windows agree in order with those of `H`.  In particular the inners of
all the noncell charts and the cell components themselves are a single literal diagram `K` up to
translation."

A large interval `Y` of the mate `H` is a connected diagram.  `OpensOnGridClosesAtPhase` is the
first clause: `Y` begins `j p` diagonals after `H` and has span `t p + w`.  `WindowsAgree` is the
second clause.  Each large `Y` carries an inner `inner Y`, a connected diagram of span `p + w`: the
inner of its chart, or `Y` itself for a cell component.  The inner agrees in its windows with `Y`
(for a composite, `windowsAgree_compose` of `Windows.Inner`; for a cell component, reflexivity).
`windows_inner_unique` is the third clause: given the second, any two inners are translates of each
other.  The second clause is the input `hwin`; the first is `Windows.Phase`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Words

/-- **The first clause**: the interval opens on the pitch grid and closes at phase `w`. -/
def OpensOnGridClosesAtPhase (p w : ℕ) (H Y : Diagram) : Prop :=
  ∃ j t : ℕ, minContent Y = minContent H + (j * p : ℕ) ∧ span Y = t * p + w

theorem WindowsAgree.refl (p : ℕ) (Y : Diagram) : WindowsAgree p Y Y :=
  ⟨⟨0, by ext x; simp [mem_translate]⟩, ⟨0, by ext x; simp [mem_translate]⟩⟩

/-- **`lem:windows`, the third clause**: the inners of all large intervals are translates of one
diagram `K`.  `hwin` is the second clause; `hin` says that the inner of each large interval is a
connected diagram of span `p + w` agreeing with it in its windows. -/
theorem windows_inner_unique {p w : ℕ} (hw : w < p) {H : Diagram} {large : Set Diagram}
    (inner : Diagram → Diagram) (hwin : ∀ Y ∈ large, WindowsAgree p Y H)
    (hin : ∀ Y ∈ large, IsConnectedSkew (inner Y) ∧ span (inner Y) = p + w ∧
      WindowsAgree p (inner Y) Y) {Y₁ Y₂ : Diagram} (h₁ : Y₁ ∈ large) (h₂ : Y₂ ∈ large) :
    ∃ u, inner Y₂ = translate u (inner Y₁) := by
  obtain ⟨c₁, s₁, a₁⟩ := hin Y₁ h₁
  obtain ⟨c₂, s₂, a₂⟩ := hin Y₂ h₂
  exact eq_translate_of_windowsAgree c₁ c₂ hw s₁ s₂ (a₁.trans (hwin Y₁ h₁))
    (a₂.trans (hwin Y₂ h₂)) 

end SkewRestorationClock.Windows
