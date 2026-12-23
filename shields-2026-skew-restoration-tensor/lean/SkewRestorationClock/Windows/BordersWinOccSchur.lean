/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinOccSchur.lean (dependency closure of the cell admission)
import SkewRestorationClock.Windows.BordersWinSchur

/-!
# The Schur functions of the occurrences of source and mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): the occurrences of the large prime `f` in the source and the mate are components
with the same Schur function.

`cellSchur_comp_occ`: the Schur function of the diagram of an occurrence of `f` is `ε f` with
`ε` a unit of `ℤ` (`compProfile_schur_occ`).  `cellSchur_comp_eq_iff`: the occurrences of the source
and the mate have equal Schur functions exactly when their signs agree (`f ≠ 0`).  The signs agree
when the Schur function of a diagram is a positive multiple of a fixed element; that positivity is
not part of a `Setting`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words

variable {n₁ n₂ : ℕ} {f : Lambda} {s : ℕ}

/-- **The Schur function of the diagram of an occurrence is `ε f`.** -/
theorem cellSchur_comp_occ {P : Profile n₁} (O : ProfileOcc P f s) {k : ℕ} (hk : k < O.r) :
    ∃ ε : ℤˣ, cellSchur (compProfile (O.flags.comp k hk)).cells = ((ε : ℤ) : Lambda) * f := by
  obtain ⟨ε, h⟩ := compProfile_schur_occ O hk
  exact ⟨ε, by rw [cellSchur_cells]; exact h⟩

/-- **Two occurrences of `f` have equal Schur functions exactly when their signs agree.** -/
theorem cellSchur_comp_eq_iff (hf : f ≠ 0) {P₁ : Profile n₁} {P₂ : Profile n₂}
    (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s) {k₁ k₂ : ℕ} (h₁ : k₁ < O₁.r)
    (h₂ : k₂ < O₂.r) :
    (∃ ε : ℤˣ, cellSchur (compProfile (O₁.flags.comp k₁ h₁)).cells = ((ε : ℤ) : Lambda) * f ∧
        cellSchur (compProfile (O₂.flags.comp k₂ h₂)).cells = ((ε : ℤ) : Lambda) * f) ↔
      cellSchur (compProfile (O₁.flags.comp k₁ h₁)).cells =
        cellSchur (compProfile (O₂.flags.comp k₂ h₂)).cells := by
  obtain ⟨ε₁, e₁⟩ := cellSchur_comp_occ O₁ h₁
  obtain ⟨ε₂, e₂⟩ := cellSchur_comp_occ O₂ h₂
  constructor
  · rintro ⟨ε, a, b⟩; rw [a, b]
  · intro h
    rw [e₁, e₂] at h
    have h' : (((ε₁ : ℤ) : Lambda) - ((ε₂ : ℤ) : Lambda)) * f = 0 := by rw [sub_mul]; linear_combination h
    have : ((ε₁ : ℤ) : Lambda) = ((ε₂ : ℤ) : Lambda) := by
      rcases mul_eq_zero.1 h' with h0 | h0
      · exact sub_eq_zero.1 h0
      · exact absurd h0 hf
    have hε : ε₁ = ε₂ := by
      apply Units.ext
      exact_mod_cast this
    subst hε
    exact ⟨ε₁, e₁, e₂⟩

end SkewRestorationClock.Windows
