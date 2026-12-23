/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionAll.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.FreeActionCombined
import SkewRestorationClock.Grid.FreeActionCell

/-!
# `lem:free-action` for `a ∈ {1, t}` with the one-cell case

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, first sentence).

`lem_free_action_all` is `lem_free_action` with the one-cell case `t = 1` supplied by
`lem_free_action_cell` (every legal mark, both readings of the windows); `lem_free_action_fwd` is the
version with the forward windows.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows SkewRestorationClock.Ribbon

theorem lem_free_action_fwd {r p w M a : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (ha : a = 1 ∨ a * p + w = B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (hKwin : WindowsAgree p χ.ω.E P₂.cells)
    (hfree : ∀ a₀ l, LargeComp P₂ p w a₀ l → ¬ (a₀ ≤ a ∧ a ≤ a₀ + l)) :
    FreeHeadAction P₂ p M a w := by
  refine lem_free_action hS hχ hch hper hwid hspD h0 hl ha hIH (Or.inl hKwin) hfree ?_
  intro hc
  obtain ⟨-, -, -, hp2, -⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  have ha1 : a = 1 := by
    rcases ha with h | h
    · exact h
    · have : a * p = 1 * p := by omega
      exact Nat.eq_of_mul_eq_mul_right (by omega) this
  subst ha1
  exact lem_free_action_cell hS hχ hch hper hwid hspD h0 hl hc hIH (Or.inl hKwin) hfree

/-- **`lem:free-action`, first sentence, for `a ∈ {1, t}`, with both mark readings for `t ≥ 2`.**
Either reading of the windows (`hwin`) suffices in every case. -/
theorem lem_free_action_all {r p w M a : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (ha : a = 1 ∨ a * p + w = B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (hwin : WindowsAgree p χ.ω.E P₂.cells ∨
      (WindowsAgree p χ.ω.rotate.E P₂.cells ∧ WindowsAgree p χ.ω.E P₂.rotate.cells))
    (hfree : ∀ a₀ l, LargeComp P₂ p w a₀ l → ¬ (a₀ ≤ a ∧ a ≤ a₀ + l)) :
    FreeHeadAction P₂ p M a w := by
  refine lem_free_action hS hχ hch hper hwid hspD h0 hl ha hIH hwin hfree ?_
  intro hc
  obtain ⟨-, -, -, hp2, -⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  have ha1 : a = 1 := by
    rcases ha with h | h
    · exact h
    · have : a * p = 1 * p := by omega
      exact Nat.eq_of_mul_eq_mul_right (by omega) this
  subst ha1
  exact lem_free_action_cell hS hχ hch hper hwid hspD h0 hl hc hIH hwin hfree

end SkewRestorationClock.Grid
