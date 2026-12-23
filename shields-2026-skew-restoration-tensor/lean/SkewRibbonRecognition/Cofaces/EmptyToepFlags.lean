-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/EmptyToepFlags.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/EmptyToepFlags.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/EmptyToepFlags.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.TwoCopyComparison
import SkewRibbonRecognition.Cofaces.ToepLanding

/-!
# The flags of `Z = Row₂ ∘_μ J` at an empty finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`, empty finer:
with `v = s = t = 0` the flags of `Z` are `X_Z = I ⊔ (r + I) ⊔ {2r}` and
`Y_Z = {0} ⊔ C ⊔ (r + C)`, where `I = X_J ∩ (0, r)` and `C = Y_J ∩ (0, r)`.

* `empty_betaX_twoCopy`, `empty_betaY_twoCopy`: the flags, by membership.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

variable {μ : MarkedInner}

section Flags

variable (hμ : μ.IsLegal) (hW : μ.W = ∅)
include hμ hW

theorem empty_words :
    μ.case = .a ∧ μ.width = 0 ∧ μ.HasPhases μ.width 0 ∧ (span μ.E : ℤ) = μ.period ∧
      1 ≤ μ.period := by
  have he : μ.IsLegalEmpty := ⟨hμ, hW⟩
  have hw0 : μ.width = 0 := width_zero_of_empty hW
  have h1 := he.span_eq
  have h2 := hμ.period_pos
  refine ⟨he.case_a, hw0, Or.inl ⟨hW, by rw [hw0]; rfl, rfl⟩, ?_, by omega⟩
  omega

/-- **The row flag of `Z` at an empty finer.** -/
theorem empty_betaX_twoCopy (k : ℤ) :
    k ∈ betaX (twoCopy μ) ↔ k ∈ ordBm μ ∨ k - μ.period ∈ ordBm μ ∨ k = 2 * μ.period := by
  obtain ⟨hca, hw0, hph, hsp, hr⟩ := empty_words hμ hW
  have hZ : IsConnectedSkew (twoCopy μ) := hμ.isConnectedSkew_compose row2_connected
  have hspZ : (span (twoCopy μ) : ℤ) = 2 * μ.period + μ.width := by
    unfold twoCopy; rw [MarkedInner.span_compose row2_connected hμ, span_row2]
  have hXr : Xw μ.E μ.period = 1 := by
    have := Xw_span (P := μ.E) (by omega); rwa [hsp] at this
  rw [mem_betaX_iff_Xw hZ, hspZ, hw0]
  simp only [mem_ordBm, hw0]
  constructor
  · rintro ⟨h1, h2, hx⟩
    rw [Comparison.Xw_twoCopy hμ hca hph (by omega) (by omega)] at hx
    by_cases hkr : k ≤ μ.period
    · rw [if_pos hkr] at hx
      by_cases hk : k = μ.period
      · rw [if_pos (by omega)] at hx; omega
      · rw [if_neg (by omega)] at hx
        exact Or.inl ⟨⟨by omega, by omega⟩, hx⟩
    · rw [if_neg hkr] at hx
      by_cases hk : k - μ.period < μ.period
      · exact Or.inr (Or.inl ⟨⟨by omega, hk⟩, hx⟩)
      · exact Or.inr (Or.inr (by omega))
  · intro h
    rcases h with ⟨⟨h1, h2⟩, hx⟩ | ⟨⟨h1, h2⟩, hx⟩ | h
    · refine ⟨by omega, by omega, ?_⟩
      rw [Comparison.Xw_twoCopy hμ hca hph (by omega) (by omega), if_pos (by omega),
        if_neg (by omega)]
      exact hx
    · refine ⟨by omega, by omega, ?_⟩
      rw [Comparison.Xw_twoCopy hμ hca hph (by omega) (by omega), if_neg (by omega)]
      exact hx
    · refine ⟨by omega, by omega, ?_⟩
      rw [Comparison.Xw_twoCopy hμ hca hph (by omega) (by omega), if_neg (by omega),
        show k - μ.period = μ.period by omega]
      exact hXr

/-- **The column flag of `Z` at an empty finer.** -/
theorem empty_betaY_twoCopy (k : ℤ) :
    k ∈ betaY (twoCopy μ) ↔ k = 0 ∨ k ∈ ordCm μ ∨ k - μ.period ∈ ordCm μ := by
  obtain ⟨hca, hw0, hph, hsp, hr⟩ := empty_words hμ hW
  have hZ : IsConnectedSkew (twoCopy μ) := hμ.isConnectedSkew_compose row2_connected
  have hspZ : (span (twoCopy μ) : ℤ) = 2 * μ.period + μ.width := by
    unfold twoCopy; rw [MarkedInner.span_compose row2_connected hμ, span_row2]
  have hYr : Yw μ.E μ.period = 0 := by
    have := Yw_span (P := μ.E) (by omega); rwa [hsp] at this
  rw [mem_betaY_iff_Yw hZ, hspZ, hw0]
  simp only [mem_ordCm, hw0]
  constructor
  · rintro ⟨h1, h2, hx⟩
    rw [Comparison.Yw_twoCopy hμ hca hph (by omega) (by omega)] at hx
    by_cases hkr : k ≤ μ.period
    · rw [if_pos hkr] at hx
      by_cases hk0 : k = 0
      · exact Or.inl hk0
      by_cases hk : k = μ.period
      · subst hk; omega
      · exact Or.inr (Or.inl ⟨⟨by omega, by omega⟩, hx⟩)
    · rw [if_neg hkr] at hx
      exact Or.inr (Or.inr ⟨⟨by omega, by omega⟩, hx⟩)
  · intro h
    rcases h with h | ⟨⟨h1, h2⟩, hx⟩ | ⟨⟨h1, h2⟩, hx⟩
    · subst h
      refine ⟨le_rfl, by omega, ?_⟩
      rw [Comparison.Yw_twoCopy hμ hca hph (by omega) (by omega), if_pos (by omega)]
      exact Yw_zero _
    · refine ⟨by omega, by omega, ?_⟩
      rw [Comparison.Yw_twoCopy hμ hca hph (by omega) (by omega), if_pos (by omega)]
      exact hx
    · refine ⟨by omega, by omega, ?_⟩
      rw [Comparison.Yw_twoCopy hμ hca hph (by omega) (by omega), if_neg (by omega)]
      exact hx

end Flags

end SkewRibbonRecognition
