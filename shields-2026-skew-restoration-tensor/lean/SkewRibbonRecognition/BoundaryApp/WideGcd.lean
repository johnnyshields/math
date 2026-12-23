-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/BoundaryApp/WideGcd.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/BoundaryApp/WideGcd.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/BoundaryApp/WideGcd.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.BoundaryApp.WideEmpty

/-!
# The fold of a finer under an upper mark of width at least its period, `g ≥ 2`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Wide upper marks" and "The upper width
equal to the finer period" (`app:boundary`, `rt:wide`, `rt:boundary`), the alternative `g ≥ 2`.

`wide_gcd`: let `E = V ∘_μ J` be a proper chart of period `r`, carrying a legal upper mark of width
`w ≥ r` and period `Q` with `r ∤ Q` and `g = gcd (r, Q) ≥ 2`.  Then `E` has a proper legal chart of
period `g` with strictly smaller score than `(V, μ)`, whatever the finer: the ordinary case is the
residue fold of `wide_ordinary_a` (case (b) by antitransposition), the mixed and empty cases
`wide_mixed` and `wide_empty_gcd` at `w > r`; at `w = r` a mixed finer carries no such mark
(`no_mixed_of_width_period`) and an empty finer has `r ∣ Q`.  No line alternative remains.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.MarkedInner SkewGluing.FoldSupplied

variable {μ ω : MarkedInner} {V : Diagram}

/-- **`rt:wide` and `rt:boundary` at `g ≥ 2`.** -/
theorem wide_gcd (hχ : (⟨V, μ⟩ : Chart).IsProperLegal) (hω : ω.IsLegal)
    (hE : ω.E = μ.compose V) (hrw : μ.period ≤ ω.width) (hnd : ¬ μ.period ∣ ω.period)
    (hg2 : 2 ≤ Int.gcd μ.period ω.period) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (μ.compose V) ∧
      ψ.score < (⟨V, μ⟩ : Chart).score := by
  have hq : 0 < μ.period := hχ.2.2.2.period_pos
  have finish : ∀ ψ : Chart, ψ.IsProperLegal → ψ.IsChartOf (μ.compose V) →
      ψ.period = Int.gcd μ.period ω.period →
      ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (μ.compose V) ∧
        ψ.score < (⟨V, μ⟩ : Chart).score := by
    intro ψ h1 h2 h3
    have hgr : ((Int.gcd μ.period ω.period : ℕ) : ℤ) ∣ μ.period := Int.gcd_dvd_left _ _
    have hglt : ((Int.gcd μ.period ω.period : ℕ) : ℤ) < μ.period := by
      have hle := Int.le_of_dvd hq hgr
      rcases lt_or_eq_of_le hle with h | h
      · exact h
      · exfalso; apply hnd; rw [← h]; exact Int.gcd_dvd_right _ _
    exact ⟨ψ, h1, h2, (fold_score hχ h1 h2 h3 hgr hglt).2⟩
  have hωW : ω.W.Nonempty := by
    by_contra hne
    have := MarkedInner.width_eq_zero_of_eq_empty (Finset.not_nonempty_iff_eq_empty.mp hne)
    omega
  by_cases hW : μ.W.Nonempty
  · by_cases hmix : μ.case.IsMixed
    · rcases lt_or_eq_of_le hrw with hlt | heq
      · obtain ⟨ψ, h1, h2, -, -, h5⟩ := wide_mixed hχ hmix hω hE hlt hnd
        exact ⟨ψ, h1, h2, h5⟩
      · exact absurd hmix (no_mixed_of_width_period hχ hω hE (by omega))
    · have hcase : μ.case = .a ∨ μ.case = .b := by
        unfold AttachCase.IsMixed at hmix
        cases h : μ.case <;> simp_all
      rcases hcase with hca | hcb
      · obtain ⟨ψ, h1, h2, h3⟩ := wide_ordinary_a hχ hW hca hω hE hrw hnd hg2
        exact finish ψ h1 h2 h3
      · have hχ' : (⟨V, μ.anti⟩ : Chart).IsProperLegal :=
          Chart.IsProperLegal.at (χ := ⟨V, μ⟩) hχ hW
        have hW' : μ.anti.W.Nonempty := by
          change (antitranspose μ.W).Nonempty
          exact antitranspose_nonempty_iff.mpr hW
        have hca' : μ.anti.case = .a := by rw [anti_case, hcb]; rfl
        have hω' : ω.anti.IsLegal := isLegal_anti hω hωW
        have hE' : ω.anti.E = μ.anti.compose V := by
          rw [anti_E, hE]; exact antitranspose_compose_of_isLegal hχ.2.2.2 hχ.1
        have hrw' : μ.anti.period ≤ ω.anti.width := by rw [period_anti, width_anti]; exact hrw
        have hnd' : ¬ μ.anti.period ∣ ω.anti.period := by
          rw [period_anti, period_anti]; exact hnd
        have hg2' : 2 ≤ Int.gcd μ.anti.period ω.anti.period := by
          rw [period_anti, period_anti]; exact hg2
        obtain ⟨ψ, h1, h2, h3⟩ := wide_ordinary_a hχ' hW' hca' hω' hE' hrw' hnd' hg2'
        have h2' : ψ.IsChartOf (antitranspose (μ.compose V)) := by
          rw [antitranspose_compose_of_isLegal hχ.2.2.2 hχ.1]; exact h2
        obtain ⟨ψ', k1, k2, k3⟩ := chart_of_antitranspose h1 h2'
        rw [period_anti, period_anti] at h3
        exact finish ψ' k1 k2 (k3.trans h3)
  · have hWe : μ.W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hW
    rcases lt_or_eq_of_le hrw with hlt | heq
    · obtain ⟨ψ, h1, h2, -, -, h5⟩ := wide_empty_gcd hχ hWe hω hE hlt hnd hg2
      exact ⟨ψ, h1, h2, h5⟩
    · exfalso
      apply hnd
      have hv0 : μ.width = 0 := MarkedInner.width_eq_zero_of_eq_empty hWe
      have hS1 : (span (μ.compose V) : ℤ) = (span V : ℤ) * μ.period + μ.width :=
        span_compose hχ.1 hχ.2.2.2
      have hS2 : (span (μ.compose V) : ℤ) = ω.period + ω.width := by rw [← hE]; exact hω.1.span_eq
      refine ⟨(span V : ℤ) - 1, ?_⟩
      rw [hv0] at hS1
      push_cast at hS1
      have : (ω.width : ℤ) = μ.period := heq.symm
      nlinarith

end SkewRibbonRecognition
