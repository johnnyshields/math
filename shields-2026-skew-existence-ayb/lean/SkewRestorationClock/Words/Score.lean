/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Words/Score.lean (the cited two-slot proposition)
import SkewGluing.Composition
import SkewGluing.Score

/-!
# The numerics of a proper legal chart at a given pitch

Formalizes `shields-2026-skew-restoration-clock.tex`, «Introduction» (`sec:intro`,
`thm:pitch`): for a proper legal chart `F = D ∘_ω E` of pitch `p` and overlap span `w`,

* `N = N_F = M p + w` with `M = N_D`, `p, M ≥ 2`, `0 ≤ w < p`;
* `w = N mod p` and `M = N / p`;
* the score `(w, N_E) = (N mod p, p + N mod p)` is the copied `SkewGluing.score N p`, so it
  depends only on the pitch and the span.

The span law is `SkewGluing.MarkedInner.span_compose`, the width bound is Hypothesis II
(`MarkedInner.IsNarrow`), and the arithmetic is `SkewGluing.width_eq_mod_of_span`.  The new
content here is `2 ≤ N_D` and `2 ≤ p`, which use the proper conditions of the chart.

Sorry-free.
-/

namespace SkewRestorationClock.Words

open SkewGluing

/-- A connected skew diagram of span at most one has at most one cell. -/
theorem card_le_one_of_span_le_one {D : Diagram} (h : IsConnectedSkew D) (hs : span D ≤ 1) :
    D.card ≤ 1 := by
  have hcard : (contents D).card ≤ 1 := hs
  have hcont : ∀ x ∈ D, ∀ y ∈ D, content x = content y := fun x hx y hy =>
    Finset.card_le_one.mp hcard _ (content_mem_contents hx) _ (content_mem_contents hy)
  have key : ∀ x ∈ D, ∀ y ∈ D, x.1 ≤ y.1 → x = y := by
    intro x hx y hy hxy
    have hc := hcont x hx y hy
    have hyj : x.2 ≤ y.2 := by unfold content at hc; omega
    have hmem := h.1 x hx y hy hxy hyj x.1 (Finset.mem_Icc.mpr ⟨le_rfl, hxy⟩) y.2
      (Finset.mem_Icc.mpr ⟨hyj, le_rfl⟩)
    have hc2 := hcont _ hmem x hx
    unfold content at hc hc2
    exact Prod.ext (by simp only at hc hc2; omega) (by simp only at hc hc2; omega)
  rw [Finset.card_le_one]
  intro x hx y hy
  rcases le_total x.1 y.1 with hxy | hxy
  · exact key x hx y hy hxy
  · exact (key y hy x hx hxy).symm

/-- A connected skew diagram with at least two cells has span at least two. -/
theorem two_le_span_of_two_le_card {D : Diagram} (h : IsConnectedSkew D) (hc : 2 ≤ D.card) :
    2 ≤ span D := by
  by_contra hlt
  have := card_le_one_of_span_le_one h (by omega)
  omega

/-- **Numerics of a proper legal chart** (`sec:intro`).  For a proper legal chart `χ` of pitch
`p` with parent `F = D ∘_ω E`, overlap span `w`, `N = N_F` and `M = N_D`:
`N = M p + w`, `p, M ≥ 2`, `w < p`, `w = N mod p`, `M = N / p`, `N_E = p + w`, and the score
`(w, N_E)` equals `score N p = (N mod p, p + N mod p)`. -/
theorem chart_numerics {χ : Chart} {p : ℕ} (hp : (p : ℤ) = χ.period) (h : χ.IsProperLegal) :
    span χ.parent = span χ.D * p + χ.ω.width ∧ 2 ≤ p ∧ 2 ≤ span χ.D ∧ χ.ω.width < p ∧
      χ.ω.width = span χ.parent % p ∧ span χ.D = span χ.parent / p ∧
      span χ.ω.E = p + χ.ω.width ∧
      score (span χ.parent) p = toLex (χ.ω.width, span χ.ω.E) := by
  obtain ⟨hD, hDc, hEc, hleg⟩ := h
  have hnar := hleg.2.2.1
  obtain ⟨hw0, hwp⟩ := hnar
  have hspan := MarkedInner.span_compose hD hleg
  have hEspan := hleg.1.span_eq
  have hN : span χ.parent = span χ.D * p + χ.ω.width := by
    have : (span χ.parent : ℤ) = (span χ.D : ℤ) * p + χ.ω.width := by rw [hp]; exact hspan
    exact_mod_cast this
  have hwp' : χ.ω.width < p := by exact_mod_cast (hp ▸ hwp : (χ.ω.width : ℤ) < p)
  have hEs : span χ.ω.E = p + χ.ω.width := by
    have : (span χ.ω.E : ℤ) = p + χ.ω.width := by rw [hp]; exact hEspan
    exact_mod_cast this
  have hM : 2 ≤ span χ.D := two_le_span_of_two_le_card hD hDc
  have hp2 : 2 ≤ p := by
    by_contra hlt
    have hE1 : span χ.ω.E ≤ 1 := by omega
    have := card_le_one_of_span_le_one hleg.1.1 hE1
    omega
  obtain ⟨hw, hMdiv⟩ := width_eq_mod_of_span hwp' (hN.trans (by ring))
  refine ⟨hN, hp2, hM, hwp', hw, hMdiv, hEs, ?_⟩
  unfold score
  rw [← hw, hEs]

/-- A proper legal chart has a pitch: its period is a natural number. -/
theorem exists_pitch {χ : Chart} (h : χ.IsProperLegal) : ∃ p : ℕ, (p : ℤ) = χ.period := by
  obtain ⟨hw0, hwp⟩ := h.2.2.2.2.2.1
  have : χ.period = χ.ω.period := rfl
  exact ⟨χ.period.toNat, Int.toNat_of_nonneg (by omega)⟩

/-- **The score depends only on the pitch and the span.**  Two proper legal charts of the same
pitch whose parents have the same span have the same overlap span and the same inner span. -/
theorem score_eq_of_pitch_span {χ₁ χ₂ : Chart} {p : ℕ} (h₁ : (p : ℤ) = χ₁.period)
    (h₂ : (p : ℤ) = χ₂.period) (hχ₁ : χ₁.IsProperLegal) (hχ₂ : χ₂.IsProperLegal)
    (hN : span χ₁.parent = span χ₂.parent) :
    χ₁.ω.width = χ₂.ω.width ∧ span χ₁.ω.E = span χ₂.ω.E := by
  obtain ⟨-, -, -, -, hw₁, -, hE₁, -⟩ := chart_numerics h₁ hχ₁
  obtain ⟨-, -, -, -, hw₂, -, hE₂, -⟩ := chart_numerics h₂ hχ₂
  have hw : χ₁.ω.width = χ₂.ω.width := by rw [hw₁, hw₂, hN]
  exact ⟨hw, by rw [hE₁, hE₂, hw]⟩

/-- The numerics for a diagram `F` presented by the chart (`F` is the parent up to
translation). -/
theorem chart_numerics_of_isChartOf {χ : Chart} {F : Diagram} {p : ℕ} (hp : (p : ℤ) = χ.period)
    (h : χ.IsProperLegal) (hF : χ.IsChartOf F) :
    span F = span χ.D * p + χ.ω.width ∧ χ.ω.width = span F % p ∧ span χ.D = span F / p ∧
      score (span F) p = toLex (χ.ω.width, span χ.ω.E) := by
  obtain ⟨t, rfl⟩ := hF
  rw [span_translate]
  obtain ⟨h1, -, -, -, h5, h6, -, h8⟩ := chart_numerics hp h
  exact ⟨h1, h5, h6, h8⟩

/-! ## Non-vacuity

The chart figure of the gluing development: the domino `D` and the marked inner of pitch `3` and
width `2`. -/

example : (⟨domino, chartFigureInner⟩ : Chart).IsProperLegal := by
  unfold Chart.IsProperLegal
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact (by decide : MarkedInner.IsLegal chartFigureInner)

/-- The numerics of the chart figure: `N = 8 = 2 · 3 + 2` and the score at pitch `3` is
`(2, 5)`. -/
example : span (MarkedInner.compose domino chartFigureInner) = 8 ∧
    score 8 3 = toLex (2, 5) := by
  refine ⟨by decide +kernel, by decide⟩

end SkewRestorationClock.Words
