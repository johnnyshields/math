-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/BoundaryApp/WideOrdinary.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/BoundaryApp/WideOrdinary.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/BoundaryApp/WideOrdinary.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.BoundaryApp.WideCoprime
import SkewRibbonRecognition.BoundaryApp.BoundaryWidth
import SkewGluing.FoldSupplied.HypAnti

/-!
# A positive ordinary finer under an upper mark of width at least its period

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Wide upper marks" and "The upper width
equal to the finer period" (`app:boundary`, `rt:wide` and `rt:boundary`, positive ordinary finer).

`wide_ordinary`: let `E = V ∘_μ J` be a proper chart of period `r` with a nonempty ordinary mark,
carrying a legal upper mark of width `w ≥ r` and period `Q` with `r ∤ Q`.  Then either `E` has a
proper legal chart of period `g = gcd (r, Q)` and width `v mod g` of strictly smaller score, or `J`
is a line.  Case (a) is `wide_ordinary_a` at `g ≥ 2` and `coprime_row` at `g = 1`; case (b) is
transported by antitransposition (`rt:transports`), which fixes the outer and exchanges rows and
columns.  `rtBoundaryOrdinary` is the second assertion of `rt:boundary`, so `rtBoundary` is
`rt:boundary` with no input.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.MarkedInner SkewGluing.FoldSupplied

theorem isColumnDiagram_of_row_antitranspose {E : Diagram}
    (h : IsRowDiagram (antitranspose E)) : IsColumnDiagram E := by
  obtain ⟨c, hc⟩ := h
  refine ⟨-c, fun x hx => ?_⟩
  have := hc (atVec x) (by rw [mem_antitranspose', atVec_atVec]; exact hx)
  simp only [atVec] at this
  omega

/-- A proper legal chart of `AT(G)` gives one of `G` of the same period. -/
theorem chart_of_antitranspose {G : Diagram} {ψ : Chart} (hψ : ψ.IsProperLegal)
    (hG : ψ.IsChartOf (antitranspose G)) :
    ∃ ψ' : Chart, ψ'.IsProperLegal ∧ ψ'.IsChartOf G ∧ ψ'.period = ψ.period := by
  by_cases hW : ψ.ω.W.Nonempty
  · refine ⟨ψ.at, hψ.at hW, ?_, Chart.at_period ψ⟩
    have := at_chartOf hψ hG
    rwa [antitranspose_antitranspose] at this
  · obtain ⟨p1, p2, p3⟩ := emptyAt_spec hψ (Finset.not_nonempty_iff_eq_empty.mp hW)
      hG
    exact ⟨_, p1, p2, p3⟩

variable {μ ω : MarkedInner} {V : Diagram}

/-- **Case (a).** -/
theorem wide_ordinary_case_a (hχ : (⟨V, μ⟩ : Chart).IsProperLegal) (hW : μ.W.Nonempty)
    (hca : μ.case = .a) (hω : ω.IsLegal) (hE : ω.E = μ.compose V)
    (hrw : μ.period ≤ ω.width) (hnd : ¬ μ.period ∣ ω.period) :
    (∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (μ.compose V) ∧
        ψ.period = Int.gcd μ.period ω.period) ∨ IsRowDiagram μ.E := by
  by_cases hg : Int.gcd μ.period ω.period = 1
  · exact Or.inr (coprime_row hχ hW hca hω hE hrw hg)
  · have hg0 : Int.gcd μ.period ω.period ≠ 0 := by
      intro h0
      have := (Int.gcd_eq_zero_iff.mp h0).1
      have : 0 < μ.period := hχ.2.2.2.period_pos
      omega
    exact Or.inl (wide_ordinary_a hχ hW hca hω hE hrw hnd (by omega))

/-- **`rt:wide` and `rt:boundary`, positive ordinary finer.** -/
theorem wide_ordinary (hχ : (⟨V, μ⟩ : Chart).IsProperLegal) (hW : μ.W.Nonempty)
    (hmix : ¬ μ.case.IsMixed) (hω : ω.IsLegal) (hE : ω.E = μ.compose V)
    (hrw : μ.period ≤ ω.width) (hnd : ¬ μ.period ∣ ω.period) :
    (∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (μ.compose V) ∧
        ψ.period = Int.gcd μ.period ω.period ∧ ψ.ω.width = μ.width % Int.gcd μ.period ω.period ∧
        ψ.score < (⟨V, μ⟩ : Chart).score) ∨ LineInner μ := by
  have hq : 0 < μ.period := hχ.2.2.2.period_pos
  have hωW : ω.W.Nonempty := by
    by_contra hne
    have := MarkedInner.width_eq_zero_of_eq_empty (Finset.not_nonempty_iff_eq_empty.mp hne)
    omega
  -- a chart of the period `g` gives the first alternative
  have finish : ∀ ψ : Chart, ψ.IsProperLegal → ψ.IsChartOf (μ.compose V) →
      ψ.period = Int.gcd μ.period ω.period →
      ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (μ.compose V) ∧
        ψ.period = Int.gcd μ.period ω.period ∧ ψ.ω.width = μ.width % Int.gcd μ.period ω.period ∧
        ψ.score < (⟨V, μ⟩ : Chart).score := by
    intro ψ h1 h2 h3
    have hgr : ((Int.gcd μ.period ω.period : ℕ) : ℤ) ∣ μ.period := Int.gcd_dvd_left _ _
    have hglt : ((Int.gcd μ.period ω.period : ℕ) : ℤ) < μ.period := by
      have hle := Int.le_of_dvd hq hgr
      rcases lt_or_eq_of_le hle with h | h
      · exact h
      · exfalso; apply hnd; rw [← h]; exact Int.gcd_dvd_right _ _
    obtain ⟨e1, e2⟩ := fold_score hχ h1 h2 h3 hgr hglt
    exact ⟨ψ, h1, h2, h3, e1, e2⟩
  have hcase : μ.case = .a ∨ μ.case = .b := by
    unfold AttachCase.IsMixed at hmix
    cases h : μ.case <;> simp_all
  rcases hcase with hca | hcb
  · rcases wide_ordinary_case_a hχ hW hca hω hE hrw hnd with ⟨ψ, h1, h2, h3⟩ | hrow
    · exact Or.inl (finish ψ h1 h2 h3)
    · exact Or.inr (Or.inl hrow)
  · -- antitransposition
    have hχ' : (⟨V, μ.anti⟩ : Chart).IsProperLegal := Chart.IsProperLegal.at (χ := ⟨V, μ⟩) hχ hW
    have hW' : μ.anti.W.Nonempty := by
      change (antitranspose μ.W).Nonempty
      exact antitranspose_nonempty_iff.mpr hW
    have hca' : μ.anti.case = .a := by rw [anti_case, hcb]; rfl
    have hω' : ω.anti.IsLegal := isLegal_anti hω hωW
    have hE' : ω.anti.E = μ.anti.compose V := by
      rw [anti_E, hE]; exact antitranspose_compose_of_isLegal hχ.2.2.2 hχ.1
    have hrw' : μ.anti.period ≤ ω.anti.width := by rw [period_anti, width_anti]; exact hrw
    have hnd' : ¬ μ.anti.period ∣ ω.anti.period := by rw [period_anti, period_anti]; exact hnd
    rcases wide_ordinary_case_a hχ' hW' hca' hω' hE' hrw' hnd' with ⟨ψ, h1, h2, h3⟩ | hrow
    · have h2' : ψ.IsChartOf (antitranspose (μ.compose V)) := by
        rw [antitranspose_compose_of_isLegal hχ.2.2.2 hχ.1]; exact h2
      obtain ⟨ψ', k1, k2, k3⟩ := chart_of_antitranspose h1 h2'
      rw [period_anti, period_anti] at h3
      exact Or.inl (finish ψ' k1 k2 (k3.trans h3))
    · exact Or.inr (Or.inr (isColumnDiagram_of_row_antitranspose hrow))

/-- **`rt:boundary`, positive ordinary finer.** -/
theorem rtBoundaryOrdinary : RtBoundaryOrdinary := by
  intro μ ω V hχ hω hE hw hnd hmix hWne
  have hW : μ.W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hWne
  rcases wide_ordinary hχ hW hmix hω hE (by rw [hw]) hnd with ⟨ψ, h1, h2, -, -, h5⟩ | hl
  · exact Or.inr ⟨ψ, h1, h2, h5⟩
  · exact Or.inl hl

/-- **`rt:boundary`.** -/
theorem rtBoundary : RtBoundary := rtBoundary_of_ordinary rtBoundaryOrdinary

end SkewRibbonRecognition
