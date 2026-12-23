-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Core/CoreMixedAny.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Core/CoreMixedAny.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Core/CoreMixedAny.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Core.CoreDCross
import SkewRibbonPeriod.Core.CoreMixedC

/-!
# The core of a composite with a mixed starting mark

Formalizes `lem:marked-core` in `shields-2026-skew-ribbon-period.tex`, section "Strict descent and
actual realization" (`sec:descent`), for a starting mark of case (d) or (c).

* `core_chart_d_any`: for a case-(d) mark, the zero-free core of `D ∘_ω E` has a proper legal chart
  with the period and width of `ω`, whose inner is the core of `E` and whose outer is `D`, each up
  to translation.  The four combinations of the generic southeast bits at the slots are
  `core_chart_dd_full` (case (d)), `core_chart_d01_full` (case (a)), `core_chart_d10_full`
  (case (b)) and `core_chart_d11_full` (case (c));
* `core_chart_c_any`: the same for a case-(c) mark, by rotation of the whole composite;
* `core_chart_mixed_any`: either mixed case.

For a mixed mark the phases satisfy `t < s`, so the reversed order of the paper's proof does not
arise and the outer is always retained as `D`.

**Differs from the paper's route.**  Case (c) is reduced to case (d) by rotating the composite
rather than read from the case-(c) coding table.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner MarkedInnerFacts

variable {ω : MarkedInner} {D : Diagram}

/-- **`lem:marked-core`, starting mark of case (d).** -/
theorem core_chart_d_any (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D)
    (hcd : ω.case = .d) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf (coreDiagram (ω.compose D)) ∧
      χ.ω.period = ω.period ∧ χ.ω.width = ω.width ∧
      (∃ u : ℤ × ℤ, χ.ω.E = translate u (coreDiagram ω.E)) ∧
      ∃ u : ℤ × ℤ, χ.D = translate u D := by
  obtain ⟨s, t, hph⟩ := hl.exists_phases
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hP : IsConnectedSkew (ω.compose D) := hl.1.isConnectedSkew_compose hD
  have hwd := SkewGluing.ordFold_wordData_wA_wB hP
  have hwp := hl.width_lt_period
  have hpc := hl.1.period_toNat_cast
  have hN := hl.span_compose_nat hD
  have hbit : ∀ a : ℕ, a < ω.period.toNat →
      gB (ω.compose D) a = 0 ∨ gB (ω.compose D) a = 1 := by
    intro a ha
    unfold gB
    by_cases h0 : a = 0
    · simp [h0]
    · simp only [h0, if_false]
      have := Nat.mul_le_mul_right ω.period.toNat hD2
      exact (hwd.bits a (by omega) (by omega)).2
  rcases hbit t.toNat (by omega) with hbt | hbt <;>
    rcases hbit s.toNat (by omega) with hbs | hbs
  · obtain ⟨χ, a1, a2, a3, -, a5, a6, a7⟩ := core_chart_dd_full hl hD hD2 hcd hph hbt hbs
    exact ⟨χ, a1, a2, a3, a5, a6, a7⟩
  · obtain ⟨χ, a1, a2, a3, -, a5, a6, a7⟩ := core_chart_d01_full hl hD hD2 hcd hph hbt hbs
    exact ⟨χ, a1, a2, a3, a5, a6, a7⟩
  · obtain ⟨χ, a1, a2, a3, -, a5, a6, a7⟩ := core_chart_d10_full hl hD hD2 hcd hph hbt hbs
    exact ⟨χ, a1, a2, a3, a5, a6, a7⟩
  · obtain ⟨χ, a1, a2, a3, -, a5, a6, a7⟩ := core_chart_d11_full hl hD hD2 hcd hph hbt hbs
    exact ⟨χ, a1, a2, a3, a5, a6, a7⟩

/-- **`lem:marked-core`, starting mark of case (c)**, by rotation of the composite. -/
theorem core_chart_c_any (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D)
    (hcc : ω.case = .c) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf (coreDiagram (ω.compose D)) ∧
      χ.ω.period = ω.period ∧ χ.ω.width = ω.width ∧
      (∃ u : ℤ × ℤ, χ.ω.E = translate u (coreDiagram ω.E)) ∧
      ∃ u : ℤ × ℤ, χ.D = translate u D := by
  have hP : IsConnectedSkew (ω.compose D) := hl.1.isConnectedSkew_compose hD
  have hl' := hl.rotate
  have hcd' : ω.rotate.case = .d := by
    change ω.case.rotate = .d; rw [hcc]; rfl
  have hD' : IsConnectedSkew (rotate D) := isConnectedSkew_rotate hD
  have hD2' : 2 ≤ span (rotate D) := by rw [span_rotate]; exact hD2
  have hF' : ω.rotate.compose (rotate D) = rotate (ω.compose D) := rotate_compose hD.2.1 ω
  obtain ⟨χ', h1, h2, h3, h4, -, ⟨u, hu⟩⟩ := core_chart_d_any hl' hD' hD2' hcd'
  rw [hF'] at h2
  have hchart : χ'.rotate.IsChartOf (coreDiagram (ω.compose D)) := by
    have h6 := TwoRoots.chart_rotate h1 h2
    obtain ⟨v, hv⟩ := coreDiagram_rotate hP
    rw [hv, rotate_translate_eq, SkewGluing.rotate_rotate] at h6
    exact (Chart.isChartOf_translate_iff _ _ _).1 h6
  have hproper : χ'.rotate.IsProperLegal := h1.rotate
  have hper : χ'.rotate.ω.period = ω.period := h3
  have hw : χ'.rotate.ω.width = ω.width := by
    change χ'.ω.rotate.width = ω.width
    rw [MarkedInner.width_rotate]; exact h4.trans (MarkedInner.width_rotate ω)
  have hout : χ'.rotate.D = translate (-u) D := by
    change rotate χ'.D = _
    rw [hu, rotate_translate_eq, SkewGluing.rotate_rotate]
  refine ⟨χ'.rotate, hproper, hchart, hper, hw, ?_, ⟨-u, hout⟩⟩
  obtain ⟨t', ht'⟩ := hchart
  exact inner_core_eq hl.1 hproper.2.2.2 hD hproper.1 hper hw
    (by rw [hout, span_translate]) ⟨t', ht'⟩

/-- **`lem:marked-core`, mixed starting mark.** -/
theorem core_chart_mixed_any (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D)
    (hmix : ω.case.IsMixed) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf (coreDiagram (ω.compose D)) ∧
      χ.ω.period = ω.period ∧ χ.ω.width = ω.width ∧
      (∃ u : ℤ × ℤ, χ.ω.E = translate u (coreDiagram ω.E)) ∧
      ∃ u : ℤ × ℤ, χ.D = translate u D := by
  rcases hmix with hc | hc
  · exact core_chart_c_any hl hD hD2 hc
  · exact core_chart_d_any hl hD hD2 hc

end SkewRibbonPeriod
