-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Core/CoreChartAny.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Core/CoreChartAny.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Core/CoreChartAny.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Core.CoreOuterC
import SkewRibbonPeriod.Core.CoreOuterB

/-!
# The core of an ordinary composite at distinct phases

Formalizes `lem:marked-core` in `shields-2026-skew-ribbon-period.tex`, section "Strict descent and
actual realization" (`sec:descent`), for a positive mark of case (a) at distinct phases.

`core_chart_a_any`: the zero-free core of `D ∘_ω E` has a proper legal chart with the period and
width of `ω`, whose inner is the core of `E` and whose outer is `D` or `AT(D)`, each up to
translation.  The four combinations of the two generic bits at the slot residues are the four
cases `core_chart_a_full`, `core_chart_b_full`, `core_chart_d_full`, `core_chart_c_full`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner MarkedInnerFacts

variable {ω : MarkedInner} {D : Diagram}

theorem core_chart_a_any (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D)
    (hca : ω.case = .a) {s t : ℤ} (hph : ω.IsPhases s t) (hst : s ≠ t) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf (coreDiagram (ω.compose D)) ∧
      χ.ω.period = ω.period ∧ χ.ω.W.Nonempty ∧ χ.ω.width = ω.width ∧
      (∃ u : ℤ × ℤ, χ.ω.E = translate u (coreDiagram ω.E)) ∧
      ∃ u : ℤ × ℤ, χ.D = translate u D ∨ χ.D = translate u (antitranspose D) := by
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hP : IsConnectedSkew (ω.compose D) := hl.1.isConnectedSkew_compose hD
  have hwd := SkewGluing.ordFold_wordData_wA_wB hP
  have hwp := hl.width_lt_period
  have hpc := hl.1.period_toNat_cast
  have hN := hl.span_compose_nat hD
  have hpN : ω.period.toNat ≤ span (ω.compose D) := by
    rw [hN]; have := Nat.mul_le_mul_right ω.period.toNat hD2; omega
  have hbit : ∀ a : ℕ, a < ω.period.toNat →
      (gA (ω.compose D) a = 0 ∨ gA (ω.compose D) a = 1) ∧
      (gB (ω.compose D) a = 0 ∨ gB (ω.compose D) a = 1) := by
    intro a ha
    unfold gA gB
    by_cases h0 : a = 0
    · simp [h0]
    · simp only [h0, if_false]
      exact hwd.bits a (by omega) (by omega)
  have hb := (hbit t.toNat (by omega)).2
  have ha := (hbit s.toNat (by omega)).1
  rcases hb with hb | hb <;> rcases ha with ha | ha
  · obtain ⟨χ, a1, a2, a3, a4, a5, a6, a7, ⟨u, hu⟩⟩ :=
      core_chart_a_full hl hD hD2 hca hph hst hb ha
    exact ⟨χ, a1, a2, a3, a5, a6, a7, u, Or.inl hu⟩
  · obtain ⟨χ, a1, a2, a3, a4, a5, a6, ⟨u, hu⟩⟩ :=
      core_chart_d_full hl hD hD2 hca hph hst hb ha
    refine ⟨χ, a1, a2, a3, ?_, a5, a6, u, ?_⟩
    · have hl2 : (χ.ω.IsLegal) := a1.2.2.2
      by_contra hcon
      have hemp := Finset.not_nonempty_iff_eq_empty.mp hcon
      have := MarkedInner.width_eq_zero_of_eq_empty hemp
      have := hl.width_pos
      unfold MarkedInner.widthZ at this
      omega
    · split_ifs at hu
      · exact Or.inl hu
      · exact Or.inr hu
  · obtain ⟨χ, a1, a2, a3, a4, a5, a6, ⟨u, hu⟩⟩ :=
      core_chart_c_full hl hD hD2 hca hph hst hb ha
    refine ⟨χ, a1, a2, a3, ?_, a5, a6, u, ?_⟩
    · by_contra hcon
      have hemp := Finset.not_nonempty_iff_eq_empty.mp hcon
      have := MarkedInner.width_eq_zero_of_eq_empty hemp
      have := hl.width_pos
      unfold MarkedInner.widthZ at this
      omega
    · split_ifs at hu
      · exact Or.inl hu
      · exact Or.inr hu
  · obtain ⟨χ, a1, a2, a3, a4, a5, a6, a7, ⟨u, hu⟩⟩ :=
      core_chart_b_full hl hD hD2 hca hph hst hb ha
    exact ⟨χ, a1, a2, a3, a5, a6, a7, u, Or.inl hu⟩

end SkewRibbonPeriod
