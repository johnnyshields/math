/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewGluing.FoldSupplied.Areas
import SkewGluing.MinimalFibers.LeastPeriod
import SkewRibbonPeriod.ClassQuotient.Reassociation
import SkewRibbonPeriod.OuterIndependent
import SkewAreaInduction.RootTransport

/-!
# Actual nondividing refinements of the carried inner

An actual divisor chart of the inner reassociates through the original outer,
so the competitor is a proper legal chart of the unchanged source. It has
strictly smaller lexicographic score (`a25refine:divisor-exclusion`). At the
strictly smaller occupied area, the lower joint package puts a nonrotation
child into the source inner's full actual marked fiber. Transported rotation
then gives the same complete mark on both charts (`a25refine:nondividing-fork`).
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

private theorem inner_chart_period_bounds {χ ψ : Chart} (hχ : χ.IsProperLegal)
    (hψ : ψ.IsProperLegal) (hE : ψ.IsChartOf χ.ω.E) :
    2 ≤ ψ.period.toNat ∧ ψ.period.toNat ≤ span χ.ω.E / 2 ∧
      span χ.ω.E / 2 < χ.period.toNat := by
  have hm : (2 : ℤ) ≤ span ψ.D := by
    exact_mod_cast two_le_span_of_two_le_card hψ.1 hψ.2.1
  have hq : 0 < ψ.period := hψ.2.2.2.period_pos
  have hspan : (span χ.ω.E : ℤ) = (span ψ.D : ℤ) * ψ.period + ψ.ω.width := by
    obtain ⟨t, ht⟩ := hE
    rw [ht, span_translate]
    exact MarkedInner.span_compose hψ.1 hψ.2.2.2
  have hlo : (2 : ℤ) * ψ.period ≤ span χ.ω.E := by
    have hmul := mul_le_mul_of_nonneg_right hm hq.le
    have hu : 0 ≤ (ψ.ω.width : ℤ) := Int.natCast_nonneg _
    omega
  have hhi : (span χ.ω.E : ℤ) < 2 * χ.period := by
    have hn : (span χ.ω.E : ℤ) = χ.period + χ.ω.width := hχ.2.2.2.1.span_eq
    have hw : (χ.ω.width : ℤ) < χ.period := hχ.2.2.2.2.2.1.2
    omega
  rw [← hψ.period_toNat] at hlo
  rw [← hχ.period_toNat] at hhi
  have hlo' : 2 * ψ.period.toNat ≤ span χ.ω.E := by exact_mod_cast hlo
  have hhi' : span χ.ω.E < 2 * χ.period.toNat := by exact_mod_cast hhi
  exact ⟨hψ.two_le_period, by omega, by omega⟩

/-- A proper divisor chart of the actual inner gives a proper legal chart of the
same parent with both strict occupied-area bounds and smaller source score.
The lift carries the original outer through aligned reassociation, including
mixed supplements (`a25refine:divisor-exclusion`). -/
theorem divisor_inner_source_competitor {F : Diagram} {χ ψ : Chart}
    (hχ : χ.IsProperLegal) (hF : χ.IsChartOf F)
    (hψ : ψ.IsProperLegal) (hE : ψ.IsChartOf χ.ω.E)
    (hdvd : ψ.period.toNat ∣ χ.period.toNat) :
    ∃ δ : Chart, δ.IsProperLegal ∧ δ.IsChartOf F ∧ δ.period = ψ.period ∧
      δ.D.card < F.card ∧ δ.ω.E.card < F.card ∧ δ.score < χ.score := by
  obtain ⟨_, hle, hlt⟩ := inner_chart_period_bounds hχ hψ hE
  have hdvd' : ψ.period ∣ χ.period := by
    rw [← hψ.period_toNat, ← hχ.period_toNat]
    exact_mod_cast hdvd
  obtain ⟨t, ht⟩ := hE
  obtain ⟨δ, hδ, ⟨s, hs⟩, hper⟩ :=
    hχ.lift_inner_root hψ.2.2.2 hψ.2.2.1 hψ.1 hψ.2.1 ht hdvd'
  have hδF : δ.IsChartOf F := by
    obtain ⟨r, hr⟩ := hF
    exact ⟨r + s, by rw [hr, hs, translate_translate]⟩
  have hscore : δ.score < χ.score := by
    rw [hδ.score_eq hδF, hχ.score_eq hF, hper]
    exact score_lt_of_dvd hdvd (hle.trans_lt hlt)
  exact ⟨δ, hδ, hδF, hper, hδ.outer_card_lt_of_chartOf hδF,
    hδ.inner_card_lt_of_chartOf hδF, hscore⟩

/-- The actual carried inner of a source-minimal chart has no proper legal
refinement with dividing period (`a25refine:divisor-exclusion`). -/
theorem divisor_exclusion {F : Diagram} {χ ψ : Chart} (hχ : χ.IsSourceMinimal F)
    (hψ : ψ.IsProperLegal) (hE : ψ.IsChartOf χ.ω.E) :
    ¬ ψ.period.toNat ∣ χ.period.toNat := by
  intro hdvd
  obtain ⟨δ, hδ, hδF, _, _, _, hlt⟩ := divisor_inner_source_competitor hχ.1 hχ.2.1 hψ hE hdvd
  exact (not_lt_of_ge (hχ.2.2 δ hδ hδF)) hlt

/-- Both actual lower charts, with the same complete mark after a possible
half-turn of the mate. The source chart is on the original carried inner. -/
structure NondividingInnerRefinement (χ : Chart) (Y : Diagram) where
  source : Chart
  mate : Chart
  source_minimal : source.IsSourceMinimal χ.ω.E
  mate_proper : mate.IsProperLegal
  mate_chart : mate.IsChartOf Y ∨ mate.IsChartOf (rotate Y)
  same_mark : mate.ω = source.ω
  outer_schur_eq : cellSchur source.D = cellSchur mate.D
  period_ge_two : 2 ≤ source.period.toNat
  period_le_half_span : source.period.toNat ≤ span χ.ω.E / 2
  half_span_lt_native_period : span χ.ω.E / 2 < χ.period.toNat
  period_not_dvd : ¬ source.period.toNat ∣ χ.period.toNat

/-- A connected coequal child is a rotation mate or has an actual common lower
chart of nondividing period (`a25refine:nondividing-fork`). The lower joint
package is invoked only at the occupied area of the original carried inner. -/
theorem nondividing_fork {n : ℕ} (hJ : JointPackage n) {F Y : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hF : F.card = n + 1) (hY : IsConnectedSkew Y)
    (hs : cellSchur χ.ω.E = cellSchur Y) :
    RotationMates χ.ω.E Y ∨ Nonempty (NondividingInnerRefinement χ Y) := by
  by_cases hrot : RotationMates χ.ω.E Y
  · exact Or.inl hrot
  · right
    have hEc : IsConnectedSkew χ.ω.E := hχ.1.2.2.2.1.1
    have hstrict : χ.ω.E.card < n + 1 := hF ▸ hχ.1.inner_card_lt_of_chartOf hχ.2.1
    have hroot : HasProperChart χ.ω.E := by
      by_contra hnone
      exact hrot (hJ.1 _ _ hEc hY hs (Nat.lt_succ_iff.mp hstrict) hnone)
    obtain ⟨ψ, hψ⟩ := exists_isSourceMinimal_of_rooted hroot
    have hfiber := mem_fiber_of_strict_lower_mate hJ hEc hY hs hstrict hψ
    obtain ⟨ρ, hρ, hρY, horient, houter, _⟩ := exists_transfer_chart hψ.1 hfiber
    obtain ⟨h₂, hle, hlt⟩ := inner_chart_period_bounds hχ.1 hψ.1 hψ.2.1
    have hnd := divisor_exclusion hχ hψ.1 hψ.2.1
    rcases horient with heq | heq
    · exact ⟨⟨ψ, ρ, hψ, hρ, Or.inl hρY, heq, houter.symm, h₂, hle, hlt, hnd⟩⟩
    · refine ⟨⟨ψ, ρ.rotate, hψ, hρ.rotate,
        Or.inr (SkewRibbonPeriod.Chart.isChartOf_rotate hρ hρY), ?_, ?_, h₂, hle, hlt, hnd⟩⟩
      · change ρ.ω.rotate = ψ.ω
        rw [heq, MarkedInner.rotate_rotate]
      · change cellSchur ψ.D = cellSchur (rotate ρ.D)
        rw [cellSchur_rotate, houter]

end SkewRestorationBash
