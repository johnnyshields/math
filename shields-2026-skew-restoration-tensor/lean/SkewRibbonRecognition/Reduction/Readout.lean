-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Reduction/Readout.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Reduction/Readout.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Reduction/Readout.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Reduction.Defs

/-!
# Ordinary and mixed readout

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Factor readout and the two-copy
reduction", subsection "Ordinary and mixed readout" (`sec:reduction`; `rt:ordinary-readout`, the
mixed ribbon inverse).

Two charts of one parent function with the same period have the same ordinary or mixed category,
by the mixed-vanishing lemma and the ordinary first-derivative nonvanishing of `SkewMarkedFactor`.
Equal-period ordinary charts read the same inner function; equal-period mixed charts with ribbon
outers read the same inner and outer functions.

The equality of periods is a hypothesis here: it is the ribbon-outer period-rigidity theorem of the
companion, applied to the original charts.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.Plan SkewMarkedFactor SkewRibbonPeriod

theorem properReadoutLegal_of_properLegal {χ : Chart} (h : χ.IsProperLegal) :
    χ.IsProperReadoutLegal :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.readoutLegal⟩

/-- A proper legal chart of `F` is mixed or ordinary according to whether its period multiples
annihilate `s_F`: mixed charts have `δ_{kp} s_F = 0`, ordinary ones have `δ_p s_F ≠ 0`. -/
theorem mixed_iff_period_derivative_zero {χ : Chart} {F : Diagram} (h : χ.IsProperLegal)
    (hF : χ.IsChartOf F) :
    χ.ω.case.IsMixed ↔ pDeriv χ.period.toNat (cellSchur F) = 0 := by
  constructor
  · intro hm
    simpa using mixed_chart_derivative_zero (properReadoutLegal_of_properLegal h) hm hF
      (k := 1) one_pos
  · intro h0
    by_contra hm
    obtain ⟨t, rfl⟩ := hF
    have hord : χ.IsProperOrdinary := ⟨properReadoutLegal_of_properLegal h, hm⟩
    rw [cellSchur_translate] at h0
    exact ordinary_parent_first_derivative_ne_zero hord h0

/-- Two proper legal charts of Schur-equal diagrams with equal periods have the same ordinary or
mixed category. -/
theorem same_category {χ ψ : Chart} {F H : Diagram} (hχ : χ.IsProperLegal)
    (hψ : ψ.IsProperLegal) (cF : χ.IsChartOf F) (cH : ψ.IsChartOf H)
    (hs : cellSchur F = cellSchur H) (hp : χ.period = ψ.period) :
    χ.ω.case.IsMixed ↔ ψ.ω.case.IsMixed := by
  rw [mixed_iff_period_derivative_zero hχ cF, mixed_iff_period_derivative_zero hψ cH, hs, hp]

/-- The ordinary readout of the inner function (`rt:ordinary-readout`, first clause): the outer
area and the inner function are read from the parent at the period. -/
theorem ordinary_readout {χ : Chart} (hχ : χ.IsProperOrdinary) :
    terminalOrder (cellSchur χ.parent) χ.period.toNat = χ.D.card ∧
      innerReadout (cellSchur χ.parent) χ.period.toNat = cellSchur χ.ω.E :=
  ⟨(factor_recovery hχ).1, (factor_recovery hχ).2.1⟩

/-- The mixed ribbon inverse: two legal mixed charts with ribbon outers, equal periods and equal
parent functions have equal inner functions and equal outer functions. -/
theorem mixed_readout {χ ψ : Chart} (hχ : χ.IsProperLegal) (hψ : ψ.IsProperLegal)
    (hmχ : χ.ω.case.IsMixed) (hmψ : ψ.ω.case.IsMixed)
    (hDχ : IsRibbon χ.D) (hDψ : IsRibbon ψ.D)
    (hp : χ.period = ψ.period) (hs : cellSchur χ.parent = cellSchur ψ.parent) :
    cellSchur χ.ω.E = cellSchur ψ.ω.E ∧ cellSchur χ.D = cellSchur ψ.D :=
  mixed_factor_recovery hχ.2.2.2 hψ.2.2.2 hmχ hmψ hDχ hDψ hp hs

end SkewRibbonRecognition
