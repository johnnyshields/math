-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/CaseBSlots.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/CaseBSlots.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/CaseBSlots.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.HnzBranch

/-!
# The closed words of a case-(b) ordinary finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient` ("the opposite field uses
`s* = v - t` and its own ..."): for an ordinary finer of case `(b)` the antitransposition `μ.anti` is
case `(a)` with the same phases (`isPhases_anti`), and the closed words of `AT(E)` are the
complements of the other word (`Xw_antitranspose`, `Yw_antitranspose`).  So the slots and the period
of the closed words of a case-(b) finer are those of case (a) with `X` and `Y` interchanged:

* `ordinaryB_phases`: `1 ≤ s ≤ v`, `0 ≤ t < v`;
* `ordinaryB_slots`: `Y_J(s) = 1`, `X_J(t) = 0`, `Y_J(r + s) = 0`, `X_J(r + t) = 1`;
* `ordinaryB_period`: for `1 ≤ x ≤ v - 1`, `x ≠ s → Y_J(x) = Y_J(r + x)` and
  `x ≠ t → X_J(x) = X_J(r + x)`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

section FinerB

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .b) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty)

include hl hc hph hW

theorem caseB_anti_data :
    μ.anti.IsLegal ∧ μ.anti.case = .a ∧ μ.anti.IsPhases s t ∧ μ.anti.W.Nonempty ∧
      μ.anti.E = antitranspose μ.E ∧ μ.anti.period = μ.period ∧ μ.anti.width = μ.width := by
  have hLN : μ.IsLegalNonempty := ⟨hl, hW⟩
  refine ⟨MarkedInner.isLegal_anti hl hW, ?_, hLN.isPhases_anti hph, ?_, rfl,
    MarkedInner.period_anti μ, MarkedInner.width_anti μ⟩
  · rw [MarkedInner.anti_case, hc]; rfl
  · rw [MarkedInner.anti_W]
    exact hW.image _

theorem ordinaryB_phases : 1 ≤ s ∧ s ≤ μ.width ∧ 0 ≤ t ∧ t < μ.width := by
  obtain ⟨hl', hc', hph', hW', -, -, hw⟩ := caseB_anti_data hl hc hph hW
  rw [← hw]
  exact ordinary_phases hl' hc' hph' hW'

/-- The slots of a case-(b) ordinary finer: `X` and `Y` are interchanged. -/
theorem ordinaryB_slots :
    Yw μ.E s = 1 ∧ Xw μ.E t = 0 ∧ Yw μ.E (μ.period + s) = 0 ∧ Xw μ.E (μ.period + t) = 1 := by
  obtain ⟨hl', hc', hph', hW', hE, hp, hw⟩ := caseB_anti_data hl hc hph hW
  obtain ⟨h1, h2, h3, h4⟩ := ordinary_slots hl' hc' hph' hW'
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinaryB_phases hl hc hph hW
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hr, hsp⟩ := period_span hl
  simp only [hE, hp] at h1 h2 h3 h4
  have hspan : (span (antitranspose μ.E) : ℤ) = span μ.E := by rw [span_antitranspose]
  rw [Xw_antitranspose hJ (by omega) (by omega)] at h1
  rw [Xw_antitranspose hJ (by omega) (by omega)] at h3
  rw [Yw_antitranspose hJ (by omega) (by omega)] at h2 h4
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- The closed words of a case-(b) finer repeat with the period off the slots. -/
theorem ordinaryB_period {x : ℤ} (h1 : 1 ≤ x) (h2 : x ≤ μ.width - 1) :
    (x ≠ s → Yw μ.E x = Yw μ.E (μ.period + x)) ∧
      (x ≠ t → Xw μ.E x = Xw μ.E (μ.period + x)) := by
  obtain ⟨hl', hc', hph', hW', hE, hp, hw⟩ := caseB_anti_data hl hc hph hW
  have hP := ordinary_period hl' hc' hph' hW' (x := x) h1 (by rw [hw]; exact h2)
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hr, hsp⟩ := period_span hl
  simp only [hE, hp] at hP
  refine ⟨fun hxs => ?_, fun hxt => ?_⟩
  · have := hP.1 hxs
    rw [Xw_antitranspose hJ (by omega) (by omega),
      Xw_antitranspose hJ (by omega) (by omega)] at this
    omega
  · have := hP.2 hxt
    rw [Yw_antitranspose hJ (by omega) (by omega),
      Yw_antitranspose hJ (by omega) (by omega)] at this
    omega

end FinerB

end SkewRibbonRecognition.Comparison
