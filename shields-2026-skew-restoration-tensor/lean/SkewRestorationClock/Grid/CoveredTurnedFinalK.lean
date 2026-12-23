/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/CoveredTurnedFinalK.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.CoveredTurnedStartK

/-!
# `CoveredTurnedDevInd` with the mark of the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(sec:compensation: "Hence `J_t` is native and `lem:extension` extends both ratios through `S`").

`CoveredTurnedDevIndK` is `Compensation.CoveredTurnedDevInd` with the mark of the mate a legal mark `ωK`
with the windows of the mate (`lem:windows`), not the mark `χ.ω` of the source.  Every case (no large
component, end, interior, start) is proved with `ωK`; the start case with a greatest component whose head is
free in the turned read needs `TurnedGreatestNativeK`, the first sentence of `lem:free-action` at `a = t`
in the turned read for the mark `ωK`.  `coveredTurnedDevIndK_of_tgnK` is the assembly.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell SkewRestorationClock.Compensation SkewRestorationClock.Domino
  SkewRestorationClock.Probes PowerSeries Matrix

set_option maxHeartbeats 3200000

/-- **The first sentence of `lem:free-action` at `a = t` in the turned read, for the mark of the mate**
(`FreeNative` of the head `t` for the half-turn of `ωK`): the greatest large span `t` of the mate, the head
`t` not covered in the turned read. -/
def TurnedGreatestNativeK : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ (ωK : MarkedInner), ωK.IsLegal → ωK.period = p → WindowsAgree p ωK.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w → ωK.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ t,
      (∃ a₁, LargeComp PH p w a₁ t) → (∀ a₁ l₁, LargeComp PH p w a₁ l₁ → l₁ ≤ t) →
      ¬ (∃ a₂ l₂, LargeComp PH.rotate p w a₂ l₂ ∧ 0 < a₂ ∧ a₂ ≤ t ∧ t ≤ a₂ + l₂) →
      FreeNative PH.rotate ωK.rotate p (M' + 1) t

theorem coveredTurnedDevIndStartK_of_tgnK (hN : TurnedGreatestNativeK) : CoveredTurnedDevIndStartK := by
  intro n ih F χ p hχ hF hcardn hD H hH hS ωK hωK hperK hwin r PH v hHv w hwid hwK M' hM' j hj1 hjM c1 c2 hmir
    ⟨a₀, l, hLC, ha₀⟩
  by_cases hg : (∃ a₁ l₁, LargeComp PH p w a₁ l₁ ∧ l < l₁) ∨
      (∃ a₂ l₂, LargeComp PH.rotate p w a₂ l₂ ∧ 0 < a₂ ∧ a₂ ≤ l ∧ l ≤ a₂ + l₂)
  · exact coveredTurnedDevIndStartK_gridded n ih F χ p hχ hF hcardn hD H hH hS ωK hωK hperK hwin PH v hHv hwid hwK hM'
      j hj1 hjM ⟨a₀, l, hLC, ha₀, hg.elim Or.inl (fun h => Or.inr (Or.inl h))⟩
  · have hall : ∀ a₁ l₁, LargeComp PH p w a₁ l₁ → l₁ ≤ l := by
      intro a₁ l₁ h1
      by_contra hcon
      exact hg (Or.inl ⟨a₁, l₁, h1, by omega⟩)
    have h2 : ¬ ∃ a₂ l₂, LargeComp PH.rotate p w a₂ l₂ ∧ 0 < a₂ ∧ a₂ ≤ l ∧ l ≤ a₂ + l₂ :=
      fun h => hg (Or.inr h)
    have hnat := hN n ih F χ p hχ hF hcardn hD H hH hS ωK hωK hperK hwin PH v hHv hwid hwK hM' l ⟨a₀, hLC⟩ hall h2
    exact coveredTurnedDevIndStartK_gridded n ih F χ p hχ hF hcardn hD H hH hS ωK hωK hperK hwin PH v hHv hwid hwK hM'
      j hj1 hjM ⟨a₀, l, hLC, ha₀, Or.inr (Or.inr ⟨hall, hnat⟩)⟩

theorem coveredTurnedDevIndK_of_tgnK (hN : TurnedGreatestNativeK) : CoveredTurnedDevIndK :=
  coveredTurnedDevIndK_of_cov (coveredTurnedDevIndCovK_of_start (coveredTurnedDevIndStartK_of_tgnK hN))

/-- The statement with the mark of the source is the case `ωK = χ.ω` of the statement with the mark of the
mate. -/
theorem coveredTurnedDevInd_of_K (h : CoveredTurnedDevIndK) : Compensation.CoveredTurnedDevInd := by
  intro n ih F χ p hχ hF hcardn hD H hH hS hwin r PH v hHv w hwid M' hM' j hj1 hjM c1 c2 hmir
  exact h n ih F χ p hχ hF hcardn hD H hH hS χ.ω hχ.1.2.2.2 hχ.2 hwin PH v hHv hwid hwid hM' j hj1 hjM
    c1 c2 hmir

end SkewRestorationClock.Grid
