/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/CoveredTurnedCases.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.CoveredTurnedInterior

/-!
# `CoveredTurnedDevInd` for a mirror covered by a large component: end, interior, start

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(the clause "a free head opposite a covered one is native").

`CoveredTurnedDevIndCov` is `Compensation.CoveredTurnedDevInd` with the extra hypothesis that a large
component `LargeComp PH p w a₀ l` covers the mirror: `a₀ ≤ M' + 1 - j ≤ a₀ + l`.
`CoveredTurnedDevIndStart` is the case `a₀ = M' + 1 - j` (the mirror is the start head).
`coveredTurnedDevIndCov_of_start`: the end case (`a₀ + l = M' + 1 - j`) and the interior case are
theorems, so `CoveredTurnedDevIndCov` follows from the start case.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell SkewRestorationClock.Compensation SkewRestorationClock.Domino

def CoveredTurnedDevIndCov : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    WindowsAgree p χ.ω.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      ¬ (IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) ∧
        IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p + (w + 1))) →
      (∃ a₀ l, LargeComp PH p w a₀ l ∧ a₀ ≤ M' + 1 - j ∧ M' + 1 - j ≤ a₀ + l) →
      Cell.headDev (antiT (Prof.properPaddedInverse PH)) p w j = 0

def CoveredTurnedDevIndStart : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    WindowsAgree p χ.ω.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      ¬ (IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) ∧
        IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p + (w + 1))) →
      (∃ a₀ l, LargeComp PH p w a₀ l ∧ a₀ = M' + 1 - j) →
      Cell.headDev (antiT (Prof.properPaddedInverse PH)) p w j = 0

theorem coveredTurnedDevIndCov_of_start (hS : CoveredTurnedDevIndStart) : CoveredTurnedDevIndCov := by
  intro n ih F χ p hχ hF hcardn hD H hH hS' hwin r PH v hHv w hwid M' hM' j hj1 hjM c1 c2 hmir hcov
  obtain ⟨a₀, l, hc1, hlo, hhi⟩ := hcov
  rcases Nat.lt_or_ge a₀ (M' + 1 - j) with h1 | h1
  · rcases Nat.lt_or_ge (M' + 1 - j) (a₀ + l) with h2 | h2
    · exact coveredTurnedDevInd_interior n ih F χ p hχ hF hcardn hD H hH hS' hwin PH v hHv hwid hM'
        j hj1 hjM c1 c2 hmir ⟨a₀, l, hc1, h1, h2⟩
    · exact coveredTurnedDevInd_end n ih F χ p hχ hF hcardn hD H hH hS' hwin PH v hHv hwid hM' j hj1
        hjM c1 c2 hmir ⟨a₀, l, hc1, by omega⟩
  · exact hS n ih F χ p hχ hF hcardn hD H hH hS' hwin PH v hHv hwid hM' j hj1 hjM c1 c2 hmir
      ⟨a₀, l, hc1, by omega⟩

end SkewRestorationClock.Grid
