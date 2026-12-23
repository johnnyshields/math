/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.LargeMateUnique
import SkewRestorationClock.Grid.FreeHeadDevLarge
import SkewRestorationClock.Grid.FreeActionIndLarge
import SkewRestorationClock.Grid.CoveredTurnedStart

/-!
# `CoveredTurnedDevInd` from the deviation at the large heads

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, sec:compensation: "Hence `J_t` is native and `lem:extension` extends both ratios
through `S`.  ... All singly free heads are now native").

`TurnedGreatestNativeAny`: the greatest large span `t` of the mate, with the head `t` free in the turned
read, is a native free head of the half-turned mate for the mark of the chart or its half-turn.
`turnedGreatestNativeAny_of_large`: this is `lem_free_action_ind_turned_large`, so it follows from
`MateMarkChoiceInd` and `FreeHeadDevFreeLarge`.  `coveredTurnedDevIndStart_of_tgnAny`: the start case of
`CoveredTurnedDevInd` follows: if the start component is a greatest one and the head `l` is free in the
turned read, the turned ratio is gridded through `l p + w` by `lem:extension` across the native head
`J_t` (`coveredTurnedDevIndStart_gridded`, third case); a native head for the half-turned mark is the
native head of the rotated chart.

`coveredTurnedDevInd_of_large`: `CoveredTurnedDevInd` from `MateMarkChoiceInd` and
`FreeZeroCornerDevIndLarge`, with no covered-turned input.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell SkewRestorationClock.Compensation SkewRestorationClock.Domino
  SkewRestorationClock.Probes PowerSeries Matrix

set_option maxHeartbeats 3200000

def TurnedGreatestNativeAny : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    WindowsAgree p χ.ω.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ t,
      (∃ a₁, LargeComp PH p w a₁ t) → (∀ a₁ l₁, LargeComp PH p w a₁ l₁ → l₁ ≤ t) →
      ¬ (∃ a₂ l₂, LargeComp PH.rotate p w a₂ l₂ ∧ 0 < a₂ ∧ a₂ ≤ t ∧ t ≤ a₂ + l₂) →
      ((WindowsAgree p χ.ω.E PH.rotate.cells ∧ FreeNative PH.rotate χ.ω p (M' + 1) t) ∨
        (WindowsAgree p χ.ω.rotate.E PH.rotate.cells ∧
          FreeNative PH.rotate χ.ω.rotate p (M' + 1) t))

theorem turnedGreatestNativeAny_of_large (hMC : MateMarkChoiceInd) (hDevL : FreeHeadDevFreeLarge) :
    TurnedGreatestNativeAny := by
  classical
  intro n ih F χ p hχ hF hcardn hD H hH hS hwin r PH v hHv w hwid M' hM' t ⟨a₁, hL1⟩ hall hnot
  subst hwid
  have hsp : Prof.span PH = (M' + 1) * p + χ.ω.width := by
    rw [span_mate_of_chart hχ hF hD hS PH v hHv, hM']
  obtain ⟨-, -, -, hp2, -⟩ := IsProperLegalOfPitch.span_data hχ hF
  obtain ⟨v', hHv'⟩ := rotate_mate_cells PH hHv
  obtain ⟨-, hR1⟩ := largeComp_rotate' hsp hL1
  have hfree : ∀ a₀ l, LargeMateComp (SkewGluing.rotate H) p χ.ω.width a₀ l →
      ¬ (a₀ ≤ t ∧ t ≤ a₀ + l) := by
    intro a₀ l hM ⟨h1, h2⟩
    have hc := (largeMateComp_iff PH.rotate hHv' p χ.ω.width a₀ l).1 hM
    exact hnot ⟨a₀, l, hc, hc.pos, h1, h2⟩
  have key := lem_free_action_ind_turned_large hMC hDevL n ih F χ p hχ hF hcardn hD H hH hS
    PH.rotate v' hHv' ⟨_, t, hR1⟩ t (Or.inr ⟨_, hR1⟩) hfree
  rw [hM'] at key
  exact key.2

theorem coveredTurnedDevIndStart_of_tgnAny (hN : TurnedGreatestNativeAny) :
    CoveredTurnedDevIndStart := by
  intro n ih F χ p hχ hF hcardn hD H hH hS hwin r PH v hHv w hwid M' hM' j hj1 hjM c1 c2 hmir
    ⟨a₀, l, hLC, ha₀⟩
  by_cases hg : (∃ a₁ l₁, LargeComp PH p w a₁ l₁ ∧ l < l₁) ∨
      (∃ a₂ l₂, LargeComp PH.rotate p w a₂ l₂ ∧ 0 < a₂ ∧ a₂ ≤ l ∧ l ≤ a₂ + l₂)
  · exact coveredTurnedDevIndStart_gridded n ih F χ p hχ hF hcardn hD H hH hS hwin PH v hHv hwid hM'
      j hj1 hjM ⟨a₀, l, hLC, ha₀, hg.elim Or.inl (fun h => Or.inr (Or.inl h))⟩
  · have hall : ∀ a₁ l₁, LargeComp PH p w a₁ l₁ → l₁ ≤ l := by
      intro a₁ l₁ h1
      by_contra hcon
      exact hg (Or.inl ⟨a₁, l₁, h1, by omega⟩)
    have h2 : ¬ ∃ a₂ l₂, LargeComp PH.rotate p w a₂ l₂ ∧ 0 < a₂ ∧ a₂ ≤ l ∧ l ≤ a₂ + l₂ :=
      fun h => hg (Or.inr h)
    rcases hN n ih F χ p hχ hF hcardn hD H hH hS hwin PH v hHv hwid hM' l ⟨a₀, hLC⟩ hall h2 with
      ⟨hw, hnat⟩ | ⟨hw, hnat⟩
    · -- the native head is for the mark `χ.ω`: use the rotated chart
      have hχ' : IsProperLegalOfPitch χ.rotate p := ⟨hχ.1.rotate, hχ.2⟩
      have hF' : χ.rotate.IsChartOf (SkewGluing.rotate F) := TwoRoots.chart_rotate hχ.1 hF
      have hD' : ¬ Ribbon.IsRibbon χ.rotate.D := by
        intro h
        apply hD
        have := Operators.isRibbon_rotate h
        rwa [show (SkewGluing.rotate χ.rotate.D) = χ.D from SkewGluing.rotate_rotate] at this
      have hS' : cellSchur H = cellSchur (SkewGluing.rotate F) := by
        rw [cellSchur_rotate]; exact hS
      have hn' : (SkewGluing.rotate F).card = n := by
        rw [← hcardn]; exact card_rotate_diagram F
      have hwin' : WindowsAgree p χ.rotate.ω.E H := by
        have h1 : WindowsAgree p χ.ω.rotate.E PH.cells := (windowsAgree_rotate_iff hχ.1 PH).2 hw
        have h2 := Domino.windowsAgree_translate_right (Y := χ.ω.rotate.E) PH.isConnectedSkew_cells.2.1 v h1
        rw [← hHv] at h2
        exact h2
      have hM'' : span χ.rotate.D = M' + 1 := by
        change span (SkewGluing.rotate χ.D) = M' + 1
        rw [span_rotate]; exact hM'
      have hnat' : FreeNative PH.rotate χ.rotate.ω.rotate p (M' + 1) l := by
        change FreeNative PH.rotate χ.ω.rotate.rotate p (M' + 1) l
        rw [MarkedInner.rotate_rotate]; exact hnat
      exact coveredTurnedDevIndStart_gridded n ih (SkewGluing.rotate F) χ.rotate p hχ' hF' hn' hD' H hH
        hS' hwin' PH v hHv ((MarkedInner.width_rotate _).trans hwid) hM'' j hj1 hjM
        ⟨a₀, l, hLC, ha₀, Or.inr (Or.inr ⟨hall, hnat'⟩)⟩
    · exact coveredTurnedDevIndStart_gridded n ih F χ p hχ hF hcardn hD H hH hS hwin PH v hHv hwid hM'
        j hj1 hjM ⟨a₀, l, hLC, ha₀, Or.inr (Or.inr ⟨hall, hnat⟩)⟩

/-- **`CoveredTurnedDevInd` from `MateMarkChoiceInd` and the zero-corner statement at the large heads**:
no covered-turned input. -/
theorem coveredTurnedDevInd_of_large (hMC : MateMarkChoiceInd) (hZ : FreeZeroCornerDevIndLarge) :
    CoveredTurnedDevInd :=
  coveredTurnedDevInd_of_start (coveredTurnedDevIndStart_of_tgnAny
    (turnedGreatestNativeAny_of_large hMC (freeHeadDevFreeLarge_of_inputs hMC hZ)))

theorem freeZeroCornerDevIndLarge_of_all (hZ : FreeZeroCornerDevInd) : FreeZeroCornerDevIndLarge := by
  intro n ih F χ p hχ hF hn hD H hH hS r PH v hHv M' hM' j hj1 hjM _ hfree c1 c2 hz1 hz2
  exact hZ n ih F χ p hχ hF hn hD H hH hS PH v hHv hM' j hj1 hjM hfree c1 c2 hz1 hz2

/-- **`FreeHeadDevFree` from `MateMarkChoiceInd` and `FreeZeroCornerDevInd` alone**: the covered-turned
input of `freeHeadDevFree_of_inputs_final_ind` is a theorem. -/
theorem freeHeadDevFree_of_mark_zeroCorner (hMC : MateMarkChoiceInd) (hZ : FreeZeroCornerDevInd) :
    FreeHeadDevFree :=
  freeHeadDevFree_of_inputs_final_ind hMC
    (coveredTurnedDevInd_of_large hMC (freeZeroCornerDevIndLarge_of_all hZ)) hZ

end SkewRestorationClock.Grid
