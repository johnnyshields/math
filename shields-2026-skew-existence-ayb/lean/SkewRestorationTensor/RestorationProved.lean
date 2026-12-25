/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/RestorationProved.lean (cited tensor)
import SkewRestorationTensor.CorFiberFull
import SkewRestorationTensor.LemCellProved
import SkewRestorationTensor.NonribbonNativeSlots
import SkewRestorationTensor.NonribbonPrivateWords
import SkewRestorationTensor.RestorationAssemblyR2
/-!
# `thm:restoration` and `cor:fiber`, unconditional
Formalizes `thm:restoration` by strong induction on parent area (`sec:transfer`) and assembles the
clauses of `cor:fiber` (`sec:fiber`). The induction is simultaneous in pitch so it supplies
smaller-area charts for the nonribbon private-word and free-head arguments.
Sorry-free.
-/
namespace SkewRestorationTensor
open SkewGluing SkewRestorationClock.Words SkewRestorationClock

/-- `thm:restoration` at every pitch for parents of area `n`. At the nonribbon step the
private phases are constant and the head phases have at most two varying labels. -/
private theorem restorationAt_all_pitches (n : ℕ) : ∀ p, RestorationAt p n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p
    apply restorationAt_of_nonribbon ribbonSpanningHeadInclusions_proved
    intro F χ hχ hp hch hn hD H hH hS
    obtain ⟨K, hK⟩ := nonribbonPrivate_of_cell_and_return lemCellMark_proved
      (nonribbon_private_return p) n (fun m hm => ih m hm p) F χ hχ hp hch hn hD H hH hS
    have hN := nonribbon_native_slots hχ hp hch hD hH hS
      (fun m hm => pitchAt_of_restorationAt (ih m (hn ▸ hm)))
    have hspanF := (chart_numerics_of_isChartOf hp.symm hχ hch).1
    have hspanH :=
      (span_eq_of_cellSchur_eq hH (isConnectedSkew_of_chart hχ hch) hS).trans hspanF
    exact varies_le_two_of_private_native hspanH hK hN

/-- `thm:restoration` at every pitch and every area of the parent. -/
theorem restorationAt_proved (p n : ℕ) : RestorationAt p n :=
  restorationAt_all_pitches n p

/-- **`thm:restoration`**: for each connected mate `H` of a proper pitch-`p` chart, exactly two
residues vary, and `H` admits a proper chart of the same pitch and width. -/
theorem restoration_proved {F H : Diagram} {χ : Chart} {p : ℕ} (hχ : χ.IsProperLegal)
    (hp : χ.period = p) (hch : χ.IsChartOf F) (hH : IsConnectedSkew H)
    (hS : cellSchur H = cellSchur F) : RestorationConclusion F χ p H :=
  restorationAt_proved p F.card F χ hχ hp hch rfl H hH hS
/-- **The variation bound** on every connected Schur mate of the parent of every proper chart. -/
theorem variationBound_proved : VariationBound := by
  intro χ q hχ hq H hH
  exact (restoration_proved hχ hq (⟨0, translate_zero.symm⟩ : χ.IsChartOf χ.parent)
    hH.1 hH.2).1.le
/-- **`cor:fiber`**: if no divisor `g | p` with `1 < g < p` is a proper pitch of the inner,
the connected Schur class is the prescribed marked fiber. -/
theorem fiber_class_eq_proved {χ : Chart} {p : ℕ} (hχ : χ.IsProperLegal) (hp : χ.period = p)
    (free : ∀ g, g ∣ p → 1 < g → g < p → ¬ HasProperPitch χ.ω.E g) :
    {H | connectedClass (cellSchur χ.parent) H} = fiberClass cellSchur χ.ω (cellSchur χ.D) :=
  fiber_class_eq_of_variationBound variationBound_proved hχ hp free
open scoped Classical in
/-- **`cor:fiber`**: the size of the normalized connected Schur class. -/
theorem fiber_ncard_proved {χ : Chart} {p : ℕ} (hχ : χ.IsProperLegal) (hp : χ.period = p)
    (free : ∀ g, g ∣ p → 1 < g → g < p → ¬ HasProperPitch χ.ω.E g) :
    (normalizedSchurClass χ.parent).ncard =
      if (∃ t, rotate χ.ω.E = translate t χ.ω.E)
      then (normalizedSchurClass χ.D).ncard else 2 * (normalizedSchurClass χ.D).ncard :=
  fiber_ncard_of_variationBound variationBound_proved hχ hp free
/-- **`cor:fiber` at prime pitch.** -/
theorem fiber_prime_proved {χ : Chart} {p : ℕ} (prime : p.Prime) (hχ : χ.IsProperLegal)
    (hp : χ.period = p) :
    {H | connectedClass (cellSchur χ.parent) H} = fiberClass cellSchur χ.ω (cellSchur χ.D) :=
  fiber_prime variationBound_proved prime hχ hp
/-- **`cor:fiber` for a source-minimal chart.** -/
theorem fiber_source_minimal_proved {χ : Chart} {F : Diagram} {p : ℕ}
    (hmin : χ.IsSourceMinimal F) (hp : χ.period = p) :
    {H | connectedClass (cellSchur χ.parent) H} = fiberClass cellSchur χ.ω (cellSchur χ.D) :=
  fiber_source_minimal variationBound_proved hmin hp
/-- **`cor:fiber`, passage to a minimal divisor pitch.** -/
theorem fiber_minimal_divisor_proved {χ : Chart} {p : ℕ} (hχ : χ.IsProperLegal)
    (hp : χ.period = p) :
    ∃ (g : ℕ) (ψ : Chart), g ∣ p ∧ 1 < g ∧ g ≤ p ∧ ψ.IsProperLegal ∧ ψ.IsChartOf χ.parent ∧
      ψ.period = g ∧ (∀ d, d ∣ g → 1 < d → d < g → ¬ HasProperPitch ψ.ω.E d) ∧
      {H | connectedClass (cellSchur χ.parent) H} = fiberClass cellSchur ψ.ω (cellSchur ψ.D) ∧
      (g < p → ∃ A : Diagram, (⟨A, ψ.ω⟩ : Chart).IsProperLegal ∧
        (⟨A, ψ.ω⟩ : Chart).IsChartOf χ.ω.E ∧
        {H | connectedClass (cellSchur χ.ω.E) H} = fiberClass cellSchur ψ.ω (cellSchur A)) :=
  fiber_minimal_divisor variationBound_proved hχ hp
/-- The two classification clauses of `cor:fiber`: each proper chart of a mate has inner `E`
or `E*`, and the connected Schur class is the prescribed fiber. -/
theorem cor_fiber_proved {χ : Chart} {p : ℕ} (hχ : χ.IsProperLegal) (hp : χ.period = p)
    (free : ∀ g, g ∣ p → 1 < g → g < p → ¬ HasProperPitch χ.ω.E g) :
    (∀ (H : Diagram) (ψ : Chart), connectedClass (cellSchur χ.parent) H → ψ.IsProperLegal →
      ψ.IsChartOf H → ψ.period = p →
      ∃ t, ψ.ω.E = translate t χ.ω.E ∨ ψ.ω.E = translate t (rotate χ.ω.E)) ∧
    {H | connectedClass (cellSchur χ.parent) H} = fiberClass cellSchur χ.ω (cellSchur χ.D) :=
  ⟨fun _ _ hH hψ hψH hψp => fiber_inner_E_or_turn hχ hp free hH hψ hψH hψp,
    fiber_class_eq_proved hχ hp free⟩
end SkewRestorationTensor
