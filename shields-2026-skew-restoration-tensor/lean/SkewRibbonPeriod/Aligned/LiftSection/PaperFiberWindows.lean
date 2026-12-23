-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PaperFiberWindows.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PaperFiberWindows.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PaperFiberWindows.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Lift.FineFactor
import SkewRibbonPeriod.Aligned.LiftSection.RowMap
import SkewRibbonPeriod.Aligned.LiftSection.ProbeLists
import SkewRibbonPeriod.Aligned.LiftSection.TransportWindows

/-!
# The windows of a member of the fine fiber

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`): "By the
original fine minimum, `lem:oim`, `lem:lower-full` give it that same fine marked factor", read on
the beta lists below the period.

A connected `V` of area below `n` with the function of `Z ∘_η U` lies in the full fiber of `η`
(`fine_factor`), so it is a translate of `η ∘ A` or of `η* ∘ A`.  Against `U` in the first case
and the half-turn of `U` in the second, the lists of `V` below the period are those of the inner
(`window_compose_self`), and the inner has the same row map as `η`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor

/-- **A member of the fine fiber has the end window of a transport of `U`.** -/
theorem paper_fiber_windows {n : ℕ} {F H : Diagram} {χ' : Chart} (hset : AlignedSetting n F H χ')
    (hs : cellSchur F = cellSchur H) (hηl : χ'.ω.IsLegal) (hemp : χ'.ω.IsEmptyMark)
    {Z V : Diagram} (hZ : IsConnectedSkew Z) (hZ2 : 2 ≤ Z.card)
    (hV : connectedClass (cellSchur (χ'.ω.compose Z)) V) (hVn : V.card < n) :
    ∃ U : Diagram, IsConnectedSkew U ∧ (span U : ℤ) = χ'.period ∧
      (∀ j : ℕ+, cellSchur ((emptyMarkH U).compose (rowCells 0 ((j : ℕ) : ℤ))) =
        cellSchur (χ'.ω.compose (rowCells 0 ((j : ℕ) : ℤ)))) ∧
      (∀ x ∈ betaX V, 0 < x → x < χ'.period → x ∈ betaX U) ∧
      (∀ y ∈ betaY U, y ∈ betaY V) := by
  obtain ⟨V', ⟨A, hA, -, -, hcase⟩, t, rfl⟩ := fine_factor hset hs hZ hZ2 hV hVn
  have hLE : χ'.ω.IsLegalEmpty := ⟨hηl, hemp.1⟩
  have hEc : IsConnectedSkew χ'.ω.E := hηl.1.1
  have hspE : (span χ'.ω.E : ℤ) = χ'.ω.period := MarkedInner.IsLegalEmpty.span_eq hLE
  rcases hcase with rfl | rfl
  · obtain ⟨hw1, hw2⟩ := window_compose_self hLE hA hspE
    have hc : IsConnectedSkew (χ'.ω.compose A) := hηl.isConnectedSkew_compose hA
    refine ⟨χ'.ω.E, hEc, hspE, fun j => ?_, fun x hx h0 hlt => hw1 x ?_ h0 hlt,
      fun y hy => ?_⟩
    · rw [← MarkedInner.eq_emptyMarkH hemp]
    · rwa [mem_betaX_translate hc] at hx
    · rw [mem_betaY_translate hc]; exact hw2 y hy
  · have hLE' : χ'.ω.rotate.IsLegalEmpty := isLegalEmpty_rotate hLE
    have hspE' : (span χ'.ω.rotate.E : ℤ) = χ'.ω.rotate.period :=
      MarkedInner.IsLegalEmpty.span_eq hLE'
    obtain ⟨hw1, hw2⟩ := window_compose_self hLE' hA hspE'
    have hc : IsConnectedSkew (χ'.ω.rotate.compose A) := hLE'.1.isConnectedSkew_compose hA
    refine ⟨χ'.ω.rotate.E, hLE'.1.1.1, hspE', fun j => ?_, fun x hx h0 hlt => hw1 x ?_ h0 hlt,
      fun y hy => ?_⟩
    · have hemp' : χ'.ω.rotate.IsEmptyMark := MarkedInner.isEmptyMark_rotate hEc hemp
      rw [← MarkedInner.eq_emptyMarkH hemp', compositionMap_X_of_empty hemp'.1 j |>.symm,
        compositionMap_rotate, compositionMap_X_of_empty hemp.1 j]
    · rwa [mem_betaX_translate hc] at hx
    · rw [mem_betaY_translate hc]; exact hw2 y hy

end SkewRibbonPeriod
