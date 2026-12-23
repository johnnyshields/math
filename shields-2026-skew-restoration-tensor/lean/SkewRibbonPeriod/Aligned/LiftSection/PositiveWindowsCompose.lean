-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveWindowsCompose.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveWindowsCompose.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveWindowsCompose.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PaperTransportWindows
import SkewRibbonPeriod.Aligned.LiftSection.PositiveInnerCalibration

/-!
# The first window of a composite against the inner of its own mark

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`), for a mark of
positive width.

For a legal mark `ω` of period `q`, of any width, and a connected outer `D`, the upper list of
`ω ∘ D` strictly between `0` and `q` lies in the upper list of `ω.E`, and the lower list of `ω.E`
below `q` lies in the lower list of `ω ∘ D` (`positive_window_compose`).  Applied to the two members
of the fine fiber, `η ∘ A` and `η* ∘ A`, with the window of the parent
(`paper_parent_window`, `paper_window_profile`), this gives the end windows of the source against
`η.E` or against the half-turn of `η`'s inner (`positive_endWindowsT`).

Checked by `scripts/check_positive_end_windows.py`.

**Differs from the paper's route.**  No emptiness is used: the first `q - 1` bits of the composite
are those of the inner for every legal mark, and the lists of the inner are cut at `q`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor

/-- **The first window of a composite against the inner of its own mark.** -/
theorem positive_window_compose {ω : MarkedInner} (hω : ω.IsLegal) {D : Diagram}
    (hD : IsConnectedSkew D) :
    (∀ x ∈ betaX (ω.compose D), 0 < x → x < ω.period → x ∈ betaX ω.E) ∧
      (∀ y ∈ betaY ω.E, y < ω.period → y ∈ betaY (ω.compose D)) := by
  have hEc : IsConnectedSkew ω.E := hω.1.1
  have hc : IsConnectedSkew (ω.compose D) := hω.isConnectedSkew_compose hD
  have hspan := MarkedInner.span_compose hD hω
  have hD1 : (1 : ℤ) ≤ span D := by exact_mod_cast span_pos hD
  have hw : (0 : ℤ) ≤ ω.width := by positivity
  have hspE := hω.1.span_eq
  have hper : 0 < ω.period := hω.period_pos
  have hF : ω.period ≤ (span (ω.compose D) : ℤ) := by nlinarith
  constructor
  · intro x hx h0 hlt
    rw [betaX_iff_word hc] at hx
    rw [betaX_iff_word hEc]
    rcases hx with rfl | ⟨h1, -, h3⟩
    · omega
    · right
      refine ⟨h1, by omega, ?_⟩
      rw [← hω.wordB_compose_first hD h1 (by omega)]; exact h3
  · intro y hy hlt
    rw [betaY_iff_word hEc] at hy
    rw [betaY_iff_word hc]
    rcases hy with rfl | ⟨h1, -, h3⟩
    · exact Or.inl rfl
    · right
      refine ⟨h1, by omega, ?_⟩
      rw [hω.wordA_compose_first hD h1 (by omega)]; exact h3

/-- **A member of the fine fiber has the end window of the inner of the fine mark or of its
half-turn**, for a fine mark of any width. -/
theorem positive_fiber_windows {n : ℕ} {F H : Diagram} {χ' : Chart}
    (hset : AlignedSetting n F H χ') (hs : cellSchur F = cellSchur H) (hηl : χ'.ω.IsLegal)
    {Z V : Diagram} (hZ : IsConnectedSkew Z) (hZ2 : 2 ≤ Z.card)
    (hV : connectedClass (cellSchur (χ'.ω.compose Z)) V) (hVn : V.card < n) :
    ∃ ν : MarkedInner, (ν = χ'.ω ∨ ν = χ'.ω.rotate) ∧ ν.IsLegal ∧ ν.period = χ'.ω.period ∧
      (∀ x ∈ betaX V, 0 < x → x < χ'.ω.period → x ∈ betaX ν.E) ∧
      (∀ y ∈ betaY ν.E, y < χ'.ω.period → y ∈ betaY V) := by
  obtain ⟨V', ⟨A, hA, -, -, hcase⟩, t, rfl⟩ := fine_factor hset hs hZ hZ2 hV hVn
  rcases hcase with rfl | rfl
  · obtain ⟨hw1, hw2⟩ := positive_window_compose hηl hA
    have hc : IsConnectedSkew (χ'.ω.compose A) := hηl.isConnectedSkew_compose hA
    refine ⟨_, Or.inl rfl, hηl, rfl, fun x hx h0 hlt => hw1 x ?_ h0 hlt, fun y hy hlt => ?_⟩
    · rwa [mem_betaX_translate hc] at hx
    · rw [mem_betaY_translate hc]; exact hw2 y hy hlt
  · have hηl' : χ'.ω.rotate.IsLegal := MarkedInner.isLegal_rotate hηl
    obtain ⟨hw1, hw2⟩ := positive_window_compose hηl' hA
    have hc : IsConnectedSkew (χ'.ω.rotate.compose A) := hηl'.isConnectedSkew_compose hA
    refine ⟨_, Or.inr rfl, hηl', rfl, fun x hx h0 hlt => hw1 x ?_ h0 hlt, fun y hy hlt => ?_⟩
    · rwa [mem_betaX_translate hc] at hx
    · rw [mem_betaY_translate hc]; exact hw2 y hy hlt

end SkewRibbonPeriod
