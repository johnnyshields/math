-- TODO-COPIED: skew-area-induction/lean/SkewMarkedFactor/DiscreteMarkGeometry.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-marked-factor/lean/SkewMarkedFactor/DiscreteMarkGeometry.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
import SkewMarkedFactor.MarkAtlas
import SkewGluing.Local.Final

/-!
# Mark geometry for discrete-outer comparison

«Discrete interiors at a common period» (`sec:discrete`, `lem:mixed-atlas`,
`thm:discrete-transport`) of `shields-2026-skew-marked-factor.tex`.
-/

namespace SkewMarkedFactor
open SkewGluing

/-- A mixed legal mark is the only legal mark on its inner at its period. -/
theorem mixed_mark_unique {η θ : MarkedInner}
    (hη : η.IsReadoutLegal) (hθ : θ.IsReadoutLegal) (hm : η.case.IsMixed)
    (hE : θ.E = η.E) (hp : θ.period = η.period) : θ = η := by
  classical
  have hW : η.W.Nonempty := by
    by_contra hn
    obtain he | he := MarkAtlas.empty_cases hη (Finset.not_nonempty_iff_eq_empty.mp hn)
    · have hc : η.case = .a := congrArg MarkedInner.case he
      simp [hc, AttachCase.IsMixed] at hm
    · have hc : η.case = .b := congrArg MarkedInner.case he
      simp [hc, AttachCase.IsMixed] at hm
  have hWθ := MarkAtlas.nonempty_of_width_eq (MarkAtlas.width_eq hη hθ hE hp) hW
  have hlη := (MarkedInner.readoutLegal_iff_of_nonempty hW).mp hη
  have hlθ := (MarkedInner.readoutLegal_iff_of_nonempty hWθ).mp hθ
  have hw := MarkAtlas.width_eq hη hθ hE hp
  rcases hlη.displacement_adjacent hlθ hW hWθ hE hw with hv | hv | hv
  · exact hlη.eq_of_displacement hlθ hW hWθ hE hv
  · have hb := (hlη.double_cases hlθ hW hWθ hE hw hv).1
    simp [hb, AttachCase.IsMixed] at hm
  · have ha := (hlθ.double_cases hlη hWθ hW hE.symm hw.symm hv).2
    simp [ha, AttachCase.IsMixed] at hm

/-- A mixed readout-legal mark cannot be the extra vertical empty edge. -/
theorem readoutLegal_isLegal_of_mixed {η : MarkedInner} (hl : η.IsReadoutLegal)
    (hm : η.case.IsMixed) : η.IsLegal := by
  rcases hl with hl | ⟨_, he⟩
  · exact hl
  · have hc : η.case = .b := congrArg MarkedInner.case he
    simp [hc, AttachCase.IsMixed] at hm

/-- Readout legality gives a connected skew composition, also at the vertical empty edge. -/
theorem readout_isConnectedSkew_compose {η : MarkedInner} (hη : η.IsReadoutLegal)
    {D : Diagram} (hD : IsConnectedSkew D) : IsConnectedSkew (η.compose D) := by
  rcases hη with hl | ⟨hE, he⟩
  · exact hl.isConnectedSkew_compose hD
  · have hg := ordinary_mark_gauge
      (MarkedInner.emptyMarkH_readoutLegal hE)
      (MarkedInner.emptyMarkV_readoutLegal hE) rfl (MarkAtlas.empty_period_eq η.E)
      rfl rfl (isConnectedSkew_antitranspose hD).2.1
    rw [antitranspose_antitranspose] at hg
    rw [he, ← hg]
    exact (emptyMarkH_isLegal hE).isConnectedSkew_compose (isConnectedSkew_antitranspose hD)

end SkewMarkedFactor
