-- TODO-COPIED: skew-area-induction/lean/GluingCore/SmallOverlap/RotateRoot.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/GluingCore/SmallOverlap/RotateRoot.lean
-- TODO-COPIED: skew-corner-descent/lean/GluingCore/SmallOverlap/RotateRoot.lean
-- TODO-COPIED: skew-restoration-clock/lean/GluingCore/SmallOverlap/RotateRoot.lean (dependency closure of the cell admission)
/- TODO-COPIED: adapted from
`skew-gluing/lean/CornerGluing/SmallOverlap/RotateRoot.lean`. -/
import GluingCore.SmallOverlap.RootFacts

/-!
# Rotation of a proper root

Formalizes `shields-2026-skew-gluing.tex`, «Period words, line inners, and small
overlaps» (`lem:gluing-small`), the reduction of case (c) to case (d) by rotation.

`Chart.IsProperRoot.rotate`: a proper root of period `p` of `F` rotates to a proper root of the
same period of the rotated diagram, with the same width and the rotated attachment case.

Sorry-free.
-/

namespace GluingCore

open MarkedInner

theorem Chart.IsProperRoot.rotate {χ : Chart} {F : Diagram} {p : ℕ} (h : χ.IsProperRoot F p) :
    χ.rotate.IsProperRoot (GluingCore.rotate F) p := by
  obtain ⟨hp, ⟨t, ht⟩, hq⟩ := h
  refine ⟨hp.rotate, ⟨-t, ?_⟩, hq⟩
  rw [Chart.parent_rotate hp, ht, rotate_translate_eq]

theorem Chart.rotate_ω (χ : Chart) : χ.rotate.ω = χ.ω.rotate := rfl

theorem Chart.rotate_width (χ : Chart) : χ.rotate.ω.width = χ.ω.width := width_rotate _

end GluingCore
