-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingGradient4Phases.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingGradient4Phases.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingGradient4Phases.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingGradient2Landing

/-!
# The middle phases of the half-turn of a mark

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, equation
`ph:ordinary-baseline` ("after summing the two coarse orientations"): the phases of the half-turn
of a nonempty mark are `(w - t, w - s)` (`isPhases_rotate`), so the half-turn carries the same
phases `(s, t)` exactly when `s + t = w` (`hasPhases_rotate`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

variable {ω : MarkedInner}

/-- The phases of the half-turn of a nonempty legal mark. -/
theorem isPhases_rotate (h : ω.IsLegalNonempty) {s t : ℤ} (hp : ω.IsPhases s t) :
    ω.rotate.IsPhases (ω.widthZ - t) (ω.widthZ - s) := by
  obtain ⟨hs1, hs2, ht1, ht2, hlow, hup⟩ := hp
  have hw : ω.rotate.widthZ = ω.widthZ := MarkedInner.widthZ_rotate ω
  refine ⟨by omega, by rw [hw]; omega, by omega, by rw [hw]; omega, ?_, ?_⟩
  · intro a ha0 ha1
    rw [hw] at ha1
    have e : ω.TailUpper (ω.widthZ - 1 - a) ↔ ω.rotate.TailLower a := by
      rw [h.tailUpper_iff]
      have : ω.widthZ - 1 - (ω.widthZ - 1 - a) = a := by ring
      rw [this]
    rw [← e, hup (ω.widthZ - 1 - a) (by omega) (by omega)]
    omega
  · intro a ha0 ha1
    rw [hw] at ha1
    rw [h.rotate.tailUpper_iff, MarkedInner.rotate_rotate, hw]
    rw [hlow (ω.widthZ - 1 - a) (by omega) (by omega)]
    omega

/-- The half-turn of a legal mark with phases `(s, t)` has the same phases when `s + t = w`. -/
theorem hasPhases_rotate (hω : ω.IsLegal) {s t : ℤ} (h : ω.HasPhases s t)
    (hst : s + t = ω.width) : ω.rotate.HasPhases s t := by
  rcases h with ⟨hW, rfl, rfl⟩ | ⟨hW, hp⟩
  · left
    refine ⟨?_, rfl, rfl⟩
    ext x
    simp [MarkedInner.rotate, MarkedInner.upper, hW, SkewGluing.rotate, SkewGluing.translate]
  · right
    have hl : ω.IsLegalNonempty := ⟨hω, hW⟩
    refine ⟨hl.rotate.2, ?_⟩
    have := isPhases_rotate hl hp
    have e1 : ω.widthZ - t = s := by unfold MarkedInner.widthZ; omega
    have e2 : ω.widthZ - s = t := by unfold MarkedInner.widthZ; omega
    rwa [e1, e2] at this

end SkewRibbonRecognition.Comparison
