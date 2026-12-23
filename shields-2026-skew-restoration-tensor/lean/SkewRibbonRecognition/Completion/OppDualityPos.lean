-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OppDualityPos.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OppDualityPos.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OppDualityPos.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineDeckOppAnti

/-!
# Outside positions of `L` and `L.anti`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`, step one of
`OppositeDualityAnti`: every numerator outside position `p` of `L` is a denominator outside position
of `L.anti`, and conversely, at the same integer.  The entry-wise identity itself is not proved here.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

variable {L : LandingData}

/-- The denominator outside coordinate of `L.anti` at the position of a numerator coordinate of `L`. -/
noncomputable def oppG (hW : L.μ.W.Nonempty) (p : OutsideP L.μ.E L.μ.width) :
    OutsideG (L.anti hW).μ.E (L.anti hW).μ.width :=
  ⟨p.val, by rw [availableCols_anti hW]; exact p.property⟩

theorem oppG_val (hW : L.μ.W.Nonempty) (p : OutsideP L.μ.E L.μ.width) :
    ((oppG hW p : OutsideG (L.anti hW).μ.E (L.anti hW).μ.width) : ℤ) = p := rfl

theorem oppG_injective (hW : L.μ.W.Nonempty) : Function.Injective (oppG hW) :=
  fun a b h => Subtype.ext (by simpa [oppG] using congrArg Subtype.val h)

theorem oppG_surjective (hW : L.μ.W.Nonempty) : Function.Surjective (oppG hW) := fun g =>
  ⟨⟨g.val, by rw [← availableCols_anti hW]; exact g.property⟩, Subtype.ext rfl⟩

/-- The positional part of `OppositeDualityAnti`: the index choice `g = oppG p`. -/
theorem oppositeDualityAnti_positions (hW : L.μ.W.Nonempty) (p p' : OutsideP L.μ.E L.μ.width) :
    ∃ g g' : OutsideG (L.anti hW).μ.E (L.anti hW).μ.width,
      (g : ℤ) = p ∧ (g' : ℤ) = p' := ⟨oppG hW p, oppG hW p', rfl, rfl⟩

end SkewRibbonRecognition.Comparison
