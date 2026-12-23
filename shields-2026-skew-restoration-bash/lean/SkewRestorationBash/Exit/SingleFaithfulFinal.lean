/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleFaithfulTheta
import SkewRestorationBash.Exit.SingleFaithfulInj

/-!
# The faithful-residue injectivity, up to translation of the head
-/

namespace SkewRestorationBash

namespace Faithful

variable {F : Type*} [Field F]

/-- Heads up to translation: absence and unit are alone in their class, and two positive heads are
equivalent when one is a translate of the other. -/
def HeadEquiv : Head SkewGluing.Diagram → Head SkewGluing.Diagram → Prop
  | Head.absent, Head.absent => True
  | Head.unit, Head.unit => True
  | Head.pos B, Head.pos B' => ∃ u, B = SkewGluing.translate u B'
  | _, _ => False

/-- The faithful-residue injectivity, up to translation of the head: equal cleared residues of two
heads in the allowed class give equivalent heads.  The input `hΘinj` is the content of
`theta_injective` (positive heads with equal cleared residues are equal up to translation). -/
theorem faithful_residue {c sQ : F} (hc : c ≠ 0) (hQ : sQ ≠ 0)
    (Θ : SkewGluing.Diagram → F) (allowed : SkewGluing.Diagram → Prop)
    (hΘ0 : ∀ B, allowed B → Θ B ≠ 0) (hΘQ : ∀ B, allowed B → Θ B ≠ sQ)
    (hΘinj : ∀ B B', allowed B → allowed B' → Θ B = Θ B' → ∃ u, B = SkewGluing.translate u B')
    (h h' : Head SkewGluing.Diagram)
    (hA : ∀ B, h = Head.pos B → allowed B) (hA' : ∀ B, h' = Head.pos B → allowed B)
    (hres : clearedResidue c sQ Θ h = clearedResidue c sQ Θ h') : HeadEquiv h h' := by
  rcases h with _ | _ | B <;> rcases h' with _ | _ | B' <;> simp only [clearedResidue] at hres
  · trivial
  · exact absurd hres (mul_ne_zero hc hQ).symm
  · exact absurd hres (mul_ne_zero hc (hΘ0 B' (hA' B' rfl))).symm
  · exact absurd hres (mul_ne_zero hc hQ)
  · trivial
  · exact absurd (mul_left_cancel₀ hc hres) (hΘQ B' (hA' B' rfl)).symm
  · exact absurd hres (mul_ne_zero hc (hΘ0 B (hA B rfl)))
  · exact absurd (mul_left_cancel₀ hc hres).symm (hΘQ B (hA B rfl)).symm
  · exact hΘinj B B' (hA B rfl) (hA' B' rfl) (mul_left_cancel₀ hc hres)

end Faithful

end SkewRestorationBash
