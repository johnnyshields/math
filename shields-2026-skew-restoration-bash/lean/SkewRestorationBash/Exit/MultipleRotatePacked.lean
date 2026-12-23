/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED from SkewRestorationBash/NativeSelectedStarts.lean (private
-- `interior_rotate_shift`).
import SkewRestorationBash.Exit.MultiplePacked

/-!
# Packedness is preserved by the half-turn

The interior of the half-turned outer diagram is the half-turn of its interior, shifted by one
cell.  So the number of components of the interior and the sum of their spans, and hence the packing
identity `span D = #components + 1 + ∑ span`, are the same for `rotate D`.
-/

namespace SkewRestorationBash

open SkewGluing SkewRibbonPeriod

private theorem interior_rotate_shift' (F : Diagram) :
    CornerGluing.diagramInterior (SkewGluing.rotate F) =
      translate (-CornerGluing.eCell) (SkewGluing.rotate (CornerGluing.diagramInterior F)) := by
  ext x
  rw [mem_translate, sub_neg_eq_add, mem_rotate]
  change (x ∈ (SkewGluing.rotate F).filter
      (fun z => z + CornerGluing.eCell ∈ SkewGluing.rotate F)) ↔
    -(x + CornerGluing.eCell) ∈ F.filter (fun z => z + CornerGluing.eCell ∈ F)
  simp only [Finset.mem_filter, mem_rotate]
  rw [show -(x + CornerGluing.eCell) + CornerGluing.eCell = -x by abel, and_comm]

/-- The packing identity of the outer diagram holds for its half-turn. -/
theorem packed_rotate {D : Diagram}
    (h : span D = (edgeComponents (interior D)).card + 1 +
      ∑ C ∈ edgeComponents (interior D), span C) :
    span (rotate D) = (edgeComponents (interior (rotate D))).card + 1 +
      ∑ C ∈ edgeComponents (interior (rotate D)), span C := by
  classical
  have hI : interior (rotate D) =
      SkewGluing.translate (-CornerGluing.eCell) (rotate (interior D)) := interior_rotate_shift' D
  have hE : edgeComponents (interior (rotate D)) =
      ((edgeComponents (interior D)).image rotate).image (SkewGluing.translate (-CornerGluing.eCell)) := by
    rw [hI, edgeComponents_translate, edgeComponents_rotate]
  have hinj : Function.Injective ((SkewGluing.translate (-CornerGluing.eCell)) ∘ (rotate : Diagram → Diagram)) :=
    (SkewGluing.translate_injective' _).comp rotate_injective
  have hE' : edgeComponents (interior (rotate D)) =
      (edgeComponents (interior D)).image ((SkewGluing.translate (-CornerGluing.eCell)) ∘ rotate) := by
    rw [hE, Finset.image_image]
  rw [span_rotate, hE', Finset.card_image_of_injective _ hinj,
    Finset.sum_image (fun x _ y _ hxy => hinj hxy)]
  have hs : ∀ C : Diagram, span ((SkewGluing.translate (-CornerGluing.eCell)) (rotate C)) = span C := by
    intro C
    rw [SkewGluing.span_translate, SkewGluing.span_rotate]
  simp only [Function.comp_apply, hs]
  exact h

end SkewRestorationBash
