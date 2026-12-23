-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/AreaFacts.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/AreaFacts.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/AreaFacts.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.SpliceWeight
import SkewRibbonRecognition.Endpoints.CapsOfLanding
import SkewRibbonRecognition.Endpoints.WordHeights

/-!
# Areas of the caps and the splices

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-splice`).

The area of the beta diagram of the profile of a connected diagram is its number of cells.  A content
window of a diagram has at most as many cells as the diagram, so both caps have area at most `|W|`.
The area of a splice is the sum of the areas of its factors.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity SkewRibbonRecognition.Comparison

theorem betaWeight_profile {D : Diagram} (hD : IsConnectedSkew D) :
    betaWeight (betaDiagramOf (cellProfile D).2) = (D.card : ℤ) := by
  obtain ⟨v, hv⟩ := hD.exists_translate_cells
  have h1 : (D.card : ℤ) = ∑ i, ((cellProfile D).2.r i : ℤ) := by
    conv_lhs => rw [hv]
    rw [SkewGluing.translate, Finset.card_image_of_injective _ (add_left_injective _),
      Profile.card_cells]
    push_cast; rfl
  rw [h1]
  unfold betaWeight
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => (cellProfile D).2.xi_sub_zeta i

theorem card_contentWindow_le (D : Diagram) (lo hi : ℤ) :
    (contentWindow D lo hi).card ≤ D.card := by
  unfold contentWindow SkewGluing.normalize SkewGluing.translate
  calc _ ≤ ((SkewGluing.normalize D).filter fun x => lo ≤ content x ∧ content x ≤ hi).card := by
        exact Finset.card_image_le
    _ ≤ (SkewGluing.normalize D).card := Finset.card_filter_le _ _
    _ = D.card := by
        unfold SkewGluing.normalize SkewGluing.translate
        exact Finset.card_image_of_injective _ (add_left_injective _)

end SkewRibbonRecognition.Endpoints
