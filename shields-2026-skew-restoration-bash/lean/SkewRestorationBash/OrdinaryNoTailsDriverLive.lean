/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryNoTailsPanelAffine

/-!
# The exact affine driver of an occupied no-tail panel

The actual top entry supplies the connected word reader. The actual cap cut
sets its lower-field gauge. The derivative uses that same original panel
column for both of its moving terms.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing
open SkewCoframeRigidity.Coframe (CohField)

/-- The affine decomposition of the original moving multiplier at a genuinely
occupied full driver. The numerator and proper parts are read from the same
actual normalized panel as its intrinsic monic. There is no independent
zero-phase raw. -/
theorem ordinary_no_tail_occupied_driver_affine {n e w : ℕ} (D : NoTailRead n)
    (hD : IsConnectedSkew D.diagram) (he : 0 < e) (hw : 0 < w)
    (h : e + (w + 1) ≤ n + 1) (hL : HasPhysicalSquareCutBefore D.diagram e)
    (hR : HasPhysicalSquareCutBefore D.diagram (e + (w + 1)))
    (hCap : HasPhysicalSquareCutBefore D.diagram (w + 1))
    (hVac : NoTailVacant D.diagram w)
    (hLive : D.Q (strideWindow h 0) (strideWindow h (Fin.last w)) ≠ 0) :
    ∃ U : Diagram, IsConnectedSkew U ∧ span U = w ∧
      (∀ k : ℕ, k ≤ w → Xw D.diagram ((e + k : ℕ) : ℤ) = Xw U k ∧
        Yw D.diagram ((e + k : ℕ) : ℤ) = Yw U k) ∧
      ∃ P V : Matrix (Fin (w + 1)) (Fin (w + 1)) (markedCapLowerField w),
        let χ := noTailPanelMonic (cellProfile U).2
        let f := noTailLowerEmbedding w
        D.Q.submatrix (strideWindow h) (strideWindow h) = P.map f - χ⁻¹ • V.map f ∧
          ∀ q : Fin (w + 1),
            let u := strideWindow h q
            Shields.toeplitzLower
              (fun r => columnCoefficients (D.Q *ᵥ Pi.single u 1) (e + r)) (w + 1) =
              (noTailColumnMultiplier P q).map f - χ⁻¹ • (noTailColumnMultiplier V q).map f := by
  have hR' : HasPhysicalSquareCutBefore D.diagram (e + w + 1) := by
    simpa only [Nat.add_assoc] using hR
  obtain ⟨U, hU, hUw, hWords⟩ := ordinary_no_tail_read_live_panel D hD he hw h hL hR' hLive
  obtain ⟨P, V, hAffine⟩ := ordinary_no_tail_actual_panel_affine D hD he hw
    h hL hR hCap hVac hU hUw hWords
  refine ⟨U, hU, hUw, hWords, P, V, hAffine, fun q => ?_⟩
  exact ordinary_no_tail_actual_moving_affine D h hL q (noTailLowerEmbedding w)
    (noTailPanelMonic (cellProfile U).2) P V hAffine

/-- The actual derivative between two paid marked windows uses the full
original affine driver in both moving terms. This is a projection of the
complete original derivative, not the derivative of a replacement parent. -/
theorem ordinary_no_tail_live_edge_with_affine_driver {n a e w : ℕ} (D : NoTailRead n)
    (hD : IsConnectedSkew D.diagram) (he : 0 < e) (hw : 0 < w)
    (ha : a + (w + 1) ≤ n + 1) (hb : a + e + (w + 1) ≤ n + 1)
    (h : e + (w + 1) ≤ n + 1) (q : Fin (w + 1))
    (cL : HasPhysicalSquareCutBefore D.diagram a)
    (cR : HasPhysicalSquareCutBefore D.diagram (a + e + (w + 1)))
    (hL : HasPhysicalSquareCutBefore D.diagram e)
    (hR : HasPhysicalSquareCutBefore D.diagram (e + (w + 1)))
    (hCap : HasPhysicalSquareCutBefore D.diagram (w + 1)) (hVac : NoTailVacant D.diagram w)
    (hLive : D.Q (strideWindow h 0) (strideWindow h (Fin.last w)) ≠ 0) :
    ∃ U : Diagram, IsConnectedSkew U ∧ span U = w ∧
      ∃ P V : Matrix (Fin (w + 1)) (Fin (w + 1)) (markedCapLowerField w),
        let χ := noTailPanelMonic (cellProfile U).2
        let f := noTailLowerEmbedding w
        let W := (noTailColumnMultiplier P q).map f - χ⁻¹ • (noTailColumnMultiplier V q).map f
        (matrixDerivative (rawLetterDerivation (e + q.val)) D.Q).submatrix
            (strideWindow hb) (strideWindow ha) =
          pathEdge (ordinaryStrideShift CohField (w + 1) q.val) W
            (D.Q.submatrix (strideWindow ha) (strideWindow ha))
            (D.Q.submatrix (strideWindow hb) (strideWindow hb)) := by
  obtain ⟨U, hU, hUw, _, P, V, _, hMov⟩ := ordinary_no_tail_occupied_driver_affine D hD
    he hw h hL hR hCap hVac hLive
  let u := strideWindow h q
  have hu : u.val = e + q.val := rfl
  have hu₀ : 0 < u.val := by rw [hu]; omega
  have hp := ordinary_no_tail_projected_physical D.diagram D.top ha hb u hu hu₀ cL cR hL
  change (matrixDerivative (rawLetterDerivation (e + q.val)) D.Q).submatrix
      (strideWindow hb) (strideWindow ha) =
    pathEdge (ordinaryStrideShift CohField (w + 1) q.val)
      (Shields.toeplitzLower (fun r => columnCoefficients (D.Q *ᵥ Pi.single u 1) (e + r)) (w + 1))
      (D.Q.submatrix (strideWindow ha) (strideWindow ha))
      (D.Q.submatrix (strideWindow hb) (strideWindow hb)) at hp
  have hm := hMov q
  change Shields.toeplitzLower
      (fun r => columnCoefficients (D.Q *ᵥ Pi.single u 1) (e + r)) (w + 1) =
    (noTailColumnMultiplier P q).map (noTailLowerEmbedding w) -
      (noTailPanelMonic (cellProfile U).2)⁻¹ •
        (noTailColumnMultiplier V q).map (noTailLowerEmbedding w) at hm
  rw [hm] at hp
  exact ⟨U, hU, hUw, P, V, hp⟩

end SkewRestorationBash
