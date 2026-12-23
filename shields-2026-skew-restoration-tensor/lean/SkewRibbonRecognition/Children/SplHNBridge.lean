-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/SplHNBridge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/SplHNBridge.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/SplHNBridge.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.SplCoframeTop
import SkewRibbonRecognition.Children.SplMatrixPowersFinalNeutral
import SkewRibbonRecognition.Cofaces.MixedLetterEval
import SkewCoframeRigidity.Stationary.UnitCase.Embed

/-!
# The coframes at the neutral letters are the `landingToBig` image of those at the landing letters

For a profile `P` with top `M = L.M`, the letters `hN = update (hL L s) M t0` of the big field agree
below `M` with the `landingToBig` image of the landing letters `hMix L s`; the coframes read only
the letters below `M` (`coframeOf_congr_lt`, `leftCoframeOf_congr_lt`), so
`coframeOf hN = (coframeOf hMix).map landingToBig` and likewise for the left coframe
(`coframeOf_hN_map`, `leftCoframeOf_hN_map`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap SkewCofactorIndependence Matrix Polynomial

theorem leftCoframeOf_map {K K' : Type*} [Field K] [Field K'] (f : K →+* K') {n : ℕ}
    (h : ℕ → K) (D : BetaDiagram (n + 1)) :
    leftCoframeOf (fun k => f (h k)) D = (leftCoframeOf h D).map f := by
  have hP : properMatrixOf (fun k => f (h k)) D = f.mapMatrix (properMatrixOf h D) := by
    ext i j
    simp only [properMatrixOf, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    exact letterOf_map f (map_zero _) h _
  have hv : topRowOf (fun k => f (h k)) D = f ∘ topRowOf h D := by
    ext i
    exact letterOf_map f (map_zero _) h _
  have hinv : (f.mapMatrix (properMatrixOf h D))⁻¹ = f.mapMatrix (properMatrixOf h D)⁻¹ := by
    rw [Matrix.inv_def, Matrix.inv_def, ← RingHom.map_adjugate, ← RingHom.map_det]
    ext i j
    simp [Ring.inverse_eq_inv']
  have hvec : leftVecOf (fun k => f (h k)) D = f ∘ leftVecOf h D := by
    ext j
    unfold leftVecOf
    rw [hP, hv, hinv]
    simp only [Pi.neg_apply, Function.comp_apply, map_neg]
    exact congrArg Neg.neg (RingHom.map_vecMul f _ _ j).symm
  unfold leftCoframeOf capPoly
  rw [hvec]
  simp [Polynomial.map_sum]

namespace Comparison

variable {L : LandingData}

theorem hN_agree (s : ℕ) (t0 : CoordField (BigCoords L)) (m : ℕ) (hm : m < L.M) :
    Function.update (hL L s) L.M t0 m = landingToBig L (hMix L s m) := by
  rw [Function.update_of_ne (by omega)]
  by_cases h0 : m = 0
  · subst h0
    rw [hL_zero]
    simp only [hMix, ite_true, map_neg]
    congr 1
    rw [show landingX L (.inr (.inr (.inl (.inr s)))) = coordElt (fineEmb L (clockG L s)) from rfl,
      landingToBig_coordElt]
  · rw [hL_pos s m (by omega) hm.le]
    simp [hMix, h0]

theorem coframeOf_hN_map (s : ℕ) (t0 : CoordField (BigCoords L)) {n : ℕ} (P : Profile n)
    (hP : P.xi 0 = L.M) :
    coframeOf (Function.update (hL L s) L.M t0) (betaDiagramOf P) =
      (coframeOf (hMix L s) (betaDiagramOf P)).map (landingToBig L) := by
  rw [← SkewCoframeRigidity.UnitCase.coframeOf_map]
  refine coframeOf_congr_lt P (fun m hm => ?_)
  rw [hP] at hm
  exact hN_agree s t0 m (by simpa using hm)

theorem leftCoframeOf_hN_map (s : ℕ) (t0 : CoordField (BigCoords L)) {n : ℕ} (P : Profile n)
    (hP : P.xi 0 = L.M) :
    leftCoframeOf (Function.update (hL L s) L.M t0) (betaDiagramOf P) =
      (leftCoframeOf (hMix L s) (betaDiagramOf P)).map (landingToBig L) := by
  rw [← leftCoframeOf_map]
  refine leftCoframeOf_congr_lt P (fun m hm => ?_)
  rw [hP] at hm
  exact hN_agree s t0 m (by simpa using hm)

end Comparison

end SkewRibbonRecognition
