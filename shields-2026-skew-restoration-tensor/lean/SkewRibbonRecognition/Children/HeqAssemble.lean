-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/HeqAssemble.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/HeqAssemble.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/HeqAssemble.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.HeqInst
import SkewRibbonRecognition.Children.HeqCongr
import SkewRibbonRecognition.Children.FRelation
import SkewRibbonRecognition.Children.Q1Neutral
import SkewRibbonRecognition.Children.SplHeqOfCutoffs
import SkewRibbonRecognition.Children.DefectNeutral
import SkewCoframeRigidity.Stationary.UnitCase.Embed
import SkewCoframeRigidity.Unshifted.Exclusion.Disconnected.Congr
import SkewCoframeRigidity.Unshifted.Exclusion.Connected.Letters

/-!
# The stationary identity of the mixed packet at the neutral letters

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet`
(`ph:stationary-identity`): assembling the cutoff pieces `piece_two_neutral`, `hterm_neutral`
(through `hcut_congr`, `hterm_congr`) into the clipped-operator equation `heq_of_cutoffs`, and
identifying its terms with those of `stationary_vanishing`: the mapped coframes and defect, the
rational series `f` of the response (`coeff_ratSeries_eq_bigTwist`) and the moved potential
`ψ₀ = -∂_g T_{2+τ}` (`bigMoving_neutralPoint`).

* `heq_neutral`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial SkewGluing SkewRibbonRecognition.Comparison SkewCoframeRigidity.Coframe
  SkewCoframeRigidity Polynomial

variable {L : LandingData} (s : ℕ)

local notation "EE" => CoordField (BigCoords L)

theorem span_rotate_betaDiagramOf {n : ℕ} (P : Profile n) (M : ℕ) (hM : P.xi 0 = M) :
    SkewCoframeRigidity.Coframe.span (betaDiagramOf P.rotate) = M := by
  rw [span_betaDiagramOf, Profile.xi_rotate, Fin.rev_zero, P.zeta_last]; omega

theorem map_coframe_neutral {n : ℕ} (P : Profile n) (M : ℕ) (hM : P.xi 0 = M) (t : EE) :
    (coframe (betaDiagramOf P)).map (letterAlg L s : CohField →+* EE) =
      coframeOf (Function.update (hL L s) M t) (betaDiagramOf P) := by
  have h1 : (coframe (betaDiagramOf P)).map (letterAlg L s : CohField →+* EE) =
      coframeOf (hL L s) (betaDiagramOf P) :=
    (SkewCoframeRigidity.UnitCase.coframeOf_map (letterAlg L s : CohField →+* EE) cohLetters (betaDiagramOf P)).symm
  rw [h1]
  refine SkewCoframeRigidity.Unshifted.coframeOf_congr (betaDiagramOf P) (fun k hk => ?_)
  rw [span_betaDiagramOf, hM, Int.toNat_natCast] at hk
  rw [Function.update_of_ne (by omega)]

theorem map_defect_neutral {n : ℕ} (P : Profile n) (M : ℕ) (hM : P.xi 0 = M) (t : EE) :
    (defect (betaDiagramOf P) (betaDiagramOf P.rotate)).map (letterAlg L s : CohField →+* EE) =
      clippedOp M (coframeOf (Function.update (hL L s) M t) (betaDiagramOf P))
        (coframeOf (Function.update (hL L s) M t) (betaDiagramOf P.rotate))
        (seriesOf (Function.update (hL L s) M t)) := by
  have hM' : P.rotate.xi 0 = M := by
    rw [Profile.xi_rotate, Fin.rev_zero, P.zeta_last]; omega
  have hsp : SkewCoframeRigidity.Coframe.span (betaDiagramOf P) = M := by
    rw [span_betaDiagramOf, hM, Int.toNat_natCast]
  unfold defect
  rw [hsp, ← SkewCoframeRigidity.UnitCase.clippedOp_map, map_coframe_neutral s P M hM t, map_coframe_neutral s P.rotate M hM' t]
  refine SkewCoframeRigidity.Unshifted.clippedOp_congr_series M _ _ (fun j hj => ?_)
  rw [PowerSeries.coeff_map]
  simp only [letterSeries, seriesOf, PowerSeries.coeff_mk]
  rw [Function.update_of_ne (by omega)]
  rfl

theorem heq_neutral (hM : 1 ≤ L.M) (hHT : HalfTurnPair L) (t : EE)
    (hdet : (fullMatrixOf (Function.update (hL L s) L.M t)
      (betaDiagramOf (cellProfile L.V).2)).det = 0)
    (τ : ℕ) (hτ : τ ≤ 1) (Ff dT : ℕ → CoordField (FineCoords L))
    (hc : ∀ a : ℕ, 1 ≤ a → a ≤ L.M - 1 → secondCutoffPiece L s a τ Ff dT (2 + τ) = 0)
    (ht : secondCutoffPiece L s L.M τ (fun _ => 0) dT (2 + τ) = 0)
    (P Q : ℚ[X])
    (hQ : Q.eval₂ (Rat.castHom (CoordField (FineCoords L))) (-coordElt (clockG L s)) ≠ 0)
    (hrel : Ff 2 * Q.eval₂ (Rat.castHom (CoordField (FineCoords L))) (-coordElt (clockG L s)) =
      P.eval₂ (Rat.castHom (CoordField (FineCoords L))) (-coordElt (clockG L s))) :
    let A := betaDiagramOf (cellProfile L.V).2
    let B := betaDiagramOf (cellProfile L.V).2.rotate
    truncMk EE (2 * span A) ((((clippedOp (span A) (coframe A) (coframe B)
        (PowerSeries.X * ratSeries P Q letterSeries)).map (letterAlg L s : CohField →+* EE) :
          EE[X]) : PowerSeries EE)) +
      truncMk EE (2 * span A) (PowerSeries.X * (((defect A B).map
        (letterAlg L s : CohField →+* EE) : EE[X]) : PowerSeries EE)) *
        bigMoving L s (2 * span A) (neutralPoint L (-(dT (2 + τ)))) = 0 := by
  intro A B
  have hMx : (cellProfile L.V).2.xi 0 = L.M := span_profile_xi L
  have hspA : span A = L.M := by
    show SkewCoframeRigidity.Coframe.span (betaDiagramOf (cellProfile L.V).2) = L.M
    rw [span_betaDiagramOf, hMx, Int.toNat_natCast]
  have hT : IsUnit (properMatrixOf (Function.update (hL L s) L.M t)
      (betaDiagramOf (cellProfile L.V).2)).det := by
    have := properDet_unit_update L s (Endpoints.betaDiagramOf_connected (cellProfile L.V).2) t
    rwa [span_betaDiagramOf, hMx] at this
  have hMr : (cellProfile L.V).2.rotate.xi 0 = L.M := by
    rw [Profile.xi_rotate, Fin.rev_zero, (cellProfile L.V).2.zeta_last]; omega
  have hD0 := hD0_neutral (cellProfile L.V).2 (Function.update (hL L s) L.M t) hT hdet L.M hMx
  have hκ : cornerOf (Function.update (hL L s) L.M t) (betaDiagramOf (cellProfile L.V).2) ≠ 0 := by
    unfold cornerOf
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hT.ne_zero
  have hG : ∀ k, L.M ≤ k → (coframeOf (Function.update (hL L s) L.M t)
      (betaDiagramOf (cellProfile L.V).2)).coeff k = 0 := fun k hk =>
    coframeOf_coeff_ge _ _ (by omega)
  have hC : ∀ k, L.M ≤ k → (coframeOf (Function.update (hL L s) L.M t)
      (betaDiagramOf (cellProfile L.V).2.rotate)).coeff k = 0 := fun k hk =>
    coframeOf_coeff_ge _ _ (by omega)
  set f : PowerSeries EE := PowerSeries.map (letterAlg L s : CohField →+* EE)
    (ratSeries P Q letterSeries) with hfdef
  set r : PowerSeries EE := bigTwist L s (-(dT (2 + τ))) with hrdef
  have hf0 : ∀ p, p + 2 ≤ L.M → PowerSeries.coeff p f = PowerSeries.coeff p
      (PowerSeries.mk fun p => nuMap s t (repPoly L s (Ff 2) p)) := fun p hp => by
    rw [hfdef, coeff_ratSeries_eq_bigTwist L s P Q (Ff 2) hQ hrel p (by omega),
      PowerSeries.coeff_mk, nuMap_repPoly s t (Ff 2) p (by omega)]
  have hr0 : ∀ p, p + 3 ≤ L.M → PowerSeries.coeff p r = -PowerSeries.coeff p
      (PowerSeries.mk fun p => nuMap s t (repPoly L s (dT (2 + τ)) p)) := fun p hp => by
    rw [hrdef, map_neg, PowerSeries.coeff_mk, nuMap_repPoly s t _ p (by omega)]
    rfl
  have key := heq_of_cutoffs L.M hM _ _ hG hC _ hκ (seriesOf (Function.update (hL L s) L.M t)) f r
    hD0
    (fun a ha1 haM => hcut_congr _ L.M _ _ _ f r a ha1 haM hf0 hr0
      (piece_two_neutral s hHT hM t hdet a τ hτ ha1 (by omega) Ff dT (hc a ha1 haM) _ rfl
        (cellProfile L.V).2 rfl _ _ _ rfl rfl rfl))
    (hterm_congr _ L.M _ _ r hr0
      (hterm_neutral s hHT hM t hdet τ hτ dT ht _ rfl (cellProfile L.V).2 rfl _ _ _ rfl rfl rfl))
  have e1 : ((clippedOp (span A) (coframe A) (coframe B)
      (PowerSeries.X * ratSeries P Q letterSeries)).map (letterAlg L s : CohField →+* EE)) =
      clippedOp L.M (coframeOf (Function.update (hL L s) L.M t)
        (betaDiagramOf (cellProfile L.V).2))
        (coframeOf (Function.update (hL L s) L.M t)
          (betaDiagramOf (cellProfile L.V).2.rotate)) (PowerSeries.X * f) := by
    rw [hspA, ← SkewCoframeRigidity.UnitCase.clippedOp_map,
      map_coframe_neutral s (cellProfile L.V).2 L.M hMx t,
      map_coframe_neutral s (cellProfile L.V).2.rotate L.M hMr t, map_mul, PowerSeries.map_X]
  have e2 := map_defect_neutral s (cellProfile L.V).2 L.M hMx t
  rw [e1]
  change _ + truncMk EE (2 * span A) (PowerSeries.X * ((((defect (betaDiagramOf (cellProfile L.V).2)
    (betaDiagramOf (cellProfile L.V).2.rotate)).map (letterAlg L s : CohField →+* EE) : EE[X]) :
      PowerSeries EE))) * _ = 0
  rw [e2, bigMoving_neutralPoint, ← map_mul, ← map_add, truncMk_eq_zero_iff]
  intro n hn
  rw [hspA] at hn
  rw [map_add]
  exact key n hn

end SkewRibbonRecognition
