-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/SplOutcomeZero.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/SplOutcomeZero.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/SplOutcomeZero.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.SplHNBridge
import SkewRibbonRecognition.Children.SplMatrixPowersPacket
import SkewRibbonRecognition.Cofaces.MixedFlagsFromCoframes
import SkewRibbonRecognition.Cofaces.MatrixPowersOutcome

/-!
# The exponent `p = 0` case of the dichotomy gives the flag outcomes

If the clock exponent is `0`, the series `ρ` is `1`, so `[H̄^p C]_{<M} = C` and the dichotomy at the
neutral letters says that the coframes of the two profiles are equal or exchanged.  Transported to
the landing letters by `coframeOf_hN_map`, this is the hypothesis of
`matrixPowersOutcome_of_coframes`, which gives `MatrixPowersOutcome L` (`outcome_of_p_zero`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap SkewCofactorIndependence Polynomial

variable {L : LandingData}

theorem twistClockSeries_zero (s : ℕ) : twistClockSeries L s 0 = 1 := by
  simp [twistClockSeries]

theorem outcome_of_p_zero (s : ℕ) (t0 : CoordField (BigCoords L))
    (h :
      let hN := Function.update (hL L s) L.M t0
      let G := coframeOf hN (betaDiagramOf (cellProfile L.V).2)
      let C := leftCoframeOf hN (betaDiagramOf (cellProfile L.V).2)
      let G' := coframeOf hN (betaDiagramOf (cellProfile L.V').2)
      let C' := leftCoframeOf hN (betaDiagramOf (cellProfile L.V').2)
      let ρ : ℕ → CoordField (BigCoords L) :=
        fun k => landingToBig L (PowerSeries.coeff k (twistClockSeries L s 0))
      (G = G' ∧ tprod L.M (fun k => ρ k / ρ 0) C = tprod L.M (fun k => ρ k / ρ 0) C') ∨
      (G = tprod L.M (fun k => ρ k / ρ 0) C' ∧ tprod L.M (fun k => ρ k / ρ 0) C = G')) :
    MatrixPowersOutcome L := by
  dsimp only at h
  have hx0 := span_profile_xi L
  have hx0' := span_profile_xi' L
  have hρ : (fun k => landingToBig L (PowerSeries.coeff k (twistClockSeries L s 0)) /
      landingToBig L (PowerSeries.coeff 0 (twistClockSeries L s 0))) =
      fun k => if k = 0 then (1 : CoordField (BigCoords L)) else 0 := by
    funext k
    rw [twistClockSeries_zero]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [PowerSeries.coeff_one, hk]
  rw [hρ] at h
  have hCv : ∀ k, L.M ≤ k → (leftCoframeOf (Function.update (hL L s) L.M t0)
      (betaDiagramOf (cellProfile L.V).2)).coeff k = 0 :=
    fun k hk => coeff_leftCoframeOf_top_gen _ _ (by rw [hx0]; simpa using hk)
  have hCv' : ∀ k, L.M ≤ k → (leftCoframeOf (Function.update (hL L s) L.M t0)
      (betaDiagramOf (cellProfile L.V').2)).coeff k = 0 :=
    fun k hk => coeff_leftCoframeOf_top_gen _ _ (by rw [hx0']; simpa using hk)
  rw [Comparison.tprod_delta L.M _ hCv, Comparison.tprod_delta L.M _ hCv'] at h
  rw [coframeOf_hN_map s t0 _ hx0, coframeOf_hN_map s t0 _ hx0',
    leftCoframeOf_hN_map s t0 _ hx0, leftCoframeOf_hN_map s t0 _ hx0'] at h
  have hinj := Polynomial.map_injective (landingToBig L) (landingToBig L).injective
  refine Comparison.matrixPowersOutcome_of_coframes L s ?_
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hinj h1, hinj h2⟩
  · exact Or.inr ⟨hinj h1, hinj h2⟩

end SkewRibbonRecognition
