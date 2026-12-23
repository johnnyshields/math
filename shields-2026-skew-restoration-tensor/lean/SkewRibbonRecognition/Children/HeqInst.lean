-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/HeqInst.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/HeqInst.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/HeqInst.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.HeqNu
import SkewRibbonRecognition.Children.PieceTwo
import SkewRibbonRecognition.Cofaces.PieceSpecialize
import SkewRibbonRecognition.Cofaces.AdjDiffNeutral
import SkewRibbonRecognition.Comparison.LandingStageC5Half

/-!
# The cutoff piece at the neutral letters is the prefix form of the stationary packet

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:second-cutoffs`: at a half-turn pair
`V' = V*`, the vanishing `q = 2 + τ` piece of the cutoff equation, specialized by `nuMap s t` to the
neutral letters `h = update (hL) M t`, is the identity
`Σ_D C(a,D)[z^{D+a-2}] f + Σ_{b=2}^{a-1} J_b [z^{a-1-b}] r = 0` for the coframes `G`, `G'` of `V`
and `V*`.

* `arr_nuMap`, `jac_nuMap`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial SkewGluing SkewRibbonRecognition.Comparison SkewCoframeRigidity.Coframe

variable {L : LandingData} (s : ℕ)

theorem absAdjSpec_V' (hHT : HalfTurnPair L) (h : ℕ → CoordField (BigCoords L)) (j k : ℤ) :
    absAdjSpec h (cellProfile L.V').2 j k = absAdjSpec h (cellProfile L.V).2.rotate j k := by
  rw [cellProfile_of_halfTurn hHT]

/-- **`ν ∘ arrPoly` is the neutral `adjDiff`.** -/
theorem arr_nuMap (hHT : HalfTurnPair L) (hM : 1 ≤ L.M) (t : CoordField (BigCoords L))
    (hdet : (fullMatrixOf (Function.update (hL L s) L.M t) (betaDiagramOf (cellProfile L.V).2)).det = 0)
    (j k : ℕ) :
    nuMap s t (arrPoly L s j k) =
      adjDiff (cornerOf (Function.update (hL L s) L.M t) (betaDiagramOf (cellProfile L.V).2)) L.M
        (fun k => (coframeOf (Function.update (hL L s) L.M t)
          (betaDiagramOf (cellProfile L.V).2)).coeff k)
        (fun k => (coframeOf (Function.update (hL L s) L.M t)
          (betaDiagramOf (cellProfile L.V).2.rotate)).coeff k) j k := by
  rw [specialize_arrPoly s (nuMap s t) j k]
  have hv : (fun m => if m = 0 then nuMap s t (MvPolynomial.C (-(coordElt (clockG L s))))
      else if h : 0 < m then nuMap s t (MvPolynomial.X ⟨m, h⟩) else 0) =
      Function.update (hL L s) L.M t := funext (hv_nuMap s hM t)
  rw [hv, absAdjSpec_V' hHT]
  have hT : IsUnit (properMatrixOf (Function.update (hL L s) L.M t)
      (betaDiagramOf (cellProfile L.V).2)).det := by
    have := properDet_unit_update L s (Endpoints.betaDiagramOf_connected (cellProfile L.V).2) t
    rwa [span_betaDiagramOf, span_profile_xi L] at this
  exact absAdjSpec_diff_eq_adjDiff_neutral _ _ hT hdet L.M (span_profile_xi L) j k

theorem letter_nuMap (hM : 1 ≤ L.M) (t : CoordField (BigCoords L)) (l : ℤ) :
    nuMap s t (letterPolyZ L l) =
      (if 1 ≤ l then Function.update (hL L s) L.M t l.toNat else 0) := by
  unfold letterPolyZ
  by_cases hl : 1 ≤ l
  · rw [dif_pos hl, if_pos hl]
    exact nuMap_X (L := L) s t ⟨l.toNat, by omega⟩
  · rw [dif_neg hl, if_neg hl, map_zero]

/-- **`ν ∘ jacPoly` is the neutral Jacobi current.** -/
theorem jac_nuMap (hHT : HalfTurnPair L) (hM : 1 ≤ L.M) (t : CoordField (BigCoords L))
    (hdet : (fullMatrixOf (Function.update (hL L s) L.M t) (betaDiagramOf (cellProfile L.V).2)).det = 0)
    (b : ℕ) :
    nuMap s t (jacPoly L s b) =
      jacobiForm (fun j k : ℕ => adjDiff (cornerOf (Function.update (hL L s) L.M t)
          (betaDiagramOf (cellProfile L.V).2)) L.M
        (fun k => (coframeOf (Function.update (hL L s) L.M t)
          (betaDiagramOf (cellProfile L.V).2)).coeff k)
        (fun k => (coframeOf (Function.update (hL L s) L.M t)
          (betaDiagramOf (cellProfile L.V).2.rotate)).coeff k) j k)
        (fun l : ℤ => if 1 ≤ l then
          PowerSeries.coeff l.toNat (seriesOf (Function.update (hL L s) L.M t)) else 0) L.M b := by
  unfold jacPoly
  have h := jacobiForm_map (nuMap s t) (arrPoly L s) (letterPolyZ L) L.M b
  rw [h]
  unfold jacobiForm
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  beta_reduce
  rw [arr_nuMap s hHT hM t hdet, letter_nuMap s hM t]
  unfold seriesOf
  simp only [PowerSeries.coeff_mk]

-- the unifier needs extra heartbeats to match the specialized pieces against `adjDiff`
set_option maxHeartbeats 800000 in
/-- **The `q = 2 + τ` cutoff piece at the neutral letters, in the packet's prefix form.** -/
theorem piece_two_neutral (hHT : HalfTurnPair L) (hM : 1 ≤ L.M) (t : CoordField (BigCoords L))
    (hdet : (fullMatrixOf (Function.update (hL L s) L.M t)
      (betaDiagramOf (cellProfile L.V).2)).det = 0)
    (a τ : ℕ) (hτ : τ ≤ 1) (ha : 1 ≤ a) (haM : a ≤ L.M)
    (Ff dT : ℕ → CoordField (FineCoords L))
    (h0 : secondCutoffPiece L s a τ Ff dT (2 + τ) = 0)
    (h : ℕ → CoordField (BigCoords L)) (hh : h = Function.update (hL L s) L.M t)
    (P : Profile (cellProfile L.V).1) (hP : P = (cellProfile L.V).2)
    (κ : CoordField (BigCoords L)) (g c : ℕ → CoordField (BigCoords L))
    (hκ : κ = cornerOf h (betaDiagramOf P))
    (hg : g = fun k => (coframeOf h (betaDiagramOf P)).coeff k)
    (hc : c = fun k => (coframeOf h (betaDiagramOf P.rotate)).coeff k) :
    -(∑ D ∈ boxDist (L.M : ℤ), keyedPrefix (adjDiff κ L.M g c) (L.M : ℤ) (a : ℤ) D *
          (if 0 ≤ D + a - 2 then PowerSeries.coeff (D + a - 2).toNat
            (PowerSeries.mk fun p => nuMap s t (repPoly L s (Ff 2) p)) else 0))
      + ∑ b ∈ Finset.Icc 2 (a - 1), jPrefix (adjDiff κ L.M g c) L.M
          (fun l => PowerSeries.coeff l (seriesOf h)) b *
          PowerSeries.coeff (a - 1 - b)
            (PowerSeries.mk fun p => nuMap s t (repPoly L s (dT (2 + τ)) p)) = 0 := by
  subst hP hh hκ hg hc
  have hT := properDet_unit_update L s (Endpoints.betaDiagramOf_connected (cellProfile L.V).2) t
  rw [span_betaDiagramOf, span_profile_xi L] at hT
  have hMcast := span_profile_xi L
  have hMr : (cellProfile L.V).2.rotate.xi 0 = L.M := by
    rw [Profile.xi_rotate, Fin.rev_zero, (cellProfile L.V).2.zeta_last]; omega
  have hspec := piece_specialize s a τ Ff dT (2 + τ) h0 (nuMap s t)
  have k1 := arr_nuMap s hHT hM t hdet
  have k2 := jac_nuMap s hHT hM t hdet
  have k3 := jPrefix_one_neutral (cellProfile L.V).2 _ hT hdet L.M hMcast hM
  have k4 := fun k (hk : L.M ≤ k) => coframeOf_coeff_ge (cellProfile L.V).2
    (Function.update (hL L s) L.M t) (k := k) (by omega)
  have k5 := fun k (hk : L.M ≤ k) => coframeOf_coeff_ge (cellProfile L.V).2.rotate
    (Function.update (hL L s) L.M t) (k := k) (by omega)
  refine prefix_of_piece_zero_adjDiff L.M a τ hτ ha haM (cornerOf (Function.update (hL L s) L.M t) (betaDiagramOf (cellProfile L.V).2))
    (fun k => (coframeOf (Function.update (hL L s) L.M t) (betaDiagramOf (cellProfile L.V).2)).coeff k)
    (fun k => (coframeOf (Function.update (hL L s) L.M t) (betaDiagramOf (cellProfile L.V).2.rotate)).coeff k)
    (k4 _ le_rfl) (k5 _ le_rfl) (seriesOf (Function.update (hL L s) L.M t))
    (PowerSeries.mk fun p => nuMap s t (repPoly L s (Ff 2) p))
    (PowerSeries.mk fun p => nuMap s t (repPoly L s (dT (2 + τ)) p))
    (fun q p => nuMap s t (repPoly L s (Ff q) p)) (fun q p => nuMap s t (repPoly L s (dT q) p))
    (fun p _ => (PowerSeries.coeff_mk p (fun p => nuMap s t (repPoly L s (Ff 2) p))).symm)
    (fun p _ => (PowerSeries.coeff_mk p (fun p => nuMap s t (repPoly L s (dT (2 + τ)) p))).symm)
    ?_ (fun j k => nuMap s t (arrPoly L s j k)) (fun b => nuMap s t (jacPoly L s b))
    ?_ ?_ ?_
  · exact k3
  · funext j k
    beta_reduce
    exact k1 j k
  · funext b
    beta_reduce
    exact k2 b
  · beta_reduce
    exact hspec

theorem repPoly_zero (p : ℕ) : repPoly L s (0 : CoordField (FineCoords L)) p = 0 := by
  apply returnedLetters_independent
  rw [(repPoly_spec s 0 p).2]
  simp

/-- **The terminal cutoff piece at the neutral letters** (`ph:second-terminal`): the response
term vanishes and `∑_{b=2}^{M-1} J_b [z^{M-1-b}] r = 0`. -/
theorem hterm_neutral (hHT : HalfTurnPair L) (hM : 1 ≤ L.M) (t : CoordField (BigCoords L))
    (hdet : (fullMatrixOf (Function.update (hL L s) L.M t)
      (betaDiagramOf (cellProfile L.V).2)).det = 0)
    (τ : ℕ) (hτ : τ ≤ 1) (dT : ℕ → CoordField (FineCoords L))
    (h0 : secondCutoffPiece L s L.M τ (fun _ => 0) dT (2 + τ) = 0)
    (h : ℕ → CoordField (BigCoords L)) (hh : h = Function.update (hL L s) L.M t)
    (P : Profile (cellProfile L.V).1) (hP : P = (cellProfile L.V).2)
    (κ : CoordField (BigCoords L)) (g c : ℕ → CoordField (BigCoords L))
    (hκ : κ = cornerOf h (betaDiagramOf P))
    (hg : g = fun k => (coframeOf h (betaDiagramOf P)).coeff k)
    (hc : c = fun k => (coframeOf h (betaDiagramOf P.rotate)).coeff k) :
    ∑ b ∈ Finset.Icc 2 (L.M - 1), jPrefix (adjDiff κ L.M g c) L.M
        (fun l => PowerSeries.coeff l (seriesOf h)) b *
        PowerSeries.coeff (L.M - 1 - b)
          (PowerSeries.mk fun p => nuMap s t (repPoly L s (dT (2 + τ)) p)) = 0 := by
  have := piece_two_neutral s hHT hM t hdet L.M τ hτ hM le_rfl (fun _ => 0) dT h0 h hh P hP κ
    g c hκ hg hc
  have hf : (∑ D ∈ boxDist (L.M : ℤ), keyedPrefix (adjDiff κ L.M g c) (L.M : ℤ) (L.M : ℤ) D *
      (if 0 ≤ D + L.M - 2 then PowerSeries.coeff (D + L.M - 2).toNat
        (PowerSeries.mk fun p => nuMap s t (repPoly L s ((fun _ => (0 : CoordField (FineCoords L))) 2) p))
        else 0)) = 0 := by
    refine Finset.sum_eq_zero fun D _ => ?_
    simp only [repPoly_zero, map_zero, PowerSeries.coeff_mk, ite_self, mul_zero]
  rw [hf] at this
  simpa using this

end SkewRibbonRecognition
