-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/SplMatrixPowersFinalNeutral.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/SplMatrixPowersFinalNeutral.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/SplMatrixPowersFinalNeutral.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.SplQ1Neutral
import SkewRibbonRecognition.Children.SplGCNeutral
import SkewRibbonRecognition.Cofaces.AdjDiffNeutral

/-!
# `ph:matrix-powers` at the neutral letters of a landing, for a general coequal pair

No half-turn is assumed.  Write `hN = update (hL L s) M t`, with `t` making the full determinant
of the first profile `P = (cellProfile L.V).2` vanish (`exists_hN`), and `P' = (cellProfile L.V').2`.
Given the landing `q = 1` identity for `mixedArray` and two twisted entry sequences at every
cutoff pair (`hQ1land`) and the entry form `hE`, the crossed-assignment dichotomy
`(G = G' ∧ A = A') ∨ (G = A' ∧ A = G')` holds for the coframes of `P` and `P'` at `hN`, with
`A = [H̄^p C]_{<M}`, `A' = [H̄^p C']_{<M}`, `H̄ = ρ/ρ₀` the image of the landing sequence
(`matrixPowers_final_neutral`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial SkewGluing SkewRibbonRecognition.Comparison SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap SkewCofactorIndependence Endpoints Matrix Finset Polynomial

theorem coeff_leftCoframeOf_top_gen {E : Type*} [Field E] {n : ℕ} (P : Profile n) (h : ℕ → E)
    {k : ℕ} (hk : (P.xi 0).toNat ≤ k) :
    (leftCoframeOf h (betaDiagramOf P)).coeff k = 0 := by
  rw [coeff_leftCoframeOf, if_neg (by
    have := P.xi_sub_zeta 0; have := P.r_pos 0
    have := zeta_nonneg P 0; omega), zero_add]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [if_neg]
  have h1 := xi_pos' P i.succ
  have h2 : P.xi i.succ < P.xi 0 := P.xi_strictAnti (Fin.succ_pos i)
  unfold leftExp
  simp only [betaDiagramOf]
  omega

variable {L : LandingData}

-- the proof instantiates a theorem with about forty hypotheses; elaboration exceeds the default
set_option maxHeartbeats 3200000 in
theorem matrixPowers_final_neutral (s : ℕ) (hM : 1 ≤ L.M) (t : CoordField (BigCoords L))
    (hdet : (fullMatrixOf (Function.update (hL L s) L.M t)
      (betaDiagramOf (cellProfile L.V).2)).det = 0)
    (x₀ x₁ : CoordField (FineCoords L))
    (c : CoordField (LandingCoords L)) (hc0 : c ≠ 0) (rho : ℕ → CoordField (LandingCoords L))
    (hρ0 : rho 0 ≠ 0)
    (hE : Q1Entries (fun n => PowerSeries.coeff n (mixedTwistMap L s x₀))
      (fun n => PowerSeries.coeff n (mixedTwistMap L s x₁)) c rho)
    (hQ1land : ∀ a b, a ≤ L.M → b ≤ L.M → Q1Raw L.M (fun j k => mixedArray L s j k)
      (fun n => PowerSeries.coeff n (mixedTwistMap L s x₀))
      (fun n => PowerSeries.coeff n (mixedTwistMap L s x₁)) a b) :
    let hN := Function.update (hL L s) L.M t
    let G := coframeOf hN (betaDiagramOf (cellProfile L.V).2)
    let C := leftCoframeOf hN (betaDiagramOf (cellProfile L.V).2)
    let G' := coframeOf hN (betaDiagramOf (cellProfile L.V').2)
    let C' := leftCoframeOf hN (betaDiagramOf (cellProfile L.V').2)
    let ρ : ℕ → CoordField (BigCoords L) := fun k => landingToBig L (rho k)
    (G = G' ∧ tprod L.M (fun k => ρ k / ρ 0) C = tprod L.M (fun k => ρ k / ρ 0) C') ∨
    (G = tprod L.M (fun k => ρ k / ρ 0) C' ∧ tprod L.M (fun k => ρ k / ρ 0) C = G') := by
  intro hN G C G' C' ρ
  have hs : (cellProfile L.V).2.schur = (cellProfile L.V').2.schur := by
    have := L.schur_eq
    rwa [cellSchur_of_isConnectedSkew L.connV, cellSchur_of_isConnectedSkew L.connV'] at this
  have hrows := rows_eq_of_schur_eq hs
  have hT : IsUnit (properMatrixOf hN (betaDiagramOf (cellProfile L.V).2)).det := by
    have := properDet_unit_update L s (betaDiagramOf_connected (cellProfile L.V).2) t
    rwa [span_betaDiagramOf, span_profile_xi L] at this
  have hT' : IsUnit (properMatrixOf hN (betaDiagramOf (cellProfile L.V').2)).det := by
    have := properDet_unit_update L s (betaDiagramOf_connected (cellProfile L.V').2) t
    rwa [span_betaDiagramOf, span_profile_xi' L] at this
  have hdet' := det_zero_of_schur_eq _ _ hs hN hdet
  have hx0 : (cellProfile L.V).2.xi 0 = (L.M : ℤ) := span_profile_xi L
  have hx0' : (cellProfile L.V').2.xi 0 = (L.M : ℤ) := span_profile_xi' L
  have htop : ((cellProfile L.V).2.xi 0).toNat = L.M := by rw [hx0]; simp
  have htop' : ((cellProfile L.V').2.xi 0).toNat = L.M := by rw [hx0']; simp
  have hκ : cornerOf hN (betaDiagramOf (cellProfile L.V).2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by simp)) hT.ne_zero
  have hρ0' : ρ 0 ≠ 0 := by
    simp only [ρ]; exact (map_ne_zero_iff _ (landingToBig L).injective).mpr hρ0
  have hEb : Q1Entries (fun n => landingToBig L (PowerSeries.coeff n (mixedTwistMap L s x₀)))
      (fun n => landingToBig L (PowerSeries.coeff n (mixedTwistMap L s x₁))) (landingToBig L c) ρ :=
    ⟨fun n => by
      have h1 := hE.1 n
      beta_reduce at h1 ⊢
      rw [h1, map_mul],
     fun n => by
      have h1 := hE.2 n
      beta_reduce at h1 ⊢
      rw [h1, map_neg, map_mul]⟩
  have hbig := fun a b (ha : a ≤ L.M) (hb : b ≤ L.M) =>
    q1Raw_neutral s hM t hdet x₀ x₁ a b ha hb (hQ1land a b ha hb)
  refine matrixPowers_general L.M hM (cornerOf hN (betaDiagramOf (cellProfile L.V).2)) hκ G C G' C'
    (fun k hk => coeff_coframeOf_top_gen _ _ (by omega))
    (fun k hk => coeff_leftCoframeOf_top_gen _ _ (by omega))
    (fun k hk => coeff_coframeOf_top_gen _ _ (by omega))
    (fun k hk => coeff_leftCoframeOf_top_gen _ _ (by omega))
    (coeff_zero_coframeOf_gen _ _) (coeff_zero_leftCoframeOf_gen _ _)
    (coeff_zero_coframeOf_gen _ _) (coeff_zero_leftCoframeOf_gen _ _)
    (fun t' ht' => hGC_neutral' hN hs hT hdet hT' (by rw [hx0, hx0']) hdet' (by omega))
    _ _ (landingToBig L c) ((map_ne_zero_iff _ (landingToBig L).injective).mpr hc0) ρ hρ0' hEb hbig

end SkewRibbonRecognition
