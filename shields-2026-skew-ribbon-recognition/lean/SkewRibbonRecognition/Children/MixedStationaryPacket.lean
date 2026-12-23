/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.SecondResponseZeroCtx
import SkewRibbonRecognition.Children.MixedMovingTheta
import SkewRibbonRecognition.Children.MixedNegativeGate

/-!
# The stationary packet at the mixed finite comparison

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet`.

The whole cutoff and terminal identities assemble at every unwrapped outside denominator
input, including an input at or above the period or a shifted target in the mark band.
No private-band or positive-power hypothesis is used (`ph:stationary-packet`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe Polynomial

attribute [local instance] Classical.propDecidable

variable {L : LandingData}

local notation "Kf" => CoordField (FineCoords L)
local notation "Kb" => CoordField (BigCoords L)
local notation "B₀" => listOf (landingRows L) (Finset.card (landingRows L))

/-- Any active denominator row in the actual first matrix has an unwrapped target.
The input itself need not be below the period. -/
theorem mixed_active_target_lt_period {s t : ℕ} (hc : L.μ.case = .d)
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (g j : OutsideG L.μ.E L.μ.width)
    (ha : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr g) (.inr j) ≠ 0) :
    g.val - L.δ < L.μ.period :=
  lt_of_not_ge fun h =>
    active_hent hc hph σ hσ g j ha (mixed_wrapped_first_entry_zero hc hph σ hσ g (.inr j) h)

private theorem stationary_clip_neg {R : Type*} [CommRing R] (M : ℕ)
    (G C : R[X]) (u : PowerSeries R) :
    clippedOp M G C (-u) = -clippedOp M G C u := by
  have hTr (p : PowerSeries R) : PowerSeries.trunc M (-p) = -PowerSeries.trunc M p := by
    ext i
    rw [PowerSeries.coeff_trunc, Polynomial.coeff_neg, PowerSeries.coeff_trunc, map_neg]
    split_ifs <;> simp
  unfold clippedOp
  rw [neg_mul, neg_mul, hTr, hTr, mul_neg, mul_neg]
  ring

set_option maxHeartbeats 1600000 in
/-- The stationary identity through degree `2M-1`, with the clock substitution and
algebraic independence of the positive coarse letters. -/
def MixedStationaryPacket (L : LandingData) (s t : ℕ) (σ : Fin (landingRows L).card)
    (g : OutsideG L.μ.E L.μ.width) : Prop :=
    let A := betaDiagramOf (cellProfile L.V).2
    let B := betaDiagramOf (cellProfile L.V).2.rotate
    let N := 2 * span A
    let θ : CoordField (FineCoords L) := -coordElt (clockG L s)
    let f := fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card) σ 2 (.inr g)
    AlgebraicIndependent (neutralField (fineBigMap L))
      (fun i : Set.Ioo 0 (L.M + 1) => letterAlg L s (cohLetters i)) ∧
    bigMoving L s N ⟨letterAlg L s (cohLetters 0), theta_mem L s⟩ =
      truncMk (CoordField (BigCoords L)) N (thetaSeries L s) ∧
    ∃ (P Q : ℚ[X]) (ψ₀ : CoordField (FineCoords L)),
      Q.eval₂ (Rat.castHom (CoordField (FineCoords L))) θ ≠ 0 ∧
      f * Q.eval₂ (Rat.castHom (CoordField (FineCoords L))) θ =
        P.eval₂ (Rat.castHom (CoordField (FineCoords L))) θ ∧
      truncMk (CoordField (BigCoords L)) N ((((clippedOp (span A) (coframe A) (coframe B)
          (PowerSeries.X * ratSeries P Q letterSeries)).map
            (letterAlg L s : CohField →+* CoordField (BigCoords L)) :
            (CoordField (BigCoords L))[X]) : PowerSeries (CoordField (BigCoords L)))) +
        truncMk (CoordField (BigCoords L)) N (PowerSeries.X * (((defect A B).map
          (letterAlg L s : CohField →+* CoordField (BigCoords L)) : (CoordField (BigCoords L))[X]) :
            PowerSeries (CoordField (BigCoords L)))) *
          bigMoving L s N (neutralPoint L ψ₀) = 0

set_option maxHeartbeats 12800000 in
/-- The stationary packet at every unwrapped denominator target of an actual mixed
comparison after the coarse mate has been identified as the half-turn. -/
theorem mixed_stationary_packet_of_current {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L) (hc : L.μ.case = .d)
    (hHT : HalfTurnPair L) {s t : ℕ} (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card) (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (g : OutsideG L.μ.E L.μ.width) (hunwrap : g.val - L.δ < L.μ.period) :
    MixedStationaryPacket L s t σ g := by
  unfold MixedStationaryPacket
  intro A B N θ f
  have hM3 : 3 ≤ L.M := L.span_ge
  have nl := mixedListFacts hc hph
  have hσN : natColsMix L s t σ = s := by
    have := nl.hC σ
    rw [hσ] at this
    exact_mod_cast this
  obtain ⟨hs, hr0, hl, hD, -, -⟩ := mixed_private_hyps hc hph σ hσ
  have hB : (fun b => ((natRows L b : ℕ) : ℤ)) = B₀ := funext nl.hB
  have hC : (fun c => ((natColsMix L s t c : ℕ) : ℤ)) =
      listOf (landingColsMix L s t) (landingRows L).card := funext nl.hC
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  have hwl : (L.μ.width : ℤ) < L.μ.period := by
    have := L.legal.2.2.1
    unfold MarkedInner.IsNarrow at this
    omega
  have hper : (L.μ.period.toNat : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hwlt := L.w_lt
  have hN' : (span L.E : ℤ) = (span L.V : ℤ) * L.μ.period + L.μ.width :=
    MarkedInner.span_compose L.connV L.legal
  have hLQ : L.Q = (span L.E : ℤ) - L.w := rfl
  have hMM : (L.M : ℤ) = span L.V := rfl
  have hQM : L.Q = L.M * L.μ.period + L.δ := by rw [hLQ, hN', ← hMM, hδ]; ring
  have hQnn : 0 ≤ L.Q := by
    have : (3 : ℤ) ≤ L.M := by exact_mod_cast hM3
    nlinarith
  have hQc : (L.Q.toNat : ℤ) = L.Q := Int.toNat_of_nonneg hQnn
  obtain ⟨hBlt, -⟩ := mixed_flags_of_lists hc hph (r := L.μ.period.toNat) (v := L.μ.width) hper rfl
    (natRows L) (natColsMix L s t) nl.hρ nl.hκ
  set τ : ℕ := if (s : ℤ) < L.δ then 1 else 0 with hτdef
  have hτ : τ ≤ 1 := by simp only [hτdef]; split_ifs <;> omega
  have hβz : 0 ≤ (s : ℤ) - L.δ + τ * L.μ.period := by
    simp only [hτdef]; split_ifs <;> push_cast <;> omega
  have hβlt : (s : ℤ) - L.δ + τ * L.μ.period < L.μ.period := by
    simp only [hτdef]; split_ifs <;> push_cast <;> omega
  set β : ℕ := ((s : ℤ) - L.δ + τ * L.μ.period).toNat
  have hβc : (β : ℤ) = (s : ℤ) - L.δ + τ * L.μ.period := Int.toNat_of_nonneg hβz
  have hβ : β < L.μ.period.toNat := by omega
  have hQβ : L.Q.toNat + β = (L.M + τ) * L.μ.period.toNat + s := by
    have : ((L.Q.toNat + β : ℕ) : ℤ) = (((L.M + τ) * L.μ.period.toNat + s : ℕ) : ℤ) := by
      push_cast
      rw [hQc, hβc, hper, hQM]; ring
    exact_mod_cast this
  have hBβ : ∀ b, ((natRows L b : ℕ) : ℤ) - β < (L.μ.period.toNat : ℤ) := fun b => by
    have := hBlt b
    omega
  have hmix : L.μ.case.IsMixed := Or.inr hc
  have hM := mates_of_ctx hb
  have hg := Finset.mem_Ioo.mp (Finset.mem_filter.mp g.2).1
  have hspan := (period_span L.legal).2
  have hg0 : (g.val.toNat : ℤ) = g.val := Int.toNat_of_nonneg (by omega)
  have hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - L.δ :=
    fun o ho => hin_landing o ho
  have hgu : 0 ≤ (g.val.toNat : ℤ) - L.δ := hin (.inr g) rfl
  have htarget : ((((g.val.toNat : ℤ) - L.δ).toNat : ℕ) : ℤ) = (g.val.toNat : ℤ) - L.δ :=
    Int.toNat_of_nonneg hgu
  have hlo : ∀ b, natRows L b ≤ L.μ.width ↔ natColsMix L s t b ≤ L.μ.width := fun b => by
    have := nl.hlo b; omega
  have hBβ' : ∀ b, ((natRows L b : ℕ) : ℤ) - (((g.val.toNat : ℤ) - L.δ).toNat : ℕ) <
      (L.μ.period.toNat : ℤ) := fun b => by
    have := hBlt b
    omega
  have hl' := hl
  have hD' := hD
  rw [← hB, ← hC] at hl' hD'
  let Ff := fun q => PowerSeries.coeff q (mixedTheta (alphabet (fineH L t)) L.μ.period.toNat
    (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ
    ((((g.val.toNat : ℤ) - L.δ).toNat : ℕ) : ℤ))
  let dT := fun q => partialField (inFine L (.inr g)) (PowerSeries.coeff q
    (mixedTheta (alphabet (fineH L t)) L.μ.period.toNat
      (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ (β : ℤ)))
  have hcut (a : ℕ) (ha : 1 ≤ a) (haM : a ≤ L.M - 1) :
      secondCutoffPiece L s a τ Ff dT (2 + τ) = 0 := by
    let e := (L.M - a) * L.μ.period.toNat + g.val.toNat
    obtain ⟨Ginv, hGinv⟩ := exists_waveGK_inv _ (landingBaseGinv s t) (landingBaseGinv_mul s t)
      false false e e
    have hok := mixedWaveOK_of_input hM hph hc hper rfl (natRows L) (natColsMix L s t) nl.hρ nl.hκ
      hlo a (by omega) (Sum.inr g)
    exact mixed_cutoff_piece_unwrapped hM hcur hc hHT hph σ hσN hper rfl L.Q.toNat β τ hQc hβ hτ
      hQβ a (by omega) g (by omega) (by omega) hok hgu (by omega) Ginv hGinv
      hmix hs hr0 hl' hD' hBβ hBβ' (2 + τ) (by omega)
  have hterm : secondCutoffPiece L s L.M τ (fun _ => 0) dT (2 + τ) = 0 :=
    mixed_terminal_piece hM hcur hc hHT hph σ hσN hper rfl L.Q.toNat β τ hQc hβ hτ hQβ g
      hmix hs hr0 hl' hD' hBβ (2 + τ) (by omega)
  have hFf : f = -Ff 2 := by
    dsimp only [f, Ff]
    rw [fineMixedF_two_eq_neg_coeff, hB, hC, htarget]
  have hF2 := fun o j => fineMixed_outside_zero_of_block hb hcur hc hph σ hσ
    (m := 2) le_rfl (by omega) o j
  have hF3 := fun o j => fineMixed_outside_zero_of_block hb hcur hc hph σ hσ
    (m := 3) (by omega) (by omega) o j
  obtain ⟨P, Q, -, hQ, hrel, -⟩ := mixed_b2_clock_data_F2 hl hD hin (mixed_lowP_mate hc hph)
    (mixed_lowG_mate hc hph) σ hσ hs hF2 hF3 (.inr g)
  have hev (R : ℚ[X]) : (R.comp (-X)).eval₂ (Rat.castHom Kf) θ =
      R.eval₂ (Rat.castHom Kf) (coordElt (clockG L s)) := by
    dsimp only [θ]
    rw [eval₂_comp]; simp
  have hQ' : (Q.comp (-X)).eval₂ (Rat.castHom Kf) θ ≠ 0 := by rw [hev]; exact hQ
  have hrel' : f * (Q.comp (-X)).eval₂ (Rat.castHom Kf) θ =
      (P.comp (-X)).eval₂ (Rat.castHom Kf) θ := by
    rw [hev, hev]
    exact hrel
  have hΘrel : Ff 2 * (Q.comp (-X)).eval₂ (Rat.castHom Kf) θ =
      ((-P).comp (-X)).eval₂ (Rat.castHom Kf) θ := by
    simpa only [hFf, neg_mul, neg_neg, Polynomial.neg_comp, Polynomial.eval₂_neg] using
      congrArg Neg.neg hrel'
  obtain ⟨t0, hdet⟩ := exists_hN (L := L) s (cellProfile L.V).2
  have hspA : span A = L.M := by
    dsimp only [A]
    rw [span_betaDiagramOf, span_profile_xi L, Int.toNat_natCast]
  change (fullMatrixOf (Function.update (hL L s) (span A) t0) A).det = 0 at hdet
  rw [hspA] at hdet
  refine ⟨letters_independent L s _ le_rfl, bigMoving_theta L s N ?_,
    P.comp (-X), Q.comp (-X), dT (2 + τ), hQ', hrel', ?_⟩
  · dsimp only [N]
    rw [hspA]
    omega
  · have h := heq_neutral s (by omega) hHT t0 hdet τ hτ Ff dT hcut hterm
      ((-P).comp (-X)) (Q.comp (-X)) hQ' hΘrel
    dsimp only at h
    have hRat (p q : ℚ[X]) : ratSeries (-p) q letterSeries = -ratSeries p q letterSeries := by
      unfold ratSeries
      rw [map_neg, neg_mul]
    have hMove : bigMoving L s N (neutralPoint L (-(dT (2 + τ)))) =
        -(bigMoving L s N (neutralPoint L (dT (2 + τ)))) := by
      rw [bigMoving_neutralPoint, bigMoving_neutralPoint, map_neg, map_neg]
    change _ + _ * bigMoving L s N (neutralPoint L (-(dT (2 + τ)))) = 0 at h
    have hMap (p : CohField[X]) :
        (-p).map (letterAlg L s : CohField →+* Kb) =
          -(p.map (letterAlg L s : CohField →+* Kb)) :=
      map_neg (Polynomial.mapRingHom (letterAlg L s : CohField →+* Kb)) p
    rw [hMove] at h
    simp only [Polynomial.neg_comp, hRat, mul_neg, stationary_clip_neg, hMap, map_neg,
      Polynomial.coe_neg] at h
    linear_combination -h

/-- `ph:stationary-packet` for any supplied active second response, with no private-band
condition on either the input or the shifted target. -/
theorem mixed_active_stationary_packet {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L) (hc : L.μ.case = .d)
    (hHT : HalfTurnPair L) {s t : ℕ} (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card) (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (g j : OutsideG L.μ.E L.μ.width)
    (ha : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr g) (.inr j) ≠ 0) :
    MixedStationaryPacket L s t σ g :=
  mixed_stationary_packet_of_current hb hcur hc hHT hph σ hσ g
    (mixed_active_target_lt_period hc hph σ hσ g j ha)

end SkewRibbonRecognition
