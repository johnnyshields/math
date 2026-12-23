-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/SplLineOfPrivate.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/SplLineOfPrivate.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/SplLineOfPrivate.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.SplMatrixPowersFinalNeutral
import SkewRibbonRecognition.Children.SplOutcomeZero
import SkewRibbonRecognition.Children.SplLandingDichotomy
import SkewRibbonRecognition.Cofaces.MixedMatrixPowersFinal
import SkewRibbonRecognition.Cofaces.MatrixPowersChain
import SkewRibbonRecognition.Children.SplMatrixPowersPacket
import SkewRibbonRecognition.Children.SplQ1EntriesB1
import SkewRibbonRecognition.Children.SplB1Mono
import SkewRibbonRecognition.Children.SplLandingProfile
import SkewRibbonRecognition.Cofaces.MixedQ1Instances

/-!
# The weight line at unwrapped wave contacts

At an active pair in the outside band with unwrapped targets, the landing
dichotomy rules out nonzero clock exponent and gives the coarse half-turn.
The two input labels therefore sum to `r + s + t + δ`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap SkewCofactorIndependence

attribute [local instance] Classical.propDecidable

/-- **A nonzero clock exponent is impossible.**  If the landing dichotomy holds at an exponent
`m ≠ 0`, then either the coframes of the two profiles agree (outcome 1), or the row bridge
(`m ≥ 1`) or the column bridge (`m ≤ -1`) gives outcome 2 or 3; each makes `V'` a translate of
`V`, contradicting `L.ne`.  The half-turn outcome never arises at `m ≠ 0`. -/
theorem no_nonzero_exponent (L : LandingData) (s : ℕ) (m : ℤ) (hm : m ≠ 0)
    (h :
      let Hb : ℕ → CoordField (LandingCoords L) := fun k =>
        PowerSeries.coeff k (twistClockSeries L s m) / PowerSeries.coeff 0 (twistClockSeries L s m)
      let G := coframeOf (hMix L s) (betaDiagramOf (cellProfile L.V).2)
      let C := leftCoframeOf (hMix L s) (betaDiagramOf (cellProfile L.V).2)
      let G' := coframeOf (hMix L s) (betaDiagramOf (cellProfile L.V').2)
      let C' := leftCoframeOf (hMix L s) (betaDiagramOf (cellProfile L.V').2)
      (G = G' ∧ tprod L.M Hb C = tprod L.M Hb C') ∨ (G = tprod L.M Hb C' ∧ tprod L.M Hb C = G')) :
    False := by
  classical
  dsimp only at h
  have hx0 : (cellProfile L.V).2.xi 0 = (L.M : ℤ) := span_profile_xi L
  have hx0' : (cellProfile L.V').2.xi 0 = (L.M : ℤ) := span_profile_xi' L
  have hCv : ∀ k, L.M ≤ k →
      (leftCoframeOf (hMix L s) (betaDiagramOf (cellProfile L.V).2)).coeff k = 0 :=
    fun k hk => leftCoframeOf_coeff_ge L s _ (by rw [hx0]; simpa using hk)
  have hCv' : ∀ k, L.M ≤ k →
      (leftCoframeOf (hMix L s) (betaDiagramOf (cellProfile L.V').2)).coeff k = 0 :=
    fun k hk => leftCoframeOf_coeff_ge L s _ (by rw [hx0']; simpa using hk)
  have hc0 : PowerSeries.coeff 0 (twistClockSeries L s m) ≠ 0 := by
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using
      twistClockSeries_zero_ne (L := L) s m
  have hMM : (cellProfile L.V).2.xi 0 = (cellProfile L.V').2.xi 0 := by rw [hx0, hx0']
  -- the first alternative: equal flags, hence a translate
  have alt1 : (coframeOf (hMix L s) (betaDiagramOf (cellProfile L.V).2) =
        coframeOf (hMix L s) (betaDiagramOf (cellProfile L.V').2) ∧
      leftCoframeOf (hMix L s) (betaDiagramOf (cellProfile L.V).2) =
        leftCoframeOf (hMix L s) (betaDiagramOf (cellProfile L.V').2)) → False := by
    rintro ⟨hG, hC⟩
    obtain ⟨hY, hX⟩ := flags_eq_of_coframes_eq s _ _ hG hC hMM
    have hx : betaX L.V' = betaX L.V := by
      ext x
      rw [Endpoints.mem_betaX_iff, Endpoints.mem_betaX_iff]
      exact (hX x).symm
    have hy : betaY L.V' = betaY L.V := by
      ext y
      rw [Endpoints.mem_betaY_iff, Endpoints.mem_betaY_iff]
      exact (hY y).symm
    obtain ⟨t, ht⟩ := eq_translate_of_flags L.connV L.connV' hx.symm hy.symm
    exact L.ne t ht
  have hD := isConnectedSkew_rotate L.connV
  have hspan : span (SkewGluing.rotate L.V) = span L.V' := by
    rw [span_rotate]; exact L.span_eq
  rcases lt_or_gt_of_ne hm with hm | hm
  · set q := (-m).toNat with hq
    have hq1 : 1 ≤ q := by omega
    have hSx : Cong L.M (twistClockSeries L s m) (((-PowerSeries.mk (hMix L s)) ^ q)⁻¹) :=
      cong_iff.mpr fun k hk => by
        have := twistClockSeries_coeff_eq (L := L) s m k hk.le
        unfold negRPow at this
        rw [if_neg (by omega)] at this
        exact this
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact alt1 ⟨h1, tprod_cancel L.M _ hc0 _ _ hCv hCv' h2⟩
    · obtain ⟨T, hT⟩ := exists_T_col (nonRows (SkewGluing.rotate L.V))
        (posCols (SkewGluing.rotate L.V))
        (fun m' hm' => by
          have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hm').1).1
          omega) q
      have hG' := atlasBridgeCol2 L s q hq1 _ hSx h2.symm T hT
      have hall := outcome_column hD hspan q hq1 T hT hG'
      obtain ⟨t, ht⟩ := eq_translate_of_all_columns L.connV' hall L.connV.1 L.schur_eq
      have : L.V' = translate (-t) L.V := by
        rw [ht, SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]
      exact L.ne (-t) this
  · set p := m.toNat with hp
    have hp1 : 1 ≤ p := by omega
    have hSx : Cong L.M (twistClockSeries L s m) ((-PowerSeries.mk (hMix L s)) ^ p) :=
      cong_iff.mpr fun k hk => by
        have := twistClockSeries_coeff_eq (L := L) s m k hk.le
        unfold negRPow at this
        rw [if_pos hm.le] at this
        exact this
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact alt1 ⟨h1, tprod_cancel L.M _ hc0 _ _ hCv hCv' h2⟩
    · obtain ⟨T, hT⟩ := exists_T_row (nonRows (SkewGluing.rotate L.V))
        (posCols (SkewGluing.rotate L.V))
        (fun m' hm' => by
          have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hm').1).1
          omega) p
      have hP' := atlasBridgeRow2 L s p hp1 _ hSx h2.symm T hT
      have hno := outcome_row hD hspan L.connV' p hp1 T hT hP'
      obtain ⟨t, ht⟩ := eq_translate_of_no_row L.connV' hno L.connV.1 L.schur_eq
      have : L.V' = translate (-t) L.V := by
        rw [ht, SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]
      exact L.ne (-t) this

variable {n : ℕ} {F₀ H₀ : Diagram} {χ ψ : Chart} {L : LandingData}

attribute [local instance] Classical.propDecidable

-- the proof instantiates a theorem with about forty hypotheses; elaboration exceeds the default
set_option maxHeartbeats 12800000 in
theorem activeOnLine_unwrapped (hb : BranchCtx n F₀ H₀ χ ψ L) (hM : Mates L.E L.w L.Q)
    (hcurE : CurrentEq L) (hc : L.μ.case = .d) (hM3 : 3 ≤ L.M)
    {s t : ℕ} (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (hph0 : L.μ.IsPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card) (hσ : natColsMix L s t σ = s) {r v : ℕ}
    (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width) (Q β τ : ℕ) (hQ : (Q : ℤ) = L.Q)
    (hβ : β < r) (hτ : τ ≤ 1) (hQβ : Q + β = (L.M + τ) * r + s)
    (g₀ g₁ : OutsideG L.μ.E L.μ.width)
    (hgv₀ : v < g₀.val.toNat) (hgr₀ : g₀.val.toNat < r + v)
    (hgv₁ : v < g₁.val.toNat) (hgr₁ : g₁.val.toNat < r + v)
    (hpriv₀ : 0 ≤ (g₀.val.toNat : ℤ) - L.δ) (hprivr₀ : (g₀.val.toNat : ℤ) - L.δ < r)
    (hpriv₁ : 0 ≤ (g₁.val.toNat : ℤ) - L.δ) (hprivr₁ : (g₁.val.toNat : ℤ) - L.δ < r)
    (hmix : L.μ.case.IsMixed) (hs : s ∈ lowGPositions L t) (hr0 : L.μ.period.toNat ≠ 0)
    (hl : MixedWholeLists L (fun b => ((natRows L b : ℕ) : ℤ))
      (fun c => ((natColsMix L s t c : ℕ) : ℤ)))
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat
      (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ))).det)
    (hBβ : ∀ b, ((natRows L b : ℕ) : ℤ) - β < (L.μ.period.toNat : ℤ))
    (hne : partialField (inFine L (Sum.inr g₁)) (fineMixedF L t L.μ.period.toNat L.δ
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (Sum.inr g₀)) ≠ 0)
    (t0 : CoordField (BigCoords L))
    (hdet : (fullMatrixOf (Function.update (hL L s) L.M t0)
      (betaDiagramOf (cellProfile L.V).2)).det = 0) :
    (g₀.val : ℤ) + g₁.val = L.μ.period + s + t + L.δ ∧ HalfTurnPair L := by
  have hW : L.μ.W.Nonempty := nonempty_of_mixed L.legal (Or.inr hc)
  have nl := mixedListFacts hc hph
  have hσ' : listOf (landingColsMix L s t) (landingRows L).card σ = s := by
    rw [← nl.hC σ, hσ]
  obtain ⟨a', m, hm, ha', ha0, hmono⟩ := b1_entry_monomial_w hb hcurE hc hph hM3 σ hσ' g₀ g₁ hne
  obtain ⟨hts', hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  have hper : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := by
    have : (L.μ.width : ℤ) < L.μ.period := by
      have := L.legal.2.2.1
      unfold MarkedInner.IsNarrow at this
      omega
    omega
  have hg0 : ((g₀.val.toNat : ℕ) : ℤ) = g₀.val := Int.toNat_of_nonneg (by omega)
  have hg1 : ((g₁.val.toNat : ℕ) : ℤ) = g₁.val := Int.toNat_of_nonneg (by omega)
  obtain ⟨c, hc0, hE⟩ := q1Entries_of_b1 hb hcurE hc hph0 σ hσ g₀ g₁ (by omega) (by omega)
    a' m hmono ha' ha0
  set rho : ℕ → CoordField (LandingCoords L) :=
    fun k => PowerSeries.coeff k (twistClockSeries L s m) with hrho
  have hρ0 : rho 0 ≠ 0 := by
    simpa [hrho, PowerSeries.coeff_zero_eq_constantCoeff_apply] using
      twistClockSeries_zero_ne (L := L) s m
  set x₀ := partialField (inFine L (Sum.inr g₁)) (PowerSeries.coeff (0 + 1)
    (mixedTheta (alphabet (fineH L t)) L.μ.period.toNat
      (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ
      ((((g₀.val.toNat : ℤ) - L.δ).toNat : ℕ) : ℤ))) with hx₀
  set x₁ := partialField (inFine L (Sum.inr g₀)) (PowerSeries.coeff (0 + 1)
    (mixedTheta (alphabet (fineH L t)) L.μ.period.toNat
      (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ
      ((((g₁.val.toNat : ℤ) - L.δ).toNat : ℕ) : ℤ))) with hx₁
  have hq0 : q1Entry L s t (natRows L) (natColsMix L s t) σ g₁
      (((g₀.val.toNat : ℤ) - L.δ).toNat) 0 = fun n => PowerSeries.coeff n (mixedTwistMap L s x₀) :=
    rfl
  have hq1 : q1Entry L s t (natRows L) (natColsMix L s t) σ g₀
      (((g₁.val.toNat : ℤ) - L.δ).toNat) 0 = fun n => PowerSeries.coeff n (mixedTwistMap L s x₁) :=
    rfl
  have hQ1 := fun a b (ha : a ≤ L.M) (hb : b ≤ L.M) =>
    q1Raw_all_cutoffs_unwrapped hM hcurE hc hph σ hσ hr hv Q β τ hQ hβ hτ hQβ g₀ g₁ hgv₀ hgr₀
      hgv₁ hgr₁ hpriv₀ hprivr₀ hpriv₁ hprivr₁ hmix hs hr0 hl hD hBβ c rho two_ne_zero hE a b ha hb
  rw [hq0, hq1] at hQ1
  rw [hq0, hq1] at hE
  have hbig := matrixPowers_final_neutral s (by omega) t0 hdet x₀ x₁ c hc0 rho hρ0 hE hQ1
  have hland := landing_dichotomy s t0 m hbig
  have hHT := matrixPowers_conclusion L (mixedOutcome_of_dichotomy L s m hland)
  have hm0 : m = 0 := by
    by_contra hne0
    exact no_nonzero_exponent L s m hne0 hland
  subst hm0
  simp only [inPos, Sum.elim_inr] at hm
  rw [hper, hg0, hg1] at hm
  exact ⟨by linarith, hHT⟩

end SkewRibbonRecognition
