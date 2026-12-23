-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/SplMatrixPowersOutcome.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/SplMatrixPowersOutcome.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/SplMatrixPowersOutcome.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.SplMatrixPowersFinalNeutral
import SkewRibbonRecognition.Children.SplOutcomeZero
import SkewRibbonRecognition.Children.SplMatrixPowersPacket
import SkewRibbonRecognition.Children.SplQ1EntriesB1
import SkewRibbonRecognition.Children.SplB1Mono
import SkewRibbonRecognition.Children.SplLandingProfile
import SkewRibbonRecognition.Cofaces.MixedQ1Instances

/-!
# The packet forces the exponent `0`, hence the flag outcome

On the weight line the exponent of the entry `∂_{g₁}F₁(g₀) = a ϑ^m` is `m = 0` (`(s - t) m = 0`), so the dichotomy at the neutral letters is the `p = 0` case and `outcome_of_p_zero` gives `MatrixPowersOutcome L`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap SkewCofactorIndependence Endpoints Polynomial

variable {n : ℕ} {F₀ H₀ : Diagram} {χ ψ : Chart} {L : LandingData}

attribute [local instance] Classical.propDecidable

-- the proof instantiates a theorem with about forty hypotheses; elaboration exceeds the default
set_option maxHeartbeats 12800000 in
theorem matrixPowersOutcome_of_line (hb : BranchCtx n F₀ H₀ χ ψ L) (hM : Mates L.E L.w L.Q)
    (hcurE : CurrentEq L) (hc : L.μ.case = .d) (hM3 : 3 ≤ L.M)
    {s t : ℕ} (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (hph0 : L.μ.IsPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card) (hσ : natColsMix L s t σ = s) {r v : ℕ}
    (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width) (Q β τ : ℕ) (hQ : (Q : ℤ) = L.Q)
    (hβ : β < r) (hτ : τ ≤ 1) (hQβ : Q + β = (L.M + τ) * r + s)
    (g₀ g₁ : OutsideG L.μ.E L.μ.width)
    (hgv₀ : v < g₀.val.toNat) (hgr₀ : g₀.val.toNat < r)
    (hgv₁ : v < g₁.val.toNat) (hgr₁ : g₁.val.toNat < r)
    (hpriv₀ : (v : ℤ) < (g₀.val.toNat : ℤ) - L.δ) (hprivr₀ : (g₀.val.toNat : ℤ) - L.δ < r)
    (hpriv₁ : (v : ℤ) < (g₁.val.toNat : ℤ) - L.δ) (hprivr₁ : (g₁.val.toNat : ℤ) - L.δ < r)
    (hmix : L.μ.case.IsMixed) (hs : s ∈ lowGPositions L t) (hr0 : L.μ.period.toNat ≠ 0)
    (hl : MixedWholeLists L (fun b => ((natRows L b : ℕ) : ℤ))
      (fun c => ((natColsMix L s t c : ℕ) : ℤ)))
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat
      (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ))).det)
    (hBβ : ∀ b, ((natRows L b : ℕ) : ℤ) - β < (L.μ.period.toNat : ℤ))
    (hne : partialField (inFine L (Sum.inr g₁)) (fineMixedF L t L.μ.period.toNat L.δ
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (Sum.inr g₀)) ≠ 0)
    (hline : (g₀.val : ℤ) + g₁.val = L.μ.period + s + t + L.δ)
    (t0 : CoordField (BigCoords L))
    (hdet : (fullMatrixOf (Function.update (hL L s) L.M t0)
      (betaDiagramOf (cellProfile L.V).2)).det = 0) :
    MatrixPowersOutcome L := by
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
  have hm0 : m = 0 := by
    simp only [inPos, Sum.elim_inr] at hm
    rw [hper, hg0, hg1] at hm
    have h2 : ((s : ℤ) - t) * m = 0 := by rw [hm]; linarith
    rcases mul_eq_zero.mp h2 with h | h
    · omega
    · exact h
  rw [hm0] at hmono
  obtain ⟨c, hc0, hE⟩ := q1Entries_of_b1 hb hcurE hc hph0 σ hσ g₀ g₁ (by omega) (by omega)
    a' 0 hmono ha' ha0
  set rho : ℕ → CoordField (LandingCoords L) :=
    fun k => PowerSeries.coeff k (twistClockSeries L s 0) with hrho
  have hρ0 : rho 0 ≠ 0 := by
    simpa [hrho, PowerSeries.coeff_zero_eq_constantCoeff_apply] using
      twistClockSeries_zero_ne (L := L) s 0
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
    q1Raw_all_cutoffs_unwrapped hM hcurE hc hph σ hσ hr hv Q β τ hQ hβ hτ hQβ g₀ g₁ hgv₀
      (by omega) hgv₁ (by omega) (by omega) hprivr₀ (by omega) hprivr₁ hmix hs hr0 hl hD hBβ c rho
      two_ne_zero hE a b ha hb
  rw [hq0, hq1] at hQ1
  rw [hq0, hq1] at hE
  exact outcome_of_p_zero s t0 (matrixPowers_final_neutral s (by omega) t0 hdet x₀ x₁ c hc0 rho hρ0 hE hQ1)

end SkewRibbonRecognition
