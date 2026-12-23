/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.SplB1Mono
import SkewRibbonRecognition.Children.SplBoxArr
import SkewRibbonRecognition.Children.SplTauWave
import SkewRibbonRecognition.Cofaces.MixedHcurlChain

/-!
# `hcurl` at a half-turn landing

`hcurl_chain` with the entry premises `hE`, `c ≠ 0`, the box identity `hbox` and the coframe
data derived: `hE` from `b1_entry_monomial` and `q1Entries_of_b1`, `hbox` from
`boxArr_mixedArray_eq_adjDiff`, the wave contacts `τ₀ = τ₁ = 0` from `tau_wave_zero_of_private`.

**Vacuous at the landing letters.**  The hypothesis that the full Jacobi-Trudi determinant vanishes
at `hMix L s` cannot hold there (the evaluated determinant is nonzero), so this file's statements
hold only at letters where it does; the landing uses the neutral-letter versions
(`matrixPowers_landing_neutral`, `matrixPowers_final_neutral`, `hGC_neutral'`, `q1Raw_neutral`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints SkewRibbonRecognition SkewCofactorIndependence
  SkewCoframeRigidity SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap Matrix

variable {n : ℕ} {F₀ H₀ : Diagram} {χ ψ : Chart} {L : LandingData}

local notation "F" => CoordField (LandingCoords L)

attribute [local instance] Classical.propDecidable

-- the proof instantiates a theorem with about forty hypotheses; elaboration exceeds the default
set_option maxHeartbeats 12800000 in
theorem hcurl_final (hb : BranchCtx n F₀ H₀ χ ψ L) (hM : Mates L.E L.w L.Q)
    (hcurE : CurrentEq L) (hc : L.μ.case = .d) (hH : HalfTurnPair L) (hM3 : 3 ≤ L.M)
    {s t : ℕ} (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (hph0 : L.μ.IsPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card) (hσ : natColsMix L s t σ = s) {r v : ℕ}
    (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width) (Q β τ : ℕ) (hQ : (Q : ℤ) = L.Q)
    (hβ : β < r) (hτ : τ ≤ 1) (hQβ : Q + β = (L.M + τ) * r + s) (a b : ℕ) (haM : a ≤ L.M)
    (hbM : b ≤ L.M) (g₀ g₁ : OutsideG L.μ.E L.μ.width)
    (hgv₀ : v < g₀.val.toNat) (hgr₀ : g₀.val.toNat < r)
    (hgv₁ : v < g₁.val.toNat) (hgr₁ : g₁.val.toNat < r)
    (hpriv₀ : (v : ℤ) < (g₀.val.toNat : ℤ) - L.δ) (hprivr₀ : (g₀.val.toNat : ℤ) - L.δ < r)
    (hpriv₁ : (v : ℤ) < (g₁.val.toNat : ℤ) - L.δ) (hprivr₁ : (g₁.val.toNat : ℤ) - L.δ < r)
    (hok₀ : MixedWaveOK L.M r v s t (natRows L) (natColsMix L s t) false
      ((L.M - a) * r + g₀.val.toNat))
    (hok₁ : MixedWaveOK L.M r v s t (natRows L) (natColsMix L s t) false
      ((L.M - b) * r + g₁.val.toNat))
    (β₀ τ₀ β₁ τ₁ : ℕ) (hβ₀ : β₀ < r) (hτ₀ : τ₀ ≤ 1) (hβ₁ : β₁ < r) (hτ₁ : τ₁ ≤ 1)
    (hQβ₀ : Q + β₀ = (L.M + τ₀) * r + g₀.val.toNat)
    (hQβ₁ : Q + β₁ = (L.M + τ₁) * r + g₁.val.toNat)
    (hwave₀ : ∀ k : Fin L.M, L.M * r + v < k.val * r + ((L.M - a) * r + g₀.val.toNat) →
      L.M + τ₀ ≤ (L.M - a) + k.val)
    (hwave₁ : ∀ k : Fin L.M, L.M * r + v < k.val * r + ((L.M - b) * r + g₁.val.toNat) →
      L.M + τ₁ ≤ (L.M - b) + k.val)
    (Ginv : PowerSeries (WaveRing F))
    (hGinv : Ginv * waveGK ((landingBaseG L s t : Polynomial F) : F⟦X⟧) false false
      ((L.M - a) * r + g₀.val.toNat) ((L.M - b) * r + g₁.val.toNat) = 1)
    (hmix : L.μ.case.IsMixed) (hs : s ∈ lowGPositions L t) (hr0 : L.μ.period.toNat ≠ 0)
    (hl : MixedWholeLists L (fun b => ((natRows L b : ℕ) : ℤ))
      (fun c => ((natColsMix L s t c : ℕ) : ℤ)))
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat
      (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ))).det)
    (hBβ₀ : ∀ b, ((natRows L b : ℕ) : ℤ) - β₀ < (L.μ.period.toNat : ℤ))
    (hBβ₁ : ∀ b, ((natRows L b : ℕ) : ℤ) - β₁ < (L.μ.period.toNat : ℤ))
    (hBβ : ∀ b, ((natRows L b : ℕ) : ℤ) - β < (L.μ.period.toNat : ℤ))
    (hok₀' : MixedWaveOK L.M r v s t (natRows L) (natColsMix L s t) false
      ((L.M - a) * r + g₁.val.toNat))
    (hok₁' : MixedWaveOK L.M r v s t (natRows L) (natColsMix L s t) false
      ((L.M - b) * r + g₀.val.toNat))
    (hwave₀' : ∀ k : Fin L.M, L.M * r + v < k.val * r + ((L.M - a) * r + g₁.val.toNat) →
      L.M + τ₁ ≤ (L.M - a) + k.val)
    (hwave₁' : ∀ k : Fin L.M, L.M * r + v < k.val * r + ((L.M - b) * r + g₀.val.toNat) →
      L.M + τ₀ ≤ (L.M - b) + k.val)
    (Ginv' : PowerSeries (WaveRing F))
    (hGinv' : Ginv' * waveGK ((landingBaseG L s t : Polynomial F) : F⟦X⟧) false false
      ((L.M - a) * r + g₁.val.toNat) ((L.M - b) * r + g₀.val.toNat) = 1)
    (hb' : b = L.M) (ha1 : 1 ≤ a)
    (hne : partialField (inFine L (Sum.inr g₁)) (fineMixedF L t L.μ.period.toNat L.δ
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (Sum.inr g₀)) ≠ 0)
    (hT : IsUnit (properMatrixOf (hMix L s) (betaDiagramOf (cellProfile L.V).2)).det)
    (hdet : (fullMatrixOf (hMix L s) (betaDiagramOf (cellProfile L.V).2)).det = 0)
    (hMx : (cellProfile L.V).2.xi 0 = L.M) :
    ∃ m : ℤ,
      ∑ E ∈ Finset.Ico a L.M,
          (coframeOf (hMix L s) (betaDiagramOf (cellProfile L.V).2)).coeff E *
        ∑ y ∈ Finset.HasAntidiagonal.antidiagonal (L.M + a - 1 - E),
          (PowerSeries.coeff y.1 (twistClockSeries L s m) / PowerSeries.coeff 0 (twistClockSeries L s m)) *
            (coframeOf (hMix L s) (betaDiagramOf (cellProfile L.V).2.rotate)).coeff y.2 =
        ∑ E ∈ Finset.Ico a L.M,
          (coframeOf (hMix L s) (betaDiagramOf (cellProfile L.V).2.rotate)).coeff E *
        ∑ y ∈ Finset.HasAntidiagonal.antidiagonal (L.M + a - 1 - E),
          (PowerSeries.coeff y.1 (twistClockSeries L s m) / PowerSeries.coeff 0 (twistClockSeries L s m)) *
            (coframeOf (hMix L s) (betaDiagramOf (cellProfile L.V).2)).coeff y.2 := by
  have hW : L.μ.W.Nonempty := nonempty_of_mixed L.legal (Or.inr hc)
  have nl := mixedListFacts hc hph
  have hσ' : listOf (landingColsMix L s t) (landingRows L).card σ = s := by
    rw [← nl.hC σ, hσ]
  obtain ⟨a', m, ha', ha0, hmono⟩ := b1_entry_monomial hb hcurE hc hph hM3 σ hσ' g₀ g₁ hne
  have hQM : (Q : ℤ) = L.M * r + L.δ := by
    have hN' : (span L.E : ℤ) = (span L.V : ℤ) * L.μ.period + L.μ.width :=
      MarkedInner.span_compose L.connV L.legal
    have : L.Q = (span L.E : ℤ) - L.w := rfl
    have hMM : (L.M : ℤ) = span L.V := rfl
    have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
    rw [hQ, this, hN', hMM.symm, hδ, hr]; ring
  obtain ⟨hτ₀0, hβ₀z⟩ := tau_wave_zero_of_private hQM hβ₀ hτ₀ hQβ₀ (by omega) hprivr₀
  obtain ⟨hτ₁0, hβ₁z⟩ := tau_wave_zero_of_private hQM hβ₁ hτ₁ hQβ₁ (by omega) hprivr₁
  have hβ₀e : β₀ = ((g₀.val.toNat : ℤ) - L.δ).toNat := by omega
  have hβ₁e : β₁ = ((g₁.val.toNat : ℤ) - L.δ).toNat := by omega
  obtain ⟨c, hc0, hE⟩ := q1Entries_of_b1 hb hcurE hc hph0 σ hσ g₀ g₁ (by omega) (by omega)
    a' m hmono ha' ha0
  subst hτ₀0 hτ₁0 hβ₀e hβ₁e
  have hbox := boxArr_mixedArray_eq_adjDiff hH s L.M hMx hT hdet
  refine ⟨m, ?_⟩
  exact hcurl_chain hM hcurE hc hph σ hσ hr hv Q β τ hQ hβ hτ hQβ a b haM hbM g₀ g₁ hgv₀ hgr₀
    hgv₁ hgr₁ hok₀ hok₁ _ 0 _ 0 hβ₀ hτ₀ hβ₁ hτ₁ hQβ₀ hQβ₁ hwave₀ hwave₁ Ginv hGinv hmix hs hr0 hl
    hD hBβ₀ hBβ₁ hBβ hok₀' hok₁' hwave₀' hwave₁' Ginv' hGinv' c
    (fun k => PowerSeries.coeff k (twistClockSeries L s m)) two_ne_zero hE hb' hc0 _
    (cornerOf_ne_zero_of_unit _ _ hT) _ _
    (fun k hk => coeff_coframeOf_eq_zero_of_top_le _ _ (by omega))
    (fun k hk => coeff_coframeOf_rotate_top s _ (by omega)) ha1 hbox

end SkewRibbonRecognition.Comparison
