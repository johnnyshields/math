-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/SecondResponseZero.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/SecondResponseZero.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/SecondResponseZero.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.HeqNonself
import SkewRibbonRecognition.Children.HeqLetters
import SkewRibbonRecognition.Children.SplB2F2
import SkewRibbonRecognition.Children.SplStationaryHw
import SkewRibbonRecognition.Cofaces.MixedSecondCutoffs

/-!
# The supplied second response of a private active input vanishes

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:vanishing`: at a half-turn coarse pair
and a private active input `g`, the second fine response `F₂` of `g` is zero.  The cutoff pieces
of `ph:second-cutoffs` and `ph:second-terminal` feed `second_response_zero`, with the clock
rational form and the weight of `F₂` from `mixed_stationary_data_F2`.

* `fineMixedF_two_eq_neg_coeff`, `private_second_response_zero`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

attribute [local instance] Classical.propDecidable

variable {L : LandingData}

theorem fineMixedF_two_eq_neg_coeff {t r : ℕ} {δ : ℤ} {k : ℕ} (B₀ C₀ : Fin k → ℤ) (σ : Fin k)
    (g : OutsideG L.μ.E L.μ.width) :
    fineMixedF L t r δ B₀ C₀ σ 2 (Sum.inr g) =
      -PowerSeries.coeff 2 (mixedTheta (alphabet (fineH L t)) r B₀ C₀ σ
        ((g.val.toNat : ℤ) - δ)) := by
  unfold fineMixedF
  simp only [inKind, inPos, Sum.elim_inr, Bool.false_eq_true, mixedKindF, if_false, mixedFG,
    coeffZ, if_neg (by norm_num : ¬ (2 : ℤ) < 0), map_neg]
  rfl

theorem private_second_response_zero (hM : Mates L.E L.w L.Q) (hcurE : CurrentEq L)
    (hc : L.μ.case = .d) (hHT : HalfTurnPair L) {s t : ℕ}
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : natColsMix L s t σ = s) {r v : ℕ} (hr : (r : ℤ) = L.μ.period)
    (hv : (v : ℤ) = L.μ.width) (Q β τ : ℕ) (hQ : (Q : ℤ) = L.Q) (hβ : β < r) (hτ : τ ≤ 1)
    (hQβ : Q + β = (L.M + τ) * r + s)
    (g : OutsideG L.μ.E L.μ.width)
    (hgv : v < g.val.toNat) (hgr : g.val.toNat < r)
    (hok : ∀ a, 1 ≤ a → a ≤ L.M - 1 → MixedWaveOK L.M r v s t (natRows L) (natColsMix L s t) false
      ((L.M - a) * r + g.val.toNat))
    (hpriv : (v : ℤ) < (g.val.toNat : ℤ) - L.δ) (hprivr : (g.val.toNat : ℤ) - L.δ < r)
    (Ginv : ℕ → PowerSeries (WaveRing (CoordField (LandingCoords L))))
    (hGinv : ∀ a, 1 ≤ a → a ≤ L.M - 1 → Ginv a * waveGK
      ((landingBaseG L s t : Polynomial (CoordField (LandingCoords L))) :
        PowerSeries (CoordField (LandingCoords L))) false false
      ((L.M - a) * r + g.val.toNat) ((L.M - a) * r + g.val.toNat) = 1)
    (hmix : L.μ.case.IsMixed) (hs : s ∈ lowGPositions L t) (hr0 : L.μ.period.toNat ≠ 0)
    (hl : MixedWholeLists L (fun b => ((natRows L b : ℕ) : ℤ))
      (fun c => ((natColsMix L s t c : ℕ) : ℤ)))
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat
      (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ))).det)
    (hBβ : ∀ b, ((natRows L b : ℕ) : ℤ) - β < (L.μ.period.toNat : ℤ))
    (hBβ' : ∀ b, ((natRows L b : ℕ) : ℤ) - (((g.val.toNat : ℤ) - L.δ).toNat : ℕ) <
      (L.μ.period.toNat : ℤ))
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - L.δ)
    (hmateP : ∀ k ∈ lowPPositions L, ∃ p : OutsideP L.μ.E L.μ.width,
      p.val.toNat = L.μ.period.toNat + k)
    (hmateG : ∀ k ∈ lowGPositions L t, k ≠ s → ∃ g : OutsideG L.μ.E L.μ.width,
      g.val.toNat = L.μ.period.toNat + k)
    (hst : t < s)
    (hF2 : ∀ o j, partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat L.δ (fun b => ((natRows L b : ℕ) : ℤ))
        (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ 2 o) = 0)
    (hF3 : ∀ o j, partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat L.δ (fun b => ((natRows L b : ℕ) : ℤ))
        (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ 3 o) = 0) :
    fineMixedF L t L.μ.period.toNat L.δ (fun b => ((natRows L b : ℕ) : ℤ))
      (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ 2 (Sum.inr g) = 0 := by
  classical
  have hM3 : 3 ≤ L.M := L.span_ge
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  have hvr : (L.μ.width : ℤ) < L.μ.period := by
    have := L.legal.2.2.1
    unfold MarkedInner.IsNarrow at this
    omega
  have hper : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hg0 : ((g.val.toNat : ℕ) : ℤ) = g.val := by
    have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp g.property).1).1
    exact Int.toNat_of_nonneg (by omega)
  have hσz : (((natColsMix L s t σ : ℕ) : ℤ)) = s := by exact_mod_cast hσ
  have hρ : (((s - t : ℕ) : ℕ) : ℤ) = (s : ℤ) - t := by omega
  set w₂ : ℕ := ((s : ℤ) - (((inPos L (Sum.inr g : OutIn L) : ℕ) : ℤ) - L.δ) +
    L.μ.period.toNat * 2).toNat with hw₂def
  have hw₂ : (w₂ : ℤ) = s - (((inPos L (Sum.inr g : OutIn L) : ℕ) : ℤ) - L.δ) +
      L.μ.period.toNat * 2 := by
    rw [hw₂def]
    apply Int.toNat_of_nonneg
    simp only [inPos, Sum.elim_inr]
    omega
  have hw := mixed_hw_of_private_input hc hph g (by omega) (s - t) w₂ hρ hw₂
  obtain ⟨P, Q', hQ0, hQe, hrel, -, hhom⟩ := mixed_stationary_data_F2 hl hD hin hmateP hmateG σ
    hσz hs hst hF2 hF3 (Sum.inr g) (s - t) w₂ hρ hw₂ hw
  have hcut := fun a (h1 : 1 ≤ a) (h2 : a ≤ L.M - 1) =>
    mixed_cutoff_piece_unwrapped hM hcurE hc hHT hph σ hσ hr hv Q β τ hQ hβ hτ hQβ a (by omega)
      g hgv (by omega) (hok a h1 h2) (by omega) hprivr (Ginv a) (hGinv a h1 h2)
      hmix hs hr0 hl hD hBβ hBβ' (2 + τ) (by omega)
  have hterm := mixed_terminal_piece hM hcurE hc hHT hph σ hσ hr hv Q β τ hQ hβ hτ hQβ g
    hmix hs hr0 hl hD hBβ (2 + τ) (by omega)
  have hMx : (cellProfile L.V).2.xi 0 = L.M := span_profile_xi L
  obtain ⟨t0, hdet⟩ := exists_hN (L := L) s (cellProfile L.V).2
  have hspA : SkewCoframeRigidity.Coframe.span (betaDiagramOf (cellProfile L.V).2) = L.M := by
    rw [span_betaDiagramOf, hMx, Int.toNat_natCast]
  rw [hspA] at hdet
  have hF : fineMixedF L t L.μ.period.toNat L.δ (fun b => ((natRows L b : ℕ) : ℤ))
      (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ 2 (Sum.inr g) =
      -PowerSeries.coeff 2 (mixedTheta (alphabet (fineH L t)) L.μ.period.toNat
        (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ
        ((((g.val.toNat : ℤ) - L.δ).toNat : ℕ) : ℤ)) := by
    have e : ((((g.val.toNat : ℤ) - L.δ).toNat : ℕ) : ℤ) = (g.val.toNat : ℤ) - L.δ :=
      Int.toNat_of_nonneg (by omega)
    rw [fineMixedF_two_eq_neg_coeff, e]
  have hz := second_response_zero (L := L) s (by omega) hHT t0 hdet (betaDiagram_ne_rotate hHT) τ hτ
    (fun q => PowerSeries.coeff q (mixedTheta (alphabet (fineH L t)) L.μ.period.toNat
      (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ
      ((((g.val.toNat : ℤ) - L.δ).toNat : ℕ) : ℤ)))
    (fun q => partialField (inFine L (.inr g)) (PowerSeries.coeff q
      (mixedTheta (alphabet (fineH L t)) L.μ.period.toNat
        (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ (β : ℤ))))
    hcut hterm (-P) Q' hQ0 hQe (by
      rw [Polynomial.eval₂_neg]
      have := hrel
      rw [hF] at this
      linear_combination (-1 : CoordField (FineCoords L)) * this) hw (by
      rw [Polynomial.neg_comp]
      linear_combination (-1 : Polynomial ℚ) * hhom)
  rw [hF]
  simpa using hz

end SkewRibbonRecognition
