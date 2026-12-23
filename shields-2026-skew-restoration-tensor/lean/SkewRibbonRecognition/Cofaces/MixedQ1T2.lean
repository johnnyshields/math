-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedQ1T2.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedQ1T2.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedQ1T2.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedE2T2

/-!
# The `q = 1` identity with the baseline kept, at the landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers` at cutoffs with
`(M - a) + (M - b) < M`: the second-derivative cutoff equation split by fine order, at order
`q = 1`, with the substituted baseline `T₂` retained.

* `mixed_q1_T2`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints SkewRibbonRecognition

variable {L : LandingData}

local notation "F" => CoordField (LandingCoords L)

attribute [local instance] Classical.propDecidable
noncomputable local instance (priority := 2000) oreAlgMQT {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

set_option maxHeartbeats 12800000 in
theorem mixed_q1_T2 (hM : Mates L.E L.w L.Q) (hcurE : CurrentEq L)
    (hc : L.μ.case = .d) {s t : ℕ} (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card) (hσ : natColsMix L s t σ = s) {r v : ℕ}
    (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width) (Q β τ : ℕ) (hQ : (Q : ℤ) = L.Q)
    (hβ : β < r) (hτ : τ ≤ 1) (hQβ : Q + β = (L.M + τ) * r + s) (a b : ℕ) (haM : a ≤ L.M)
    (hbM : b ≤ L.M) (g₀ g₁ : OutsideG L.μ.E L.μ.width)
    (hgv₀ : v < g₀.val.toNat) (hgr₀ : g₀.val.toNat < r + v)
    (hgv₁ : v < g₁.val.toNat) (hgr₁ : g₁.val.toNat < r + v)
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
    (hBβ : ∀ b, ((natRows L b : ℕ) : ℤ) - β < (L.μ.period.toNat : ℤ)) :
    (∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M, mixedArray L s j k *
      ((if a ≤ k ∧ 0 ≤ (j : ℤ) + a - k - ((L.M - b : ℕ) : ℤ) - 2 + 1 then
        PowerSeries.coeff (((j : ℤ) + a - k - ((L.M - b : ℕ) : ℤ) - 2 + 1).toNat)
          (mixedTwistMap L s (partialField (inFine L (.inr g₁)) (PowerSeries.coeff (τ₀ + 1)
            (mixedTheta (alphabet (fineH L t)) L.μ.period.toNat
              (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ
              (β₀ : ℤ))))) else 0)
      + (if b ≤ k ∧ 0 ≤ (j : ℤ) + b - k - ((L.M - a : ℕ) : ℤ) - 2 + 1 then
        PowerSeries.coeff (((j : ℤ) + b - k - ((L.M - a : ℕ) : ℤ) - 2 + 1).toNat)
          (mixedTwistMap L s (partialField (inFine L (.inr g₀)) (PowerSeries.coeff (τ₁ + 1)
            (mixedTheta (alphabet (fineH L t)) L.μ.period.toNat
              (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ
              (β₁ : ℤ))))) else 0)))
      = t2Piece L s ((L.M - a) + (L.M - b)) τ
        (fun m => partialField (inFine L (.inr g₁)) (partialField (inFine L (.inr g₀))
          (PowerSeries.coeff m (mixedTheta (alphabet (fineH L t)) L.μ.period.toNat
            (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ
            (β : ℤ)))))
          (τ + 1) := by
  have hz := mixed_respOrientation2_den hM hcurE hc hph σ hσ hr hv Q β τ hQ hβ hτ hQβ a b haM hbM
    g₀ g₁ hgv₀ hgr₀ hgv₁ hgr₁ hok₀ hok₁ β₀ τ₀ β₁ τ₁ hβ₀ hτ₀ hβ₁ hτ₁ hQβ₀ hQβ₁ hwave₀ hwave₁
    Ginv hGinv
  have hrt : L.μ.period.toNat = r := by omega
  subst hrt
  refine e2_q1_identity_T2 s a b τ τ₀ τ₁ haM hbM hτ hτ₀ hτ₁
    (fun m => partialField (inFine L (.inr g₁)) (PowerSeries.coeff m
      (mixedTheta (alphabet (fineH L t)) L.μ.period.toNat
        (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ (β₀ : ℤ))))
    (fun m => partialField (inFine L (.inr g₀)) (PowerSeries.coeff m
      (mixedTheta (alphabet (fineH L t)) L.μ.period.toNat
        (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ (β₁ : ℤ))))
    (fun m => partialField (inFine L (.inr g₁)) (partialField (inFine L (.inr g₀))
      (PowerSeries.coeff m (mixedTheta (alphabet (fineH L t)) L.μ.period.toNat
        (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ (β : ℤ)))))
    (fun n => mixedRespDer L s t L.μ.period.toNat (natRows L) (natColsMix L s t) σ
      (partialField (landingGC L g₁)) β₀ τ₀ (L.M - b) n)
    (fun n => mixedRespDer L s t L.μ.period.toNat (natRows L) (natColsMix L s t) σ
      (partialField (landingGC L g₀)) β₁ τ₁ (L.M - a) n)
    (fun n => if (L.M - a) + (L.M - b) ≤ n then
          partialField (landingGC L g₁) (partialField (landingGC L g₀)
            (PowerSeries.coeff (n - ((L.M - a) + (L.M - b)))
              (mixedTheta (alphabet (wholeH L s t)) L.μ.period.toNat
                (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ
                (β : ℤ)))) else 0)
    (mixedRespDer_form hmix hs hr0 hl hD g₁ β₀ τ₀ (L.M - b) hBβ₀)
    (mixedRespDer_form hmix hs hr0 hl hD g₀ β₁ τ₁ (L.M - a) hBβ₁) ?_ hz
  intro n
  by_cases hn : (L.M - a) + (L.M - b) ≤ n
  · rw [if_pos hn, if_pos hn]
    exact partialField2_mixedThetaRecord s t hmix hs hr0 (natRows L) (natColsMix L s t) σ β hl hD
      hBβ (.inr g₀) (.inr g₁) (n - ((L.M - a) + (L.M - b)))
  · rw [if_neg hn, if_neg hn]

end SkewRibbonRecognition.Comparison
