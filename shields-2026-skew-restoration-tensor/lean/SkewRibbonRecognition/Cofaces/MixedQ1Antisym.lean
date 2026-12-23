-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedQ1Antisym.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedQ1Antisym.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedQ1Antisym.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedQ1T2
import SkewRibbonRecognition.Cofaces.MixedAntisym

/-!
# `Q1Raw` at the landing, from the two ordered pairs of inputs

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`: `mixed_q1_T2` at
`(g₀, g₁)` and at `(g₁, g₀)`, with the same cutoffs `(a, b)`, has the first-wave entry of the
second instance equal to the second-wave entry of the first and the same baseline
`∂_{g₁}∂_{g₀}[u^{τ+1}]Θ_β` (partial derivatives commute); `q1Raw_of_antisym` then removes it.

* `mixed_q1_raw_antisym`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints SkewRibbonRecognition

variable {L : LandingData}

local notation "F" => CoordField (LandingCoords L)

attribute [local instance] Classical.propDecidable
noncomputable local instance (priority := 2000) oreAlgMQA {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

set_option maxHeartbeats 12800000 in
theorem mixed_q1_raw_antisym (hM : Mates L.E L.w L.Q) (hcurE : CurrentEq L)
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
    (c : F) (rho : ℕ → F) (h2 : (2 : F) ≠ 0)
    (hE : Q1Entries
      (fun n => PowerSeries.coeff n (mixedTwistMap L s (partialField (inFine L (.inr g₁))
        (PowerSeries.coeff (τ₀ + 1) (mixedTheta (alphabet (fineH L t)) L.μ.period.toNat
          (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ
          (β₀ : ℤ))))))
      (fun n => PowerSeries.coeff n (mixedTwistMap L s (partialField (inFine L (.inr g₀))
        (PowerSeries.coeff (τ₁ + 1) (mixedTheta (alphabet (fineH L t)) L.μ.period.toNat
          (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ
          (β₁ : ℤ))))))
      c rho) :
    Q1Raw L.M (fun j k => mixedArray L s j k)
      (fun n => PowerSeries.coeff n (mixedTwistMap L s (partialField (inFine L (.inr g₁))
        (PowerSeries.coeff (τ₀ + 1) (mixedTheta (alphabet (fineH L t)) L.μ.period.toNat
          (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ
          (β₀ : ℤ))))))
      (fun n => PowerSeries.coeff n (mixedTwistMap L s (partialField (inFine L (.inr g₀))
        (PowerSeries.coeff (τ₁ + 1) (mixedTheta (alphabet (fineH L t)) L.μ.period.toNat
          (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ
          (β₁ : ℤ))))))
      a b := by
  have i1 := mixed_q1_T2 hM hcurE hc hph σ hσ hr hv Q β τ hQ hβ hτ hQβ a b haM hbM g₀ g₁ hgv₀ hgr₀
    hgv₁ hgr₁ hok₀ hok₁ β₀ τ₀ β₁ τ₁ hβ₀ hτ₀ hβ₁ hτ₁ hQβ₀ hQβ₁ hwave₀ hwave₁ Ginv hGinv hmix hs hr0
    hl hD hBβ₀ hBβ₁ hBβ
  have i2 := mixed_q1_T2 hM hcurE hc hph σ hσ hr hv Q β τ hQ hβ hτ hQβ a b haM hbM g₁ g₀ hgv₁ hgr₁
    hgv₀ hgr₀ hok₀' hok₁' β₁ τ₁ β₀ τ₀ hβ₁ hτ₁ hβ₀ hτ₀ hQβ₁ hQβ₀ hwave₀' hwave₁' Ginv' hGinv' hmix
    hs hr0 hl hD hBβ₁ hBβ₀ hBβ
  refine q1Raw_of_antisym L.M _ _ _ c rho hE h2 a b _ _ i1 i2 ?_
  congr 1
  funext m
  exact partialField_comm _ _ _

end SkewRibbonRecognition.Comparison
