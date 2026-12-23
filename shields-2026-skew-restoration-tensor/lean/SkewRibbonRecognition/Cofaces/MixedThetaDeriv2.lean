-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedThetaDeriv2.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedThetaDeriv2.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedThetaDeriv2.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedOrientationE2
import SkewRibbonRecognition.Cofaces.MixedThetaDeriv

/-!
# The second-derivative terms of the mixed cutoff equation through the substitution

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`: the baseline series
`∂_{o₁} ∂_{o₀} T_n(H_R)` and the wave response `∂_o F_n(H_R)` of `mixed_respOrientation2_den` are
sums of coefficients of the substituted fine variations, the outside variations commuting with
the substitution.

* `partialField2_mixedThetaRecord`: `∂_{o₁} ∂_{o₀} T_n(H_R)` through the twist.
* `mixedRespDer_eq_twist`: `∂_o F_n(H_R)` through the twist.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints

variable {L : LandingData}

theorem partialField2_mixedThetaRecord (s t : ℕ) (hmix : L.μ.case.IsMixed)
    (hs : s ∈ lowGPositions L t) (hr : L.μ.period.toNat ≠ 0) {k : ℕ} (B₀ C₀ : Fin k → ℕ)
    (σ : Fin k) (β : ℕ) (hl : MixedWholeLists L (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)))
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det)
    (hBβ : ∀ b, (B₀ b : ℤ) - β < (L.μ.period.toNat : ℤ)) (o₀ o₁ : OutIn L) (n : ℕ) :
    partialField (inCoord L o₁) (partialField (inCoord L o₀)
        (mixedThetaRecord L s t L.μ.period.toNat B₀ C₀ σ β n))
      = ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff (n - m) (mixedTwistMap L s
          (partialField (inFine L o₁) (partialField (inFine L o₀)
            (PowerSeries.coeff m (mixedTheta (alphabet (fineH L t))
              L.μ.period.toNat (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ (β : ℤ)))))) := by
  rw [partialField_mixedThetaRecord s t hmix hs hr B₀ C₀ σ β hl hD hBβ o₀ n, map_sum]
  exact Finset.sum_congr rfl fun m _ => der_coeff_mixedTwistMap (L := L) s o₁ _ _

theorem mixedRespDer_eq_twist (s t : ℕ) (hmix : L.μ.case.IsMixed)
    (hs : s ∈ lowGPositions L t) (hr : L.μ.period.toNat ≠ 0) {k : ℕ} (B₀ C₀ : Fin k → ℕ)
    (σ : Fin k) (β' τ' c : ℕ)
    (hl : MixedWholeLists L (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)))
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det)
    (hBβ : ∀ b, (B₀ b : ℤ) - β' < (L.μ.period.toNat : ℤ)) (o : OutIn L) (n : ℤ)
    (hn : (c : ℤ) ≤ n + τ') :
    mixedRespDer L s t L.μ.period.toNat B₀ C₀ σ (partialField (inCoord L o)) β' τ' c n
      = ∑ m ∈ Finset.range ((n + τ').toNat - c + 1), PowerSeries.coeff ((n + τ').toNat - c - m)
          (mixedTwistMap L s (partialField (inFine L o)
            (PowerSeries.coeff m (mixedTheta (alphabet (fineH L t))
              L.μ.period.toNat (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ (β' : ℤ))))) := by
  unfold mixedRespDer
  rw [if_pos hn]
  have h := partialField_mixedThetaRecord s t hmix hs hr B₀ C₀ σ β' hl hD hBβ o ((n + τ').toNat - c)
  exact h

end SkewRibbonRecognition.Comparison
