-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedThetaTwist.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedThetaTwist.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedThetaTwist.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedBaselineJ
import SkewRibbonRecognition.Comparison.LandingMixed5Whole
import SkewRibbonRecognition.Comparison.LandingWaves

/-!
# The returned response `T_m(H_R)` through the substitution of the clock

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet`
("`T(u;H_R) = T(u;R(u))`: substitution in the entire rational solve before coefficient
extraction, the clock, every dependent raw coordinate and every inverse entry move"): the
coefficient `T_n(H_R) = [u^n] Θ_β` of the whole alphabet is `∑_{m ≤ n} [u^{n-m}] ψ(T_m(ϑ))`,
`T_m(ϑ) = [u^m] Θ_β` of the fine alphabet and `ψ = mixedTwistMap` the substitution
`G'_s ↦ G'_s - ∑ R_ℓ u^ℓ`.

* `mixedThetaRecord_eq_twist`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints

variable {L : LandingData}

/-- **`T_n(H_R)` is the substituted neutral response.** -/
theorem mixedThetaRecord_eq_twist (s t : ℕ) (hmix : L.μ.case.IsMixed)
    (hs : s ∈ lowGPositions L t) (hr : L.μ.period.toNat ≠ 0) {k : ℕ} (B₀ C₀ : Fin k → ℕ)
    (σ : Fin k) (β : ℕ)
    (hl : MixedWholeLists L (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)))
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det)
    (hBβ : ∀ b, (B₀ b : ℤ) - β < (L.μ.period.toNat : ℤ)) (n : ℕ) :
    mixedThetaRecord L s t L.μ.period.toNat B₀ C₀ σ β n
      = ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff (n - m) (mixedTwistMap L s
          (PowerSeries.coeff m (mixedTheta (alphabet (fineH L t)) L.μ.period.toNat
            (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ (β : ℤ)))) := by
  have hresp : ∀ d : ℤ, d < (L.μ.period.toNat : ℤ) →
      respSeries (landingBaseAlphabet L s t) L.μ.period.toNat d
        = uTwistHom (mixedTwistMap L s) (respSeries (alphabet (fineH L t)) L.μ.period.toNat d) :=
    fun d hd => respSeries_wholeG s t hmix hs hr d hd
  have hBC : ∀ b c, (B₀ b : ℤ) - C₀ c < (L.μ.period.toNat : ℤ) := fun b c => by
    have := hl.hB b; have := hl.hC c; omega
  have key := mixedTheta_transport (uTwistHom (mixedTwistMap L s)) (alphabet (fineH L t))
    (landingBaseAlphabet L s t) (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) hBC hresp hD σ
    (β : ℤ) hBβ
  have e : alphabet (wholeH L s t) = landingBaseAlphabet L s t :=
    (landingBaseAlphabet_eq L s t).symm
  unfold mixedThetaRecord
  rw [e, key, uTwistHom_apply, coeff_uTwist]

end SkewRibbonRecognition.Comparison
