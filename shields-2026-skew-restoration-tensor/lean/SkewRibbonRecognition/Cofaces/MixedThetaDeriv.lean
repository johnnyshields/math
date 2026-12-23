-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedThetaDeriv.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedThetaDeriv.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedThetaDeriv.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedCutoff
import SkewRibbonRecognition.Cofaces.MixedTwistGraded

/-!
# The terms of the mixed cutoff equation through the substitution

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet` ("here each `T_m`
is evaluated after the whole returned substitution"): both the response `F_n(H_R)` and the
outside variation `∂_o T_n(H_R)` appearing in `mixed_cutoff_den_unwrapped` are sums of coefficients
of the substituted fine responses, and the outside variation commutes with the substitution.

* `mixedResp_eq_twist`: `F_n(H_R) = ∑_{m ≤ n+τ'} [u^{n+τ'-m}] ψ(T^{β'}_m)`.
* `partialField_mixedThetaRecord`: `∂_o T_n(H_R) = ∑_{m ≤ n} [u^{n-m}] ψ(∂_o T_m)`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints

variable {L : LandingData}

theorem mixedResp_eq_twist (s t : ℕ) (hmix : L.μ.case.IsMixed) (hs : s ∈ lowGPositions L t)
    (hr : L.μ.period.toNat ≠ 0) {k : ℕ} (B₀ C₀ : Fin k → ℕ) (σ : Fin k) (β' τ' : ℕ)
    (hl : MixedWholeLists L (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)))
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det)
    (hBβ : ∀ b, (B₀ b : ℤ) - β' < (L.μ.period.toNat : ℤ)) (n : ℤ) (hn : 0 ≤ n + τ') :
    mixedResp L s t L.μ.period.toNat B₀ C₀ σ β' τ' n
      = ∑ m ∈ Finset.range ((n + τ').toNat + 1), PowerSeries.coeff ((n + τ').toNat - m)
          (mixedTwistMap L s (PowerSeries.coeff m (mixedTheta (alphabet (fineH L t))
            L.μ.period.toNat (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ (β' : ℤ)))) := by
  have h := mixedThetaRecord_eq_twist s t hmix hs hr B₀ C₀ σ β' hl hD hBβ (n + τ').toNat
  unfold mixedResp
  rw [if_pos hn]
  exact h

theorem partialField_mixedThetaRecord (s t : ℕ) (hmix : L.μ.case.IsMixed)
    (hs : s ∈ lowGPositions L t) (hr : L.μ.period.toNat ≠ 0) {k : ℕ} (B₀ C₀ : Fin k → ℕ)
    (σ : Fin k) (β : ℕ) (hl : MixedWholeLists L (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)))
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det)
    (hBβ : ∀ b, (B₀ b : ℤ) - β < (L.μ.period.toNat : ℤ)) (o : OutIn L) (n : ℕ) :
    partialField (inCoord L o) (mixedThetaRecord L s t L.μ.period.toNat B₀ C₀ σ β n)
      = ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff (n - m) (mixedTwistMap L s
          (partialField (inFine L o) (PowerSeries.coeff m (mixedTheta (alphabet (fineH L t))
            L.μ.period.toNat (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ (β : ℤ))))) := by
  rw [mixedThetaRecord_eq_twist s t hmix hs hr B₀ C₀ σ β hl hD hBβ n, map_sum]
  exact Finset.sum_congr rfl fun m _ => der_coeff_mixedTwistMap (L := L) s o _ _

end SkewRibbonRecognition.Comparison
