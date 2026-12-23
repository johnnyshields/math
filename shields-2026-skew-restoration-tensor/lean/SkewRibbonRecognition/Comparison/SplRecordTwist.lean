-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplRecordTwist.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplRecordTwist.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplRecordTwist.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplRowTerminal

/-!
# The row record `T_n(H_R)` through the substitution of the clock

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet`
(`T(u; H_R) = T(u; R(u))`): the coefficient `T_n(H_R) = [u^n] L_β` of the whole alphabet is
`∑_{m ≤ n} [u^{n-m}] ψ(T_m(ϑ))`, with `T_m(ϑ) = [u^m] L_β` of the fine alphabet and
`ψ = wholeTwistMap` (`landingRecord_eq_twist`).  The ordinary analog of
`mixedThetaRecord_eq_twist`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing

variable {L : LandingData}

/-- **`T_n(H_R)` is the substituted neutral row record.** -/
theorem landingRecord_eq_twist (s t : ℕ) (hmix : ¬ L.μ.case.IsMixed) (hs : s ∈ lowPPositions L)
    (hr : L.μ.period.toNat ≠ 0) {k : ℕ} (B₀ C₀ : Fin k → ℕ) (β : ℕ)
    (hl : WholeLists L s (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)))
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det) (n : ℕ) :
    landingRecord L s t L.μ.period.toNat B₀ C₀ β n
      = ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff (n - m) (wholeTwistMap L s
          (PowerSeries.coeff m (rowRecordAt (alphabet (fineH L t)) L.μ.period.toNat s
            (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) (β : ℤ)))) := by
  have hresp : ∀ d : ℤ, d < (L.μ.period.toNat : ℤ) →
      respSeries (landingBaseAlphabet L s t) L.μ.period.toNat d
        = uTwistHom (wholeTwistMap L s) (respSeries (alphabet (fineH L t)) L.μ.period.toNat d) :=
    fun d hd => respSeries_whole s t hmix hs hr d hd
  have hBC : ∀ b c, (B₀ b : ℤ) - C₀ c < (L.μ.period.toNat : ℤ) := fun b c => by
    have := hl.hB b; have := hl.hC c; omega
  have hsC : ∀ c, (s : ℤ) - C₀ c < (L.μ.period.toNat : ℤ) := fun c => by
    have := hl.hs; have := hl.hC c; omega
  unfold landingRecord
  rw [rowRecordAt_transport (uTwistHom (wholeTwistMap L s)) (alphabet (fineH L t))
    (landingBaseAlphabet L s t) (s : ℤ) (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) hBC hsC hresp
    hD (β : ℤ), uTwistHom_apply, coeff_uTwist]

end SkewRibbonRecognition.Comparison
