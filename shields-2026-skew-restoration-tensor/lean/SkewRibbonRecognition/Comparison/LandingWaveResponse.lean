-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingWaveResponse.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingWaveResponse.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingWaveResponse.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingWaveTwist

/-!
# The response of the landing chart with its waves as the substituted fine response

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy` (native substitution
`R₀ ↦ R₀ + R₁u + R₂u²`, `x ↦ x + uα`): the alphabet of the actual chart of a landing, waves
included, is the substituted fine alphabet (`landingAlphabet_eq_zHomW`), so its response of either
kind is the `waveTwistMap` image of the fine response (`kindF_wave`), and its coefficient `[u^n]`
is `∑_{m ≤ n} [u^{n-m}] ψ(F_m)` (`waveF_eq_twist`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial SkewGluing

variable {L : LandingData} {k : ℕ}

/-- **The alphabet of the landing chart with waves is the substituted fine alphabet.** -/
theorem landingAlphabet_eq_zHomW (s t : ℕ) (hmix : ¬ L.μ.case.IsMixed)
    (hs : s ∈ lowPPositions L) (hr : L.μ.period.toNat ≠ 0) :
    landingAlphabet L s t = alphabet (zHomW L s L.μ.period.toNat hr (fineH L t)) := by
  unfold landingAlphabet
  rw [chartAlphabet_eq_alphabet]
  congr 1
  unfold fineH
  rw [map_mul, zHomW_fineNeutralP L s hmix hs hr]
  congr 1
  have h1 : zHomW L s L.μ.period.toNat hr
      (((fineBaseG L t : (CoordField (FineCoords L))[X]) :
        PowerSeries (CoordField (FineCoords L)))⁻¹)
      * ((landingG L s t : (CoordField (LandingCoords L))[X]) :
        PowerSeries (CoordField (LandingCoords L))) = 1 := by
    rw [← zHomW_fineBaseG L s t hmix hr, ← map_mul, PowerSeries.inv_mul_cancel _
      (constantCoeff_fineBaseG_ne_zero L t), map_one]
  have h0 : PowerSeries.constantCoeff ((landingG L s t : (CoordField (LandingCoords L))[X]) :
      PowerSeries (CoordField (LandingCoords L))) ≠ 0 := by
    intro h
    have := congrArg PowerSeries.constantCoeff h1
    rw [map_mul, h, mul_zero, map_one] at this
    exact zero_ne_one this
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one h0]
  exact h1

theorem respSeries_wave (s t : ℕ) (hmix : ¬ L.μ.case.IsMixed) (hs : s ∈ lowPPositions L)
    (hr : L.μ.period.toNat ≠ 0) (d : ℤ) (hd : d < (L.μ.period.toNat : ℤ)) :
    respSeries (landingAlphabet L s t) L.μ.period.toNat d
      = uTwistHom (waveTwistMap L s) (respSeries (alphabet (fineH L t)) L.μ.period.toNat d) := by
  rw [landingAlphabet_eq_zHomW s t hmix hs hr]
  exact respSeries_twist (waveTwistMap L s) L.μ.period.toNat hr (fineH L t) d hd

/-- **The response of either kind of the chart with waves is the substituted fine response.** -/
theorem kindF_wave (s t : ℕ) (hmix : ¬ L.μ.case.IsMixed) (hs : s ∈ lowPPositions L)
    (hr : L.μ.period.toNat ≠ 0) (δ : ℤ) (B₀ C₀ : Fin k → ℤ)
    (hl : WholeLists L s B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (κ : Bool) (i : ℤ) (hi : κ = false → 0 ≤ i - δ) :
    kindF κ (landingAlphabet L s t) L.μ.period.toNat s δ B₀ C₀ i
      = uTwistHom (waveTwistMap L s)
          (kindF κ (alphabet (fineH L t)) L.μ.period.toNat s δ B₀ C₀ i) := by
  have hresp : ∀ d : ℤ, d < (L.μ.period.toNat : ℤ) →
      respSeries (landingAlphabet L s t) L.μ.period.toNat d
        = uTwistHom (waveTwistMap L s) (respSeries (alphabet (fineH L t)) L.μ.period.toNat d) :=
    fun d hd => respSeries_wave s t hmix hs hr d hd
  have hBC : ∀ b c, B₀ b - C₀ c < (L.μ.period.toNat : ℤ) := fun b c => by
    have := hl.hB b; have := hl.hC c; omega
  have hsC : ∀ c, (s : ℤ) - C₀ c < (L.μ.period.toNat : ℤ) := fun c => by
    have := hl.hs; have := hl.hC c; omega
  cases κ
  · have hi' := hi rfl
    simp only [kindF, Bool.false_eq_true, ite_false]
    exact ordinaryFG_transport _ _ _ s δ B₀ C₀ hBC hsC hresp hD i
      (by have := hl.hs; omega) (fun b => by have := hl.hB b; omega)
  · simp only [kindF, ite_true]
    exact ordinaryFP_transport _ _ _ (uTwistHom_X _) s δ B₀ C₀ hBC hsC hresp hD i

/-- **The response of the chart with waves through the substitution.**  The coefficient `[u^n]` is
`∑_{m ≤ n} [u^{n-m}] ψ(F_m)`, with `F_m` the fine response and `ψ = waveTwistMap`. -/
theorem waveF_eq_twist (s t : ℕ) (hmix : ¬ L.μ.case.IsMixed) (hs : s ∈ lowPPositions L)
    (hr : L.μ.period.toNat ≠ 0) (δ : ℤ) (B₀ C₀ : Fin k → ℤ) (hl : WholeLists L s B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (κ : Bool) (i : ℤ) (hi : κ = false → 0 ≤ i - δ) (n : ℕ) :
    coeffZ (n : ℤ) (kindF κ (landingAlphabet L s t) L.μ.period.toNat s δ B₀ C₀ i)
      = ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff (n - m) (waveTwistMap L s
          (coeffZ (m : ℤ) (kindF κ (alphabet (fineH L t)) L.μ.period.toNat s δ B₀ C₀ i))) := by
  rw [kindF_wave s t hmix hs hr δ B₀ C₀ hl hD κ i hi, coeffZ_natCast, uTwistHom_apply,
    coeff_uTwist]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeffZ_natCast]

end SkewRibbonRecognition.Comparison
