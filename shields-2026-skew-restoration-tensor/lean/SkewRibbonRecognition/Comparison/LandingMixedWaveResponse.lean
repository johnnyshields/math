-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingMixedWaveResponse.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingMixedWaveResponse.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingMixedWaveResponse.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingMixedWaveTwist
import SkewRibbonRecognition.Comparison.LandingWaveResponse

/-!
# The mixed chart with its waves is the substituted fine chart

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation` (native substitution
`ϑ ↦ ϑ + R₁u + R₂u²`, `x ↦ x + uα`), at a mixed landing: the numerator and denominator of the actual
chart with its waves are the `mixedWaveTwistMap` images of the fine ones, so the alphabet is the
substituted fine alphabet and `[u^n]` of the mixed response is `∑_{m ≤ n} [u^{n-m}] ψ_w(F_m)`.

* `zHomMW_fineNeutralP`, `zHomMW_fineBaseG`, `landingAlphabet_eq_zHomMW`.
* `mixedF_wave_eq_twist`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open MvPolynomial Polynomial SkewGluing

variable {L : LandingData}

/-- The substitution `u = z^r` composed with the mixed wave twist, on series in `z`. -/
noncomputable def zHomMW (L : LandingData) (s r : ℕ) (hr : r ≠ 0) :
    PowerSeries (CoordField (FineCoords L)) →+* PowerSeries (CoordField (LandingCoords L)) :=
  uTwistHom ((PowerSeries.expand r hr).toRingHom.comp (mixedWaveTwistMap L s))

theorem zHomMW_C_mul_X_pow (s r : ℕ) (hr : r ≠ 0) (a : CoordField (FineCoords L)) (k : ℕ) :
    zHomMW L s r hr (PowerSeries.C a * PowerSeries.X ^ k)
      = (PowerSeries.expand r hr) (mixedWaveTwistMap L s a) * PowerSeries.X ^ k := by
  unfold zHomMW
  rw [map_mul, map_pow, uTwistHom_C, uTwistHom_X]
  rfl

theorem zHomMW_sum_C_mul_X_pow {ι : Type*} (s r : ℕ) (hr : r ≠ 0) (S : Finset ι)
    (a : ι → CoordField (FineCoords L)) (k : ι → ℕ) :
    zHomMW L s r hr (((∑ i ∈ S, Polynomial.C (a i) * Polynomial.X ^ k i :
        (CoordField (FineCoords L))[X]) : PowerSeries (CoordField (FineCoords L))))
      = ∑ i ∈ S, (PowerSeries.expand r hr) (mixedWaveTwistMap L s (a i))
          * PowerSeries.X ^ k i := by
  rw [coe_sum_C_mul_X_pow, map_sum]
  exact Finset.sum_congr rfl fun i _ => zHomMW_C_mul_X_pow s r hr _ _

open Classical in
theorem expand_mixedWaveTwistMap_coordElt (s r : ℕ) (hr : r ≠ 0) (c : FineCoords L) :
    (PowerSeries.expand r hr) (mixedWaveTwistMap L s (coordElt c))
      = PowerSeries.C (coordElt (fineEmb L c)) -
        (if c = clockG L s then (PowerSeries.expand r hr) (returnedTail L) else 0) +
        Sum.elim (fun o => (PowerSeries.expand r hr) (waveTail L o)) (fun _ => 0) c := by
  rw [mixedWaveTwistMap_coordElt, mixedWaveCoord, mixedCoord, map_add, map_sub]
  split_ifs <;> rcases c with o | c <;> simp [PowerSeries.expand_C]

/-- **The substituted fine numerator is the numerator of the mixed chart with its waves.** -/
theorem zHomMW_fineNeutralP (s : ℕ) (hmix : L.μ.case.IsMixed) (hr : L.μ.period.toNat ≠ 0) :
    zHomMW L s L.μ.period.toNat hr ((fineNeutralP L : (CoordField (FineCoords L))[X]) :
        PowerSeries (CoordField (FineCoords L)))
      = ((landingP L s : (CoordField (LandingCoords L))[X]) :
        PowerSeries (CoordField (LandingCoords L))) := by
  classical
  have hP : ((landingBaseP L s : (CoordField (LandingCoords L))[X]) :
        PowerSeries (CoordField (LandingCoords L)))
      = ∑ k ∈ lowPPositions L, PowerSeries.C (landingX L (.inr (.inr (.inl (.inl k))))) *
            PowerSeries.X ^ k +
          ∑ p : OutsideP L.μ.E L.μ.width, PowerSeries.C (landingX L (landingPC L p)) *
            PowerSeries.X ^ p.val.toNat := by
    rw [landingBaseP_mixed s hmix]
    unfold landingNeutralP
    rw [Polynomial.coe_add, coe_sum_C_mul_X_pow, coe_sum_C_mul_X_pow]
  have hW := coe_landingWaves L (outsidePosP L.μ.E L.μ.width) (Sum.inl :
    OutsideP L.μ.E L.μ.width → OutsideP L.μ.E L.μ.width ⊕ OutsideG L.μ.E L.μ.width)
  unfold landingP
  rw [Polynomial.coe_add, hP, hW]
  unfold fineNeutralP
  rw [Polynomial.coe_add, map_add, zHomMW_sum_C_mul_X_pow, zHomMW_sum_C_mul_X_pow]
  have hlow : ∑ k ∈ lowPPositions L, (PowerSeries.expand L.μ.period.toNat hr)
        (mixedWaveTwistMap L s (coordElt (Sum.inr (Sum.inr (Sum.inl k)) : FineCoords L)))
          * PowerSeries.X ^ k
      = ∑ k ∈ lowPPositions L, PowerSeries.C (landingX L (.inr (.inr (.inl (.inl k))))) *
            PowerSeries.X ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [expand_mixedWaveTwistMap_coordElt, if_neg (by simp [clockG])]
    simp only [Sum.elim_inr, sub_zero, add_zero]
    rfl
  have hout : ∑ i : OutsideP L.μ.E L.μ.width, (PowerSeries.expand L.μ.period.toNat hr)
        (mixedWaveTwistMap L s (coordElt (Sum.inl (Sum.inl i) : FineCoords L)))
          * PowerSeries.X ^ (i : ℤ).toNat
      = ∑ p : OutsideP L.μ.E L.μ.width, PowerSeries.C (landingX L (landingPC L p)) *
            PowerSeries.X ^ p.val.toNat +
        ∑ o : OutsideP L.μ.E L.μ.width, (PowerSeries.expand L.μ.period.toNat hr)
          (waveTail L (Sum.inl o)) * PowerSeries.X ^ (outsidePosP L.μ.E L.μ.width o).toNat := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [expand_mixedWaveTwistMap_coordElt, if_neg (by simp [clockG])]
    simp only [Sum.elim_inl, sub_zero, add_mul]
    rfl
  rw [hlow, hout]
  ring

/-- **The substituted fine denominator is the denominator of the mixed chart with its waves.** -/
theorem zHomMW_fineBaseG (s t : ℕ) (hmix : L.μ.case.IsMixed) (hs : s ∈ lowGPositions L t)
    (hr : L.μ.period.toNat ≠ 0) :
    zHomMW L s L.μ.period.toNat hr ((fineBaseG L t : (CoordField (FineCoords L))[X]) :
        PowerSeries (CoordField (FineCoords L)))
      = ((landingG L s t : (CoordField (LandingCoords L))[X]) :
        PowerSeries (CoordField (LandingCoords L))) := by
  classical
  have hG : ((landingBaseG L s t : (CoordField (LandingCoords L))[X]) :
        PowerSeries (CoordField (LandingCoords L)))
      = (PowerSeries.X ^ t +
          ∑ k ∈ lowGPositions L t, PowerSeries.C (landingX L (.inr (.inr (.inl (.inr k))))) *
            PowerSeries.X ^ k +
          ∑ g : OutsideG L.μ.E L.μ.width, PowerSeries.C (landingX L (landingGC L g)) *
            PowerSeries.X ^ g.val.toNat) -
        ∑ j ∈ Finset.Icc 1 L.M, PowerSeries.C (landingR L j) *
          PowerSeries.X ^ (s + j * L.μ.period.toNat) := by
    rw [landingBaseG_mixed s t hmix]
    unfold baseGPoly
    rw [Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_add, coe_sum_C_mul_X_pow,
      coe_sum_C_mul_X_pow, Polynomial.coe_pow, Polynomial.coe_X]
    unfold returnedShift
    rw [coe_sum_C_mul_X_pow]
  have hW := coe_landingWaves L (outsidePosG L.μ.E L.μ.width) (Sum.inr :
    OutsideG L.μ.E L.μ.width → OutsideP L.μ.E L.μ.width ⊕ OutsideG L.μ.E L.μ.width)
  unfold landingG
  rw [Polynomial.coe_add, hG, hW]
  unfold fineBaseG
  rw [Polynomial.coe_add, Polynomial.coe_add, map_add, map_add, zHomMW_sum_C_mul_X_pow,
    zHomMW_sum_C_mul_X_pow, Polynomial.coe_pow, Polynomial.coe_X, map_pow]
  have hX : zHomMW L s L.μ.period.toNat hr PowerSeries.X = PowerSeries.X := uTwistHom_X _
  rw [hX]
  have hl : ∑ k ∈ lowGPositions L t, (PowerSeries.expand L.μ.period.toNat hr)
        (mixedWaveTwistMap L s (coordElt (Sum.inr (Sum.inr (Sum.inr k)) : FineCoords L)))
          * PowerSeries.X ^ k
      = ∑ k ∈ lowGPositions L t, PowerSeries.C (landingX L (.inr (.inr (.inl (.inr k))))) *
            PowerSeries.X ^ k -
          ∑ j ∈ Finset.Icc 1 L.M, PowerSeries.C (landingR L j) *
            PowerSeries.X ^ (s + j * L.μ.period.toNat) := by
    simp only [expand_mixedWaveTwistMap_coordElt, Sum.elim_inr, add_zero, sub_mul, add_mul,
      Finset.sum_sub_distrib]
    congr 1
    have hcl : ∀ k : ℕ, ((Sum.inr (Sum.inr (Sum.inr k)) : FineCoords L) = clockG L s) ↔ k = s := by
      intro k; simp [clockG]
    simp only [hcl, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' (lowGPositions L t) s, if_pos hs, expand_returnedTail, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← pow_add, add_comm s, mul_comm]
  have ho : ∑ g : OutsideG L.μ.E L.μ.width, (PowerSeries.expand L.μ.period.toNat hr)
        (mixedWaveTwistMap L s (coordElt (Sum.inl (Sum.inr g) : FineCoords L)))
          * PowerSeries.X ^ (g : ℤ).toNat
      = ∑ g : OutsideG L.μ.E L.μ.width, PowerSeries.C (landingX L (landingGC L g)) *
            PowerSeries.X ^ g.val.toNat +
        ∑ o : OutsideG L.μ.E L.μ.width, (PowerSeries.expand L.μ.period.toNat hr)
          (waveTail L (Sum.inr o)) * PowerSeries.X ^ (outsidePosG L.μ.E L.μ.width o).toNat := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [expand_mixedWaveTwistMap_coordElt, if_neg (by simp [clockG])]
    simp only [Sum.elim_inl, sub_zero, add_mul]
    rfl
  rw [hl, ho]
  ring

/-- **The alphabet of the mixed chart with waves is the substituted fine alphabet.** -/
theorem landingAlphabet_eq_zHomMW (s t : ℕ) (hmix : L.μ.case.IsMixed)
    (hs : s ∈ lowGPositions L t) (hr : L.μ.period.toNat ≠ 0) :
    landingAlphabet L s t = alphabet (zHomMW L s L.μ.period.toNat hr (fineH L t)) := by
  unfold landingAlphabet
  rw [chartAlphabet_eq_alphabet]
  congr 1
  unfold fineH
  rw [map_mul, zHomMW_fineNeutralP s hmix hr]
  congr 1
  have h1 : zHomMW L s L.μ.period.toNat hr
      (((fineBaseG L t : (CoordField (FineCoords L))[X]) :
        PowerSeries (CoordField (FineCoords L)))⁻¹)
      * ((landingG L s t : (CoordField (LandingCoords L))[X]) :
        PowerSeries (CoordField (LandingCoords L))) = 1 := by
    rw [← zHomMW_fineBaseG s t hmix hs hr, ← map_mul, PowerSeries.inv_mul_cancel _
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

theorem respSeries_mixedWave (s t : ℕ) (hmix : L.μ.case.IsMixed) (hs : s ∈ lowGPositions L t)
    (hr : L.μ.period.toNat ≠ 0) (d : ℤ) (hd : d < (L.μ.period.toNat : ℤ)) :
    respSeries (landingAlphabet L s t) L.μ.period.toNat d
      = uTwistHom (mixedWaveTwistMap L s)
          (respSeries (alphabet (fineH L t)) L.μ.period.toNat d) := by
  rw [landingAlphabet_eq_zHomMW s t hmix hs hr]
  exact respSeries_twist (mixedWaveTwistMap L s) L.μ.period.toNat hr (fineH L t) d hd

section Response

variable {k : ℕ}

/-- **The whole mixed response with waves through the substitution.**  `[u^n]` of the response of
the chart with its waves is `∑_{m ≤ n} [u^{n-m}] ψ_w(F_m)`, `F_m` the fine response. -/
theorem mixedF_wave_eq_twist (s t : ℕ) (hmix : L.μ.case.IsMixed) (hs : s ∈ lowGPositions L t)
    (hr : L.μ.period.toNat ≠ 0) (δ : ℤ) (B₀ C₀ : Fin k → ℤ) (hl : MixedWholeLists L B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (σ : Fin k) (κ : Bool) (i : ℤ) (hi : κ = false → 0 ≤ i - δ) (n : ℕ) :
    coeffZ (n : ℤ) (mixedKindF κ (landingAlphabet L s t) L.μ.period.toNat B₀ C₀ σ δ i)
      = ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff (n - m) (mixedWaveTwistMap L s
          (coeffZ (m : ℤ) (mixedKindF κ (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀ σ δ i))) := by
  have hresp : ∀ d : ℤ, d < (L.μ.period.toNat : ℤ) →
      respSeries (landingAlphabet L s t) L.μ.period.toNat d
        = uTwistHom (mixedWaveTwistMap L s)
            (respSeries (alphabet (fineH L t)) L.μ.period.toNat d) :=
    fun d hd => respSeries_mixedWave s t hmix hs hr d hd
  have hBC : ∀ b c, B₀ b - C₀ c < (L.μ.period.toNat : ℤ) := fun b c => by
    have := hl.hB b; have := hl.hC c; omega
  have key := mixedKindFc_transport (uTwistHom (mixedWaveTwistMap L s)) (alphabet (fineH L t))
    (landingAlphabet L s t) B₀ C₀ hBC hresp hD σ δ i κ
    (fun hκ b => by have := hl.hB b; have := hi hκ; omega)
  rw [← Gen.mixedKindFc_eq, ← Gen.mixedKindFc_eq, key, coeffZ_natCast, uTwistHom_apply, coeff_uTwist]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeffZ_natCast]

end Response

end SkewRibbonRecognition.Comparison
