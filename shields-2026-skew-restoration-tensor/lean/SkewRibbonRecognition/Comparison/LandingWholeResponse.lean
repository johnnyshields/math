-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingWholeResponse.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingWholeResponse.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingWholeResponse.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingWholeSubst
import SkewRibbonRecognition.Comparison.LandingWaves
import SkewRibbonRecognition.Comparison.Defs

/-!
# The whole response as the substituted grade-zero response

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `app:first-responses`, `ph:gradient`:
"Replacing `R_0` by `R(u)` in the whole rational compiler is exact through `M`."

At an ordinary landing with the returned phase `s` a low numerator position, the whole chart
`(landingBaseP, landingBaseG)` is the image of the fine chart `(fineNeutralP, fineBaseG)` under the
substitution `zHom`: coefficients through `wholeTwistMap` (the clock `R_0 ↦ R(u)`) and `u = z^r`.
Hence the whole response series are the substituted fine response series (`wholeF_eq_twist`):
`[u^n]` of the response of the whole chart is `∑_{m ≤ n} [u^{n-m}] ψ(F_m)`, `ψ = wholeTwistMap`.

* `zHom_fineNeutralP`, `zHom_fineBaseG`: the substituted fine numerator and denominator.
* `landingBaseAlphabet_eq_zHom`: the whole alphabet is the substituted fine alphabet.
* `wholeF_eq_twist`: the whole response through the substitution.
* `wholeF_one`: the first response of `landingF₁` as the substituted first grade.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial SkewGluing

variable (L : LandingData)

/-- The clock substitution `R_0 ↦ R(z^r)` on series in `z` over the fine field. -/
noncomputable def zHom (s r : ℕ) (hr : r ≠ 0) :
    PowerSeries (CoordField (FineCoords L)) →+* PowerSeries (CoordField (LandingCoords L)) :=
  uTwistHom ((PowerSeries.expand r hr).toRingHom.comp (wholeTwistMap L s))

theorem zHom_C_mul_X_pow (s r : ℕ) (hr : r ≠ 0) (a : CoordField (FineCoords L)) (k : ℕ) :
    zHom L s r hr (PowerSeries.C a * PowerSeries.X ^ k)
      = (PowerSeries.expand r hr) (wholeTwistMap L s a) * PowerSeries.X ^ k := by
  unfold zHom
  rw [map_mul, map_pow, uTwistHom_C, uTwistHom_X]
  rfl

theorem zHom_sum_C_mul_X_pow {ι : Type*} (s r : ℕ) (hr : r ≠ 0) (S : Finset ι)
    (a : ι → CoordField (FineCoords L)) (k : ι → ℕ) :
    zHom L s r hr (((∑ i ∈ S, Polynomial.C (a i) * Polynomial.X ^ k i :
        (CoordField (FineCoords L))[X]) : PowerSeries (CoordField (FineCoords L))))
      = ∑ i ∈ S, (PowerSeries.expand r hr) (wholeTwistMap L s (a i)) * PowerSeries.X ^ k i := by
  have : (((∑ i ∈ S, Polynomial.C (a i) * Polynomial.X ^ k i :
        (CoordField (FineCoords L))[X]) : PowerSeries (CoordField (FineCoords L))))
      = ∑ i ∈ S, PowerSeries.C (a i) * PowerSeries.X ^ k i := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  rw [this, map_sum]
  exact Finset.sum_congr rfl fun i _ => zHom_C_mul_X_pow L s r hr _ _

open Classical in
theorem expand_wholeTwistMap_coordElt (s r : ℕ) (hr : r ≠ 0) (c : FineCoords L) :
    (PowerSeries.expand r hr) (wholeTwistMap L s (coordElt c))
      = PowerSeries.C (coordElt (fineEmb L c)) +
        if c = clockCoord L s then (PowerSeries.expand r hr) (returnedTail L) else 0 := by
  rw [wholeTwistMap_coordElt, wholeCoord]
  split_ifs <;> simp [PowerSeries.expand_C]

theorem expand_returnedTail (r : ℕ) (hr : r ≠ 0) :
    (PowerSeries.expand r hr) (returnedTail L)
      = ∑ ℓ ∈ Finset.Icc 1 L.M, PowerSeries.C (landingR L ℓ) * PowerSeries.X ^ (ℓ * r) := by
  unfold returnedTail
  rw [map_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [map_mul, map_pow, PowerSeries.expand_C, PowerSeries.expand_X, ← pow_mul, mul_comm r ℓ]

theorem coe_sum_C_mul_X_pow {R : Type*} [CommRing R] {ι : Type*} (S : Finset ι) (a : ι → R)
    (k : ι → ℕ) :
    (((∑ i ∈ S, Polynomial.C (a i) * Polynomial.X ^ k i : R[X])) : PowerSeries R)
      = ∑ i ∈ S, PowerSeries.C (a i) * PowerSeries.X ^ k i := by
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

/-- **The substituted fine numerator is the whole numerator.** -/
theorem zHom_fineNeutralP (s : ℕ) (hmix : ¬ L.μ.case.IsMixed) (hs : s ∈ lowPPositions L)
    (hr : L.μ.period.toNat ≠ 0) :
    zHom L s L.μ.period.toNat hr ((fineNeutralP L : (CoordField (FineCoords L))[X]) :
        PowerSeries (CoordField (FineCoords L)))
      = ((landingBaseP L s : (CoordField (LandingCoords L))[X]) :
        PowerSeries (CoordField (LandingCoords L))) := by
  classical
  have hP : ((landingBaseP L s : (CoordField (LandingCoords L))[X]) :
        PowerSeries (CoordField (LandingCoords L)))
      = (∑ k ∈ lowPPositions L, PowerSeries.C (landingX L (.inr (.inr (.inl (.inl k))))) *
            PowerSeries.X ^ k +
          ∑ p : OutsideP L.μ.E L.μ.width, PowerSeries.C (landingX L (landingPC L p)) *
            PowerSeries.X ^ p.val.toNat) +
        ∑ j ∈ Finset.Icc 1 L.M, PowerSeries.C (landingR L j) *
          PowerSeries.X ^ (s + j * L.μ.period.toNat) := by
    rw [landingBaseP_eq_neutral L s hmix, Polynomial.coe_add]
    congr 1
    · unfold landingNeutralP
      rw [Polynomial.coe_add, coe_sum_C_mul_X_pow, coe_sum_C_mul_X_pow]
    · unfold returnedShift
      rw [coe_sum_C_mul_X_pow]
  rw [hP]
  unfold fineNeutralP
  rw [Polynomial.coe_add, map_add, zHom_sum_C_mul_X_pow, zHom_sum_C_mul_X_pow]
  have hlow : ∑ k ∈ lowPPositions L, (PowerSeries.expand L.μ.period.toNat hr)
        (wholeTwistMap L s (coordElt (Sum.inr (Sum.inr (Sum.inl k)) : FineCoords L)))
          * PowerSeries.X ^ k
      = ∑ k ∈ lowPPositions L, PowerSeries.C (landingX L (.inr (.inr (.inl (.inl k))))) *
            PowerSeries.X ^ k +
          ∑ j ∈ Finset.Icc 1 L.M, PowerSeries.C (landingR L j) *
            PowerSeries.X ^ (s + j * L.μ.period.toNat) := by
    simp only [expand_wholeTwistMap_coordElt, add_mul, Finset.sum_add_distrib]
    congr 1
    have hcl : ∀ k : ℕ, ((Sum.inr (Sum.inr (Sum.inl k)) : FineCoords L) = clockCoord L s) ↔ k = s := by
      intro k; simp [clockCoord]
    simp only [hcl, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' (lowPPositions L) s, if_pos hs, expand_returnedTail, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← pow_add, add_comm s, mul_comm]
  have hout : ∑ i : OutsideP L.μ.E L.μ.width, (PowerSeries.expand L.μ.period.toNat hr)
        (wholeTwistMap L s (coordElt (Sum.inl (Sum.inl i) : FineCoords L)))
          * PowerSeries.X ^ (i : ℤ).toNat
      = ∑ p : OutsideP L.μ.E L.μ.width, PowerSeries.C (landingX L (landingPC L p)) *
            PowerSeries.X ^ p.val.toNat := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [expand_wholeTwistMap_coordElt, if_neg (by simp [clockCoord]), add_zero]
    rfl
  rw [hlow, hout]
  ring

/-- **The substituted fine denominator is the whole denominator.** -/
theorem zHom_fineBaseG (s t : ℕ) (hmix : ¬ L.μ.case.IsMixed) (hr : L.μ.period.toNat ≠ 0) :
    zHom L s L.μ.period.toNat hr ((fineBaseG L t : (CoordField (FineCoords L))[X]) :
        PowerSeries (CoordField (FineCoords L)))
      = ((landingBaseG L s t : (CoordField (LandingCoords L))[X]) :
        PowerSeries (CoordField (LandingCoords L))) := by
  classical
  have hG : ((landingBaseG L s t : (CoordField (LandingCoords L))[X]) :
        PowerSeries (CoordField (LandingCoords L)))
      = PowerSeries.X ^ t +
          ∑ k ∈ lowGPositions L t, PowerSeries.C (landingX L (.inr (.inr (.inl (.inr k))))) *
            PowerSeries.X ^ k +
          ∑ g : OutsideG L.μ.E L.μ.width, PowerSeries.C (landingX L (landingGC L g)) *
            PowerSeries.X ^ g.val.toNat := by
    rw [landingBaseG_eq_base L s t hmix]
    unfold baseGPoly
    rw [Polynomial.coe_add, Polynomial.coe_add, coe_sum_C_mul_X_pow, coe_sum_C_mul_X_pow,
      Polynomial.coe_pow, Polynomial.coe_X]
  rw [hG]
  unfold fineBaseG
  rw [Polynomial.coe_add, Polynomial.coe_add, map_add, map_add, zHom_sum_C_mul_X_pow,
    zHom_sum_C_mul_X_pow, Polynomial.coe_pow, Polynomial.coe_X, map_pow]
  have hX : zHom L s L.μ.period.toNat hr PowerSeries.X = PowerSeries.X := uTwistHom_X _
  rw [hX]
  have hl : ∑ k ∈ lowGPositions L t, (PowerSeries.expand L.μ.period.toNat hr)
        (wholeTwistMap L s (coordElt (Sum.inr (Sum.inr (Sum.inr k)) : FineCoords L)))
          * PowerSeries.X ^ k
      = ∑ k ∈ lowGPositions L t, PowerSeries.C (landingX L (.inr (.inr (.inl (.inr k))))) *
            PowerSeries.X ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [expand_wholeTwistMap_coordElt, if_neg (by simp [clockCoord]), add_zero]
    rfl
  have ho : ∑ g : OutsideG L.μ.E L.μ.width, (PowerSeries.expand L.μ.period.toNat hr)
        (wholeTwistMap L s (coordElt (Sum.inl (Sum.inr g) : FineCoords L)))
          * PowerSeries.X ^ (g : ℤ).toNat
      = ∑ g : OutsideG L.μ.E L.μ.width, PowerSeries.C (landingX L (landingGC L g)) *
            PowerSeries.X ^ g.val.toNat := by
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [expand_wholeTwistMap_coordElt, if_neg (by simp [clockCoord]), add_zero]
    rfl
  rw [hl, ho]

theorem constantCoeff_fineBaseG_ne_zero (t : ℕ) :
    PowerSeries.constantCoeff ((fineBaseG L t : (CoordField (FineCoords L))[X]) :
      PowerSeries (CoordField (FineCoords L))) ≠ 0 := by
  rw [Polynomial.constantCoeff_coe]
  exact coeff_zero_fineBaseG_ne_zero L t

/-- **The whole alphabet is the substituted fine alphabet.** -/
theorem landingBaseAlphabet_eq_zHom (s t : ℕ) (hmix : ¬ L.μ.case.IsMixed)
    (hs : s ∈ lowPPositions L) (hr : L.μ.period.toNat ≠ 0) :
    landingBaseAlphabet L s t = alphabet (zHom L s L.μ.period.toNat hr (fineH L t)) := by
  rw [landingBaseAlphabet_eq]
  congr 1
  unfold fineH landingBaseGinv
  rw [map_mul, zHom_fineNeutralP L s hmix hs hr]
  congr 1
  have h1 : zHom L s L.μ.period.toNat hr
      (((fineBaseG L t : (CoordField (FineCoords L))[X]) :
        PowerSeries (CoordField (FineCoords L)))⁻¹)
      * ((landingBaseG L s t : (CoordField (LandingCoords L))[X]) :
        PowerSeries (CoordField (LandingCoords L))) = 1 := by
    rw [← zHom_fineBaseG L s t hmix hr, ← map_mul, PowerSeries.inv_mul_cancel _
      (constantCoeff_fineBaseG_ne_zero L t), map_one]
  have h0 : PowerSeries.constantCoeff ((landingBaseG L s t : (CoordField (LandingCoords L))[X]) :
      PowerSeries (CoordField (LandingCoords L))) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe]
    exact coeff_zero_landingBaseG_ne_zero (L := L) s t
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one h0]
  exact h1

section Response

variable {L} {k : ℕ}

theorem coeffZ_natCast {K : Type*} [CommRing K] (n : ℕ) (f : PowerSeries K) :
    coeffZ (n : ℤ) f = PowerSeries.coeff n f := by
  simp [coeffZ]

/-- **The dissections of the whole alphabet are the substituted dissections of the fine
alphabet.** -/
theorem respSeries_whole (s t : ℕ) (hmix : ¬ L.μ.case.IsMixed) (hs : s ∈ lowPPositions L)
    (hr : L.μ.period.toNat ≠ 0) (d : ℤ) (hd : d < (L.μ.period.toNat : ℤ)) :
    respSeries (landingBaseAlphabet L s t) L.μ.period.toNat d
      = uTwistHom (wholeTwistMap L s) (respSeries (alphabet (fineH L t)) L.μ.period.toNat d) := by
  rw [landingBaseAlphabet_eq_zHom L s t hmix hs hr]
  exact respSeries_twist (wholeTwistMap L s) L.μ.period.toNat hr (fineH L t) d hd

/-- The hypotheses on the native lists used to carry the responses through the substitution. -/
structure WholeLists (L : LandingData) (s : ℕ) {k : ℕ} (B₀ C₀ : Fin k → ℤ) : Prop where
  hB : ∀ b, B₀ b < (L.μ.period.toNat : ℤ)
  hB0 : ∀ b, 0 ≤ B₀ b
  hC : ∀ c, 0 ≤ C₀ c
  hC' : ∀ c, C₀ c < (L.μ.period.toNat : ℤ)
  hs : (s : ℤ) < (L.μ.period.toNat : ℤ)

/-- **The whole response of either kind is the substituted fine response.** -/
theorem kindF_whole (s t : ℕ) (hmix : ¬ L.μ.case.IsMixed) (hs : s ∈ lowPPositions L)
    (hr : L.μ.period.toNat ≠ 0) (δ : ℤ) (B₀ C₀ : Fin k → ℤ)
    (hl : WholeLists L s B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (κ : Bool) (i : ℤ) (hi : κ = false → 0 ≤ i - δ) :
    kindF κ (landingBaseAlphabet L s t) L.μ.period.toNat s δ B₀ C₀ i
      = uTwistHom (wholeTwistMap L s)
          (kindF κ (alphabet (fineH L t)) L.μ.period.toNat s δ B₀ C₀ i) := by
  have hresp : ∀ d : ℤ, d < (L.μ.period.toNat : ℤ) →
      respSeries (landingBaseAlphabet L s t) L.μ.period.toNat d
        = uTwistHom (wholeTwistMap L s) (respSeries (alphabet (fineH L t)) L.μ.period.toNat d) :=
    fun d hd => respSeries_whole s t hmix hs hr d hd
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

/-- **The whole response through the substitution `R_0 ↦ R(u)`.**  The coefficient `[u^n]` of the
response of the whole chart is `∑_{m ≤ n} [u^{n-m}] ψ(F_m)`, with `F_m` the fine response and
`ψ = wholeTwistMap` the substitution of the clock. -/
theorem wholeF_eq_twist (s t : ℕ) (hmix : ¬ L.μ.case.IsMixed) (hs : s ∈ lowPPositions L)
    (hr : L.μ.period.toNat ≠ 0) (δ : ℤ) (B₀ C₀ : Fin k → ℤ) (hl : WholeLists L s B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (κ : Bool) (i : ℤ) (hi : κ = false → 0 ≤ i - δ) (n : ℕ) :
    coeffZ (n : ℤ) (kindF κ (landingBaseAlphabet L s t) L.μ.period.toNat s δ B₀ C₀ i)
      = ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff (n - m) (wholeTwistMap L s
          (coeffZ (m : ℤ) (kindF κ (alphabet (fineH L t)) L.μ.period.toNat s δ B₀ C₀ i))) := by
  rw [kindF_whole s t hmix hs hr δ B₀ C₀ hl hD κ i hi, coeffZ_natCast, uTwistHom_apply,
    coeff_uTwist]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeffZ_natCast]

end Response

end SkewRibbonRecognition.Comparison
