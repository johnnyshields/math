-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingMixed5Whole.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingMixed5Whole.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingMixed5Whole.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingWholeFirst
import SkewRibbonRecognition.Comparison.LandingMixed4Gen
import SkewRibbonRecognition.Comparison.LandingMixed5Shift

/-!
# The whole mixed response as the substituted fine response

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:source-chart` (`ph:mixed-source-chart`)
and `app:first-responses`: "replacing `R_0` by `R(u)` in the whole rational compiler is exact
through `M`", at a mixed finer.

At a mixed landing the clock is the denominator coordinate `G'_s = -R_0` (the low denominator
coordinate at the returned phase `s`), and the whole denominator is the fine denominator with that
coordinate replaced by `G'_s - ∑_{ℓ ≥ 1} R_ℓ u^ℓ`, `u = z^r`.  So the whole chart is the image of
the fine chart under the substitution `mixedTwistMap`, the whole dissections are the twisted fine
dissections, and `[u^n]` of the whole mixed response is `∑_{m ≤ n} [u^{n-m}] ψ(F_m)`
(`mixedF_eq_twist`).

* `mixedTwistMap`, `der_coeff_mixedTwistMap`: the substitution and its commutation with the outside
  variations.
* `landingBaseAlphabet_eq_zHomG`, `respSeries_wholeG`: the whole alphabet and its dissections.
* `mixedF_eq_twist`: the whole mixed response through the substitution.
* `landingF₁_eq_mixedResp`: the first response of the actual chart as the first order of the whole
  mixed response.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial SkewGluing MvPolynomial

variable (L : LandingData)

/-- The fine coordinate `G'_s = -R_0`: the low denominator coordinate at the returned phase. -/
def clockG (s : ℕ) : FineCoords L := .inr (.inr (.inr s))

theorem fineEmb_clockG (s : ℕ) :
    fineEmb L (clockG L s) = .inr (.inr (.inl (.inr s))) := rfl

open Classical in
/-- The substitution on the fine coordinates at a mixed landing: every coordinate goes to its
image in the chart field, except the clock `G'_s`, which goes to `G'_s - ∑_{ℓ=1}^M R_ℓ u^ℓ`. -/
noncomputable def mixedCoord (s : ℕ) : FineCoords L → PowerSeries (CoordField (LandingCoords L)) :=
  fun c => PowerSeries.C (coordElt (fineEmb L c)) - if c = clockG L s then returnedTail L else 0

open Classical in
theorem constantCoeff_mixedCoord (s : ℕ) (c : FineCoords L) :
    PowerSeries.constantCoeff (mixedCoord L s c) = coordElt (fineEmb L c) := by
  unfold mixedCoord
  split_ifs
  · rw [map_sub, constantCoeff_returnedTail, sub_zero, PowerSeries.constantCoeff_C]
  · rw [map_sub, map_zero, sub_zero, PowerSeries.constantCoeff_C]

theorem constantCoeff_aeval_mixedCoord (s : ℕ) (p : MvPolynomial (FineCoords L) ℚ) :
    PowerSeries.constantCoeff (aeval (mixedCoord L s) p)
      = coordPolyMap (fineEmb L) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, coordPolyMap, AlgHom.comp_apply, rename_C]
    simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, hp, constantCoeff_mixedCoord]
    simp [coordPolyMap, coordElt]

theorem mixedCoord_unit (s : ℕ) :
    ∀ p ∈ nonZeroDivisors (MvPolynomial (FineCoords L) ℚ),
      IsUnit (aeval (mixedCoord L s) p) := by
  intro p hp
  rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero,
    constantCoeff_aeval_mixedCoord]
  intro h
  exact nonZeroDivisors.ne_zero hp
    ((coordPolyMap_injective (fineEmb L) (fineEmb_injective L)) (by rw [h, map_zero]))

/-- **The substitution `G'_s ↦ G'_s - ∑_{ℓ ≥ 1} R_ℓ u^ℓ` of the fine field into series over the
chart field.** -/
noncomputable def mixedTwistMap (s : ℕ) :
    CoordField (FineCoords L) →+* PowerSeries (CoordField (LandingCoords L)) :=
  wholeSubst (aeval (mixedCoord L s)) (mixedCoord_unit L s)

theorem mixedTwistMap_coordElt (s : ℕ) (c : FineCoords L) :
    mixedTwistMap L s (coordElt c) = mixedCoord L s c := by
  unfold mixedTwistMap coordElt
  rw [wholeSubst_algebraMap, MvPolynomial.aeval_X]

theorem inFine_ne_clockG (s : ℕ) (o : OutIn L) : inFine L o ≠ clockG L s := by
  cases o <;> simp [inFine, clockG]

theorem mixedCoord_inFine (s : ℕ) (o : OutIn L) :
    mixedCoord L s (inFine L o) = PowerSeries.C (outsideCoord (landingPC L) (landingGC L) o) := by
  classical
  rw [mixedCoord, if_neg (inFine_ne_clockG L s o), sub_zero, fineEmb_inFine, coordElt_inCoord]

theorem mixedTwistMap_inFine (s : ℕ) (o : OutIn L) :
    mixedTwistMap L s (coordElt (inFine L o))
      = PowerSeries.C (outsideCoord (landingPC L) (landingGC L) o) := by
  rw [mixedTwistMap_coordElt, mixedCoord_inFine]

/-- The outside variation of a substituted fine element is the substitution of the fine
variation, coefficientwise. -/
theorem der_coeff_mixedTwistMap (s : ℕ) (k : OutIn L) (x : CoordField (FineCoords L)) (q : ℕ) :
    partialField (inCoord L k) (PowerSeries.coeff q (mixedTwistMap L s x))
      = PowerSeries.coeff q (mixedTwistMap L s (partialField (inFine L k) x)) := by
  classical
  have hu0 := mixedCoord_unit L s
  have hglob : ∀ p : MvPolynomial (FineCoords L) ℚ, mixedTwistMap L s (algebraMap _ _ p)
      = MvPolynomial.aeval (mixedCoord L s) p := fun p => wholeSubst_algebraMap _ _ p
  letI : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  have hA : ∀ p : MvPolynomial (FineCoords L) ℚ, MvPolynomial.aeval (mixedCoord L s) p
      = mixedTwistMap L s (algebraMap _ _ p) := by
    intro p
    rw [hglob]
    simp only [MvPolynomial.aeval_def]
    exact congrArg (fun g => MvPolynomial.eval₂Hom g (mixedCoord L s) p) (RingHom.ext_rat _ _)
  have hu : ∀ p ∈ nonZeroDivisors (MvPolynomial (FineCoords L) ℚ),
      IsUnit (MvPolynomial.aeval (mixedCoord L s) p) := by
    intro p hp
    rw [hA, hglob]; exact hu0 p hp
  have e : mixedTwistMap L s = wholeSubst (MvPolynomial.aeval (mixedCoord L s)) hu :=
    IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (FineCoords L) ℚ))
      (RingHom.ext fun p => by
        show mixedTwistMap L s (algebraMap _ _ p)
          = wholeSubst (MvPolynomial.aeval (mixedCoord L s)) hu (algebraMap _ _ p)
        rw [wholeSubst_algebraMap, hA])
  set D := partialField (inCoord L k) with hDdef
  have hCD : ∀ a, serDer D (PowerSeries.C a) = PowerSeries.C (D a) := by
    intro a; ext n; rw [coeff_serDer, PowerSeries.coeff_C, PowerSeries.coeff_C]
    split_ifs <;> simp
  have hT : serDer D (returnedTail L) = 0 := by
    ext n
    rw [coeff_serDer, returnedTail, map_sum, map_sum, map_zero]
    refine Finset.sum_eq_zero fun ℓ _ => ?_
    rw [PowerSeries.coeff_C_mul_X_pow]
    split_ifs
    · rw [hDdef, show landingR L ℓ = landingX L (.inr (.inr (.inr ℓ))) from rfl,
        partialField_landingX, if_neg (by cases k <;> simp [inCoord, landingPC, landingGC])]
    · exact map_zero _
  have hf : ∀ c : FineCoords L, serDer D (mixedCoord L s c)
      = if c = inFine L k then 1 else 0 := by
    intro c
    rw [mixedCoord, map_sub, hCD, hDdef, partialField_coordElt]
    have hiff : inCoord L k = fineEmb L c ↔ c = inFine L k := by
      rw [← fineEmb_inFine, eq_comm]
      exact ⟨fun h => fineEmb_injective L h, fun h => h ▸ rfl⟩
    by_cases hc : c = inFine L k
    · have hnc : c ≠ clockG L s := hc ▸ inFine_ne_clockG L s k
      rw [if_pos (hiff.mpr hc), if_pos hc, if_neg hnc, map_zero, sub_zero, map_one]
    · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc, map_zero, zero_sub]
      split_ifs
      · rw [hT, neg_zero]
      · simp
  have := derivation_wholeSubst_single (mixedCoord L s) hu (serDer D) (inFine L k) hf x
  rw [← coeff_serDer, e, this]

/-- The clock substitution `G'_s ↦ G'_s - ∑ R_ℓ z^{ℓ r}` on series in `z` over the fine field. -/
noncomputable def zHomG (s r : ℕ) (hr : r ≠ 0) :
    PowerSeries (CoordField (FineCoords L)) →+* PowerSeries (CoordField (LandingCoords L)) :=
  uTwistHom ((PowerSeries.expand r hr).toRingHom.comp (mixedTwistMap L s))

theorem zHomG_C_mul_X_pow (s r : ℕ) (hr : r ≠ 0) (a : CoordField (FineCoords L)) (k : ℕ) :
    zHomG L s r hr (PowerSeries.C a * PowerSeries.X ^ k)
      = (PowerSeries.expand r hr) (mixedTwistMap L s a) * PowerSeries.X ^ k := by
  unfold zHomG
  rw [map_mul, map_pow, uTwistHom_C, uTwistHom_X]
  rfl

theorem zHomG_sum_C_mul_X_pow {ι : Type*} (s r : ℕ) (hr : r ≠ 0) (S : Finset ι)
    (a : ι → CoordField (FineCoords L)) (k : ι → ℕ) :
    zHomG L s r hr (((∑ i ∈ S, Polynomial.C (a i) * Polynomial.X ^ k i :
        (CoordField (FineCoords L))[X]) : PowerSeries (CoordField (FineCoords L))))
      = ∑ i ∈ S, (PowerSeries.expand r hr) (mixedTwistMap L s (a i)) * PowerSeries.X ^ k i := by
  rw [coe_sum_C_mul_X_pow, map_sum]
  exact Finset.sum_congr rfl fun i _ => zHomG_C_mul_X_pow L s r hr _ _

open Classical in
theorem expand_mixedTwistMap_coordElt (s r : ℕ) (hr : r ≠ 0) (c : FineCoords L) :
    (PowerSeries.expand r hr) (mixedTwistMap L s (coordElt c))
      = PowerSeries.C (coordElt (fineEmb L c)) -
        if c = clockG L s then (PowerSeries.expand r hr) (returnedTail L) else 0 := by
  rw [mixedTwistMap_coordElt, mixedCoord]
  split_ifs <;> simp [PowerSeries.expand_C]

/-- **The substituted fine numerator is the whole numerator.** -/
theorem zHomG_fineNeutralP (s : ℕ) (hr : L.μ.period.toNat ≠ 0) :
    zHomG L s L.μ.period.toNat hr ((fineNeutralP L : (CoordField (FineCoords L))[X]) :
        PowerSeries (CoordField (FineCoords L)))
      = ((landingNeutralP L : (CoordField (LandingCoords L))[X]) :
        PowerSeries (CoordField (LandingCoords L))) := by
  classical
  have hP : ((landingNeutralP L : (CoordField (LandingCoords L))[X]) :
        PowerSeries (CoordField (LandingCoords L)))
      = ∑ k ∈ lowPPositions L, PowerSeries.C (landingX L (.inr (.inr (.inl (.inl k))))) *
            PowerSeries.X ^ k +
          ∑ p : OutsideP L.μ.E L.μ.width, PowerSeries.C (landingX L (landingPC L p)) *
            PowerSeries.X ^ p.val.toNat := by
    unfold landingNeutralP
    rw [Polynomial.coe_add, coe_sum_C_mul_X_pow, coe_sum_C_mul_X_pow]
  rw [hP]
  unfold fineNeutralP
  rw [Polynomial.coe_add, map_add, zHomG_sum_C_mul_X_pow, zHomG_sum_C_mul_X_pow]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [expand_mixedTwistMap_coordElt, if_neg (by simp [clockG]), sub_zero]
    rfl
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [expand_mixedTwistMap_coordElt, if_neg (by simp [clockG]), sub_zero]
    rfl

/-- **The substituted fine denominator is the whole mixed denominator.** -/
theorem zHomG_fineBaseG (s t : ℕ) (hmix : L.μ.case.IsMixed) (hs : s ∈ lowGPositions L t)
    (hr : L.μ.period.toNat ≠ 0) :
    zHomG L s L.μ.period.toNat hr ((fineBaseG L t : (CoordField (FineCoords L))[X]) :
        PowerSeries (CoordField (FineCoords L)))
      = ((landingBaseG L s t : (CoordField (LandingCoords L))[X]) :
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
  rw [hG]
  unfold fineBaseG
  rw [Polynomial.coe_add, Polynomial.coe_add, map_add, map_add, zHomG_sum_C_mul_X_pow,
    zHomG_sum_C_mul_X_pow, Polynomial.coe_pow, Polynomial.coe_X, map_pow]
  have hX : zHomG L s L.μ.period.toNat hr PowerSeries.X = PowerSeries.X := uTwistHom_X _
  rw [hX]
  have hl : ∑ k ∈ lowGPositions L t, (PowerSeries.expand L.μ.period.toNat hr)
        (mixedTwistMap L s (coordElt (Sum.inr (Sum.inr (Sum.inr k)) : FineCoords L)))
          * PowerSeries.X ^ k
      = ∑ k ∈ lowGPositions L t, PowerSeries.C (landingX L (.inr (.inr (.inl (.inr k))))) *
            PowerSeries.X ^ k -
          ∑ j ∈ Finset.Icc 1 L.M, PowerSeries.C (landingR L j) *
            PowerSeries.X ^ (s + j * L.μ.period.toNat) := by
    simp only [expand_mixedTwistMap_coordElt, sub_mul, Finset.sum_sub_distrib]
    congr 1
    have hcl : ∀ k : ℕ, ((Sum.inr (Sum.inr (Sum.inr k)) : FineCoords L) = clockG L s) ↔ k = s := by
      intro k; simp [clockG]
    simp only [hcl, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' (lowGPositions L t) s, if_pos hs, expand_returnedTail, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← pow_add, add_comm s, mul_comm]
  have ho : ∑ g : OutsideG L.μ.E L.μ.width, (PowerSeries.expand L.μ.period.toNat hr)
        (mixedTwistMap L s (coordElt (Sum.inl (Sum.inr g) : FineCoords L)))
          * PowerSeries.X ^ (g : ℤ).toNat
      = ∑ g : OutsideG L.μ.E L.μ.width, PowerSeries.C (landingX L (landingGC L g)) *
            PowerSeries.X ^ g.val.toNat := by
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [expand_mixedTwistMap_coordElt, if_neg (by simp [clockG]), sub_zero]
    rfl
  rw [hl, ho]
  ring

/-- **The whole mixed alphabet is the substituted fine alphabet.** -/
theorem landingBaseAlphabet_eq_zHomG (s t : ℕ) (hmix : L.μ.case.IsMixed)
    (hs : s ∈ lowGPositions L t) (hr : L.μ.period.toNat ≠ 0) :
    landingBaseAlphabet L s t = alphabet (zHomG L s L.μ.period.toNat hr (fineH L t)) := by
  unfold landingBaseAlphabet
  rw [chartAlphabet_eq_alphabet, landingBaseP_mixed s hmix]
  congr 1
  unfold fineH
  rw [map_mul, zHomG_fineNeutralP L s hr]
  congr 1
  have h1 : zHomG L s L.μ.period.toNat hr
      (((fineBaseG L t : (CoordField (FineCoords L))[X]) :
        PowerSeries (CoordField (FineCoords L)))⁻¹)
      * ((landingBaseG L s t : (CoordField (LandingCoords L))[X]) :
        PowerSeries (CoordField (LandingCoords L))) = 1 := by
    rw [← zHomG_fineBaseG L s t hmix hs hr, ← map_mul, PowerSeries.inv_mul_cancel _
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

/-- **The dissections of the whole mixed alphabet are the substituted dissections of the fine
alphabet.** -/
theorem respSeries_wholeG (s t : ℕ) (hmix : L.μ.case.IsMixed) (hs : s ∈ lowGPositions L t)
    (hr : L.μ.period.toNat ≠ 0) (d : ℤ) (hd : d < (L.μ.period.toNat : ℤ)) :
    respSeries (landingBaseAlphabet L s t) L.μ.period.toNat d
      = uTwistHom (mixedTwistMap L s) (respSeries (alphabet (fineH L t)) L.μ.period.toNat d) := by
  rw [landingBaseAlphabet_eq_zHomG L s t hmix hs hr]
  exact respSeries_twist (mixedTwistMap L s) L.μ.period.toNat hr (fineH L t) d hd

section Transport

variable {K K' : Type*} [CommRing K] [CommRing K'] (θ : PowerSeries K →+* PowerSeries K')
  {r : ℕ} (h : ℤ → K) (h' : ℤ → K')

theorem mixedEll_transport (B₀ C₀ : Fin k → ℤ) (hBC : ∀ b c, B₀ b - C₀ c < r)
    (hresp : ∀ d : ℤ, d < (r : ℤ) → respSeries h' r d = θ (respSeries h r d))
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (σ b : Fin k) :
    mixedEll h' r B₀ C₀ σ b = θ (mixedEll h r B₀ C₀ σ b) := by
  unfold mixedEll
  rw [fixedBlock_transport θ h h' B₀ C₀ hBC hresp, ← map_nonsing_inv θ _ hD]
  rfl

theorem mixedTheta_transport (B₀ C₀ : Fin k → ℤ) (hBC : ∀ b c, B₀ b - C₀ c < r)
    (hresp : ∀ d : ℤ, d < (r : ℤ) → respSeries h' r d = θ (respSeries h r d))
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (σ : Fin k) (d : ℤ)
    (hB : ∀ b, B₀ b - d < r) :
    mixedTheta h' r B₀ C₀ σ d = θ (mixedTheta h r B₀ C₀ σ d) := by
  unfold mixedTheta
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mixedEll_transport θ h h' B₀ C₀ hBC hresp hD, hresp _ (hB b), map_mul]

theorem mixedKindFc_transport (B₀ C₀ : Fin k → ℤ) (hBC : ∀ b c, B₀ b - C₀ c < r)
    (hresp : ∀ d : ℤ, d < (r : ℤ) → respSeries h' r d = θ (respSeries h r d))
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (σ : Fin k) (δ i : ℤ) (κ : Bool)
    (hB : κ = false → ∀ b, B₀ b - (i - δ) < r) :
    Gen.mixedKindFc κ h' r B₀ C₀ σ δ i = θ (Gen.mixedKindFc κ h r B₀ C₀ σ δ i) := by
  classical
  cases κ
  · simp only [Gen.mixedKindFc, Bool.false_eq_true, ite_false, Gen.mixedFGc]
    rw [map_neg, mixedTheta_transport θ h h' B₀ C₀ hBC hresp hD σ _ (hB rfl)]
  · simp only [Gen.mixedKindFc, ite_true, Gen.mixedFPc]
    by_cases hb : ∃ b, B₀ b = i - δ
    · rw [dite_eq_left hb, dite_eq_left hb]
      exact mixedEll_transport θ h h' B₀ C₀ hBC hresp hD σ _
    · rw [dite_eq_right hb, dite_eq_right hb, map_zero]

end Transport

/-- The hypotheses on the native lists used to carry the mixed responses through the
substitution. -/
structure MixedWholeLists (L : LandingData) {k : ℕ} (B₀ C₀ : Fin k → ℤ) : Prop where
  hB : ∀ b, B₀ b < (L.μ.period.toNat : ℤ)
  hC : ∀ c, 0 ≤ C₀ c

/-- **The whole mixed response through the substitution `G'_s ↦ G'_s - ∑ R_ℓ u^ℓ`.**  The coefficient
`[u^n]` of the response of the whole chart is `∑_{m ≤ n} [u^{n-m}] ψ(F_m)`, with `F_m` the fine
response and `ψ = mixedTwistMap`. -/
theorem mixedF_eq_twist (s t : ℕ) (hmix : L.μ.case.IsMixed) (hs : s ∈ lowGPositions L t)
    (hr : L.μ.period.toNat ≠ 0) (δ : ℤ) (B₀ C₀ : Fin k → ℤ) (hl : MixedWholeLists L B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (σ : Fin k) (κ : Bool) (i : ℤ) (hi : κ = false → 0 ≤ i - δ) (n : ℕ) :
    coeffZ (n : ℤ) (mixedKindF κ (landingBaseAlphabet L s t) L.μ.period.toNat B₀ C₀ σ δ i)
      = ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff (n - m) (mixedTwistMap L s
          (coeffZ (m : ℤ) (mixedKindF κ (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀ σ δ i))) := by
  have hresp : ∀ d : ℤ, d < (L.μ.period.toNat : ℤ) →
      respSeries (landingBaseAlphabet L s t) L.μ.period.toNat d
        = uTwistHom (mixedTwistMap L s) (respSeries (alphabet (fineH L t)) L.μ.period.toNat d) :=
    fun d hd => respSeries_wholeG s t hmix hs hr d hd
  have hBC : ∀ b c, B₀ b - C₀ c < (L.μ.period.toNat : ℤ) := fun b c => by
    have := hl.hB b; have := hl.hC c; omega
  have key := mixedKindFc_transport (uTwistHom (mixedTwistMap L s)) (alphabet (fineH L t))
    (landingBaseAlphabet L s t) B₀ C₀ hBC hresp hD σ δ i κ
    (fun hκ b => by have := hl.hB b; have := hi hκ; omega)
  rw [← Gen.mixedKindFc_eq, ← Gen.mixedKindFc_eq, key, coeffZ_natCast, uTwistHom_apply, coeff_uTwist]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeffZ_natCast]

end Response

/-- **The first response of the actual chart is the first order of the whole mixed response.** -/
theorem landingF₁_eq_mixedResp {L : LandingData} (hmix : L.μ.case.IsMixed) (s t : ℕ)
    (σ : Fin (landingRows L).card) (o : OutIn L) :
    landingF₁ L s t σ o = coeffZ 1 (mixedKindF (inKind L o) (landingBaseAlphabet L s t)
      L.μ.period.toNat (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card) σ L.δ (inPos L o)) := by
  unfold landingF₁
  rw [if_pos hmix]
  rcases o with p | g
  · have hp := p.2
    simp only [availableRows, Finset.mem_filter, Finset.mem_Ioo] at hp
    have : ((inPos L (.inl p) : ℕ) : ℤ) = p.val := by
      simp only [inPos, Sum.elim_inl]; omega
    simp only [firstResponse, Sum.elim_inl, mixedKindF, inKind, ite_true, outsidePosP, this,
      coeffZ]
    simp
  · have hg := g.2
    simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo] at hg
    have : ((inPos L (.inr g) : ℕ) : ℤ) = g.val := by
      simp only [inPos, Sum.elim_inr]; omega
    simp only [firstResponse, Sum.elim_inr, mixedKindF, inKind, Bool.false_eq_true, ite_false,
      outsidePosG, this, coeffZ]
    simp

theorem constantCoeff_mixedTwistMap {L : LandingData} (s : ℕ) (x : CoordField (FineCoords L)) :
    PowerSeries.constantCoeff (mixedTwistMap L s x) = fineMap L x := by
  have : (PowerSeries.constantCoeff).comp (mixedTwistMap L s) = fineMap L :=
    IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (FineCoords L) ℚ))
      (RingHom.ext fun p => by
        show PowerSeries.constantCoeff (mixedTwistMap L s (algebraMap _ _ p))
          = fineMap L (algebraMap _ _ p)
        rw [show mixedTwistMap L s (algebraMap _ _ p) = MvPolynomial.aeval (mixedCoord L s) p by
          unfold mixedTwistMap; exact wholeSubst_algebraMap _ _ p, constantCoeff_aeval_mixedCoord]
        exact (coordMap_algebraMap (fineEmb L) (fineEmb_injective L) p).symm)
  exact congrArg (fun f => f x) this

end SkewRibbonRecognition.Comparison
