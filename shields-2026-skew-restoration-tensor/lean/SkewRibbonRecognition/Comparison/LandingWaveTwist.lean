-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingWaveTwist.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingWaveTwist.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingWaveTwist.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingWholeResponse

/-!
# The substitution of the waves and the clock on the fine field

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy` ("in native series
this is the simultaneous substitution `R₀ ↦ R₀ + R₁u + R₂u²`, `x ↦ x + uα`"): the substitution
`waveTwistMap L s` of the fine field into series over the chart field sends every fine coordinate
to its image, the clock `R₀ = P'_s` to `R_0 + ∑ R_ℓ u^ℓ`, and an outside coordinate `x_o` to
`x_o + ∑_{1 ≤ a < M} w_{a,o} u^{M-a}`.  Composed with `u = z^r` it carries the fine chart to the
actual chart of the landing with its waves.

* `waveTwistMap`: the substitution.
* `zHomW_fineNeutralP`, `zHomW_fineBaseG`: the substituted fine numerator and denominator are the
  numerator and denominator `landingP`, `landingG` of the landing chart with its waves.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open MvPolynomial Polynomial SkewGluing

variable (L : LandingData)

/-- The wave tail `∑_{1 ≤ a < M} w_{a,o} u^{M-a}` of an outside coordinate. -/
noncomputable def waveTail (o : OutsideP L.μ.E L.μ.width ⊕ OutsideG L.μ.E L.μ.width) :
    PowerSeries (CoordField (LandingCoords L)) :=
  ∑ a : Fin L.M, if 1 ≤ a.val then
    PowerSeries.C (landingX L (.inr (.inl (a, o)))) * PowerSeries.X ^ (L.M - a.val) else 0

theorem constantCoeff_waveTail (o : OutsideP L.μ.E L.μ.width ⊕ OutsideG L.μ.E L.μ.width) :
    PowerSeries.constantCoeff (waveTail L o) = 0 := by
  unfold waveTail
  rw [map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  split_ifs
  · have := a.isLt
    rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), mul_zero]
  · simp

/-- The substitution on the fine coordinates: the clock and the outside coordinates move. -/
noncomputable def waveCoord (s : ℕ) : FineCoords L → PowerSeries (CoordField (LandingCoords L)) :=
  fun c => wholeCoord L s c +
    Sum.elim (fun o => waveTail L o) (fun _ => 0) c

theorem constantCoeff_waveCoord (s : ℕ) (c : FineCoords L) :
    PowerSeries.constantCoeff (waveCoord L s c) = coordElt (fineEmb L c) := by
  unfold waveCoord
  rw [map_add, constantCoeff_wholeCoord]
  rcases c with o | c
  · simp [constantCoeff_waveTail]
  · simp

theorem constantCoeff_aeval_waveCoord (s : ℕ) (p : MvPolynomial (FineCoords L) ℚ) :
    PowerSeries.constantCoeff (aeval (waveCoord L s) p) = coordPolyMap (fineEmb L) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, coordPolyMap, AlgHom.comp_apply, rename_C]
    simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, hp, constantCoeff_waveCoord]
    simp [coordPolyMap, coordElt]

theorem waveCoord_unit (s : ℕ) :
    ∀ p ∈ nonZeroDivisors (MvPolynomial (FineCoords L) ℚ), IsUnit (aeval (waveCoord L s) p) := by
  intro p hp
  rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero,
    constantCoeff_aeval_waveCoord]
  intro h
  exact nonZeroDivisors.ne_zero hp
    ((coordPolyMap_injective (fineEmb L) (fineEmb_injective L)) (by rw [h, map_zero]))

/-- **The substitution of the clock and the waves on the fine field.** -/
noncomputable def waveTwistMap (s : ℕ) :
    CoordField (FineCoords L) →+* PowerSeries (CoordField (LandingCoords L)) :=
  wholeSubst (aeval (waveCoord L s)) (waveCoord_unit L s)

theorem waveTwistMap_coordElt (s : ℕ) (c : FineCoords L) :
    waveTwistMap L s (coordElt c) = waveCoord L s c := by
  unfold waveTwistMap coordElt
  rw [wholeSubst_algebraMap, MvPolynomial.aeval_X]

/-- The substitution `u = z^r` composed with the wave twist, on series in `z`. -/
noncomputable def zHomW (s r : ℕ) (hr : r ≠ 0) :
    PowerSeries (CoordField (FineCoords L)) →+* PowerSeries (CoordField (LandingCoords L)) :=
  uTwistHom ((PowerSeries.expand r hr).toRingHom.comp (waveTwistMap L s))

theorem zHomW_C_mul_X_pow (s r : ℕ) (hr : r ≠ 0) (a : CoordField (FineCoords L)) (k : ℕ) :
    zHomW L s r hr (PowerSeries.C a * PowerSeries.X ^ k)
      = (PowerSeries.expand r hr) (waveTwistMap L s a) * PowerSeries.X ^ k := by
  unfold zHomW
  rw [map_mul, map_pow, uTwistHom_C, uTwistHom_X]
  rfl

theorem zHomW_sum_C_mul_X_pow {ι : Type*} (s r : ℕ) (hr : r ≠ 0) (S : Finset ι)
    (a : ι → CoordField (FineCoords L)) (k : ι → ℕ) :
    zHomW L s r hr (((∑ i ∈ S, Polynomial.C (a i) * Polynomial.X ^ k i :
        (CoordField (FineCoords L))[X]) : PowerSeries (CoordField (FineCoords L))))
      = ∑ i ∈ S, (PowerSeries.expand r hr) (waveTwistMap L s (a i)) * PowerSeries.X ^ k i := by
  have : (((∑ i ∈ S, Polynomial.C (a i) * Polynomial.X ^ k i :
        (CoordField (FineCoords L))[X]) : PowerSeries (CoordField (FineCoords L))))
      = ∑ i ∈ S, PowerSeries.C (a i) * PowerSeries.X ^ k i := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  rw [this, map_sum]
  exact Finset.sum_congr rfl fun i _ => zHomW_C_mul_X_pow L s r hr _ _


theorem expand_waveTail (r : ℕ) (hr : r ≠ 0)
    (o : OutsideP L.μ.E L.μ.width ⊕ OutsideG L.μ.E L.μ.width) :
    (PowerSeries.expand r hr) (waveTail L o)
      = ∑ a : Fin L.M, if 1 ≤ a.val then
          PowerSeries.C (landingX L (.inr (.inl (a, o)))) * PowerSeries.X ^ ((L.M - a.val) * r)
        else 0 := by
  unfold waveTail
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · rw [map_mul, map_pow, PowerSeries.expand_C, PowerSeries.expand_X, ← pow_mul, mul_comm r]
  · simp

open Classical in
theorem expand_waveTwistMap_coordElt (s r : ℕ) (hr : r ≠ 0) (c : FineCoords L) :
    (PowerSeries.expand r hr) (waveTwistMap L s (coordElt c))
      = PowerSeries.C (coordElt (fineEmb L c)) +
        (if c = clockCoord L s then (PowerSeries.expand r hr) (returnedTail L) else 0) +
        Sum.elim (fun o => (PowerSeries.expand r hr) (waveTail L o)) (fun _ => 0) c := by
  rw [waveTwistMap_coordElt, waveCoord, wholeCoord, map_add, map_add]
  split_ifs <;> rcases c with o | c <;> simp [PowerSeries.expand_C]

theorem coe_landingWaves {ι : Type} (pos : ι → ℤ)
    (emb : ι → OutsideP L.μ.E L.μ.width ⊕ OutsideG L.μ.E L.μ.width) [Fintype ι] :
    ((landingWaves L pos emb : (CoordField (LandingCoords L))[X]) :
        PowerSeries (CoordField (LandingCoords L)))
      = ∑ o : ι, (PowerSeries.expand L.μ.period.toNat
          (by have := period_pos (L := L); omega)) (waveTail L (emb o)) *
            PowerSeries.X ^ (pos o).toNat := by
  classical
  unfold landingWaves
  rw [← Polynomial.coeToPowerSeries.ringHom_apply]
  simp only [map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [expand_waveTail, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · simp [pow_add, mul_assoc]
  · simp


/-- **The substituted fine numerator is the numerator of the landing chart with its waves.** -/
theorem zHomW_fineNeutralP (s : ℕ) (hmix : ¬ L.μ.case.IsMixed) (hs : s ∈ lowPPositions L)
    (hr : L.μ.period.toNat ≠ 0) :
    zHomW L s L.μ.period.toNat hr ((fineNeutralP L : (CoordField (FineCoords L))[X]) :
        PowerSeries (CoordField (FineCoords L)))
      = ((landingP L s : (CoordField (LandingCoords L))[X]) :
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
  have hW := coe_landingWaves L (outsidePosP L.μ.E L.μ.width) (Sum.inl :
    OutsideP L.μ.E L.μ.width → OutsideP L.μ.E L.μ.width ⊕ OutsideG L.μ.E L.μ.width)
  unfold landingP
  rw [Polynomial.coe_add, hP, hW]
  unfold fineNeutralP
  rw [Polynomial.coe_add, map_add, zHomW_sum_C_mul_X_pow, zHomW_sum_C_mul_X_pow]
  have hlow : ∑ k ∈ lowPPositions L, (PowerSeries.expand L.μ.period.toNat hr)
        (waveTwistMap L s (coordElt (Sum.inr (Sum.inr (Sum.inl k)) : FineCoords L)))
          * PowerSeries.X ^ k
      = ∑ k ∈ lowPPositions L, PowerSeries.C (landingX L (.inr (.inr (.inl (.inl k))))) *
            PowerSeries.X ^ k +
          ∑ j ∈ Finset.Icc 1 L.M, PowerSeries.C (landingR L j) *
            PowerSeries.X ^ (s + j * L.μ.period.toNat) := by
    simp only [expand_waveTwistMap_coordElt, Sum.elim_inr, add_zero, add_mul,
      Finset.sum_add_distrib]
    congr 1
    have hcl : ∀ k : ℕ, ((Sum.inr (Sum.inr (Sum.inl k)) : FineCoords L) = clockCoord L s) ↔ k = s := by
      intro k; simp [clockCoord]
    simp only [hcl, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' (lowPPositions L) s, if_pos hs, expand_returnedTail, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← pow_add, add_comm s, mul_comm]
  have hout : ∑ i : OutsideP L.μ.E L.μ.width, (PowerSeries.expand L.μ.period.toNat hr)
        (waveTwistMap L s (coordElt (Sum.inl (Sum.inl i) : FineCoords L)))
          * PowerSeries.X ^ (i : ℤ).toNat
      = ∑ p : OutsideP L.μ.E L.μ.width, PowerSeries.C (landingX L (landingPC L p)) *
            PowerSeries.X ^ p.val.toNat +
        ∑ o : OutsideP L.μ.E L.μ.width, (PowerSeries.expand L.μ.period.toNat hr)
          (waveTail L (Sum.inl o)) * PowerSeries.X ^ (outsidePosP L.μ.E L.μ.width o).toNat := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [expand_waveTwistMap_coordElt, if_neg (by simp [clockCoord])]
    simp only [Sum.elim_inl, add_zero, add_mul]
    rfl
  rw [hlow, hout]
  ring


/-- **The substituted fine denominator is the denominator of the landing chart with its waves.** -/
theorem zHomW_fineBaseG (s t : ℕ) (hmix : ¬ L.μ.case.IsMixed) (hr : L.μ.period.toNat ≠ 0) :
    zHomW L s L.μ.period.toNat hr ((fineBaseG L t : (CoordField (FineCoords L))[X]) :
        PowerSeries (CoordField (FineCoords L)))
      = ((landingG L s t : (CoordField (LandingCoords L))[X]) :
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
  have hW := coe_landingWaves L (outsidePosG L.μ.E L.μ.width) (Sum.inr :
    OutsideG L.μ.E L.μ.width → OutsideP L.μ.E L.μ.width ⊕ OutsideG L.μ.E L.μ.width)
  unfold landingG
  rw [Polynomial.coe_add, hG, hW]
  unfold fineBaseG
  rw [Polynomial.coe_add, Polynomial.coe_add, map_add, map_add, zHomW_sum_C_mul_X_pow,
    zHomW_sum_C_mul_X_pow, Polynomial.coe_pow, Polynomial.coe_X, map_pow]
  have hX : zHomW L s L.μ.period.toNat hr PowerSeries.X = PowerSeries.X := uTwistHom_X _
  rw [hX]
  have hl : ∑ k ∈ lowGPositions L t, (PowerSeries.expand L.μ.period.toNat hr)
        (waveTwistMap L s (coordElt (Sum.inr (Sum.inr (Sum.inr k)) : FineCoords L)))
          * PowerSeries.X ^ k
      = ∑ k ∈ lowGPositions L t, PowerSeries.C (landingX L (.inr (.inr (.inl (.inr k))))) *
            PowerSeries.X ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [expand_waveTwistMap_coordElt, if_neg (by simp [clockCoord])]
    simp only [Sum.elim_inr, add_zero]
    rfl
  have ho : ∑ g : OutsideG L.μ.E L.μ.width, (PowerSeries.expand L.μ.period.toNat hr)
        (waveTwistMap L s (coordElt (Sum.inl (Sum.inr g) : FineCoords L)))
          * PowerSeries.X ^ (g : ℤ).toNat
      = ∑ g : OutsideG L.μ.E L.μ.width, PowerSeries.C (landingX L (landingGC L g)) *
            PowerSeries.X ^ g.val.toNat +
        ∑ o : OutsideG L.μ.E L.μ.width, (PowerSeries.expand L.μ.period.toNat hr)
          (waveTail L (Sum.inr o)) * PowerSeries.X ^ (outsidePosG L.μ.E L.μ.width o).toNat := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [expand_waveTwistMap_coordElt, if_neg (by simp [clockCoord])]
    simp only [Sum.elim_inl, add_zero, add_mul]
    rfl
  rw [hl, ho]
  ring

end SkewRibbonRecognition.Comparison
