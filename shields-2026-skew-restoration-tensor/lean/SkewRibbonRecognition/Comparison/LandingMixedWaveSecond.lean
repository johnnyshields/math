-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingMixedWaveSecond.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingMixedWaveSecond.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingMixedWaveSecond.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingMixedWaveResponse
import SkewRibbonRecognition.Comparison.LandingWaveConst

/-!
# The second response of the mixed chart with its waves

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation` (the `u²` step): at an
outside input `o` whose neutral order `F_0` is fixed by the clock and the outside coordinates, the
`u²` coefficient of the mixed response of the chart with waves is

`ι F_{2,o} + ∑_j ι A_{o j} w_{M-1,j} - ι (∂_{G'_s} F_{1,o}) R_1`,

with `ι = fineMap`, `A = ∂F_1` the fine first matrix.  The sign of the clock term is that of the
mixed convention `G'_s = -R_0`.

* `coeff_mixedWaveTwistMap_of_fixed`, `mixed_wave_second_response`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open MvPolynomial Polynomial SkewGluing

variable {L : LandingData}

theorem coeff_mixedWaveTwistMap_of_fixed (s : ℕ) (x : CoordField (FineCoords L))
    (hx : ∀ c ∈ movedMixed L s, partialField c x = 0) (n : ℕ) (hn : 1 ≤ n) :
    PowerSeries.coeff n (mixedWaveTwistMap L s x) = 0 := by
  classical
  set K := CoordField (LandingCoords L) with hK
  let D : PowerSeries K → PowerSeries K := fun f => PowerSeries.derivative (R := K) f
  have hadd : ∀ a b, D (a + b) = D a + D b := fun a b => map_add _ a b
  have hleib : ∀ a b, D (a * b) = a * D b + b * D a := fun a b => by
    have := (PowerSeries.derivative (R := K)).leibniz a b
    simpa [D, smul_eq_mul] using this
  have hconst : ∀ q : ℚ, D (algebraMap ℚ (PowerSeries K) q) = 0 := fun q => by
    have : algebraMap ℚ (PowerSeries K) q = PowerSeries.C (algebraMap ℚ K q) :=
      PowerSeries.algebraMap_apply
    simp [D, this]
  have hS : ∀ c, c ∉ movedMixed L s → D (mixedWaveCoord L s c) = 0 := by
    intro c hc
    have hc1 : c ≠ clockG L s := fun h => hc (by simp [movedMixed, h])
    have hc2 : ∀ o, c ≠ inFine L o := fun o h => hc (by simp [movedMixed, h])
    have : mixedWaveCoord L s c = PowerSeries.C (coordElt (fineEmb L c)) := by
      unfold mixedWaveCoord mixedCoord
      rw [if_neg hc1]
      rcases c with c | c
      · exfalso
        exact hc2 c (by cases c <;> rfl)
      · simp
    rw [this]
    simp [D]
  have h := derivation_wholeSubst_fin_fun D hadd hleib hconst (mixedWaveCoord L s)
    (mixedWaveCoord_unit s) (movedMixed L s) hS x
  have h0 : D (mixedWaveTwistMap L s x) = 0 := by
    rw [mixedWaveTwistMap, h]
    refine Finset.sum_eq_zero fun c hc => ?_
    rw [hx c hc, map_zero, zero_mul]
  have h1 : PowerSeries.coeff (n - 1)
      (PowerSeries.derivative (R := K) (mixedWaveTwistMap L s x)) = 0 := by
    have := congrArg (PowerSeries.coeff (n - 1)) h0
    simpa [D] using this
  rw [PowerSeries.coeff_derivative] at h1
  have hn' : (n - 1 + 1 : ℕ) = n := by omega
  rw [hn'] at h1
  have hne : ((n : K) ≠ 0) := by
    have := charZero_coordField (LandingCoords L)
    exact_mod_cast (by omega : n ≠ 0)
  have h2 : ((n - 1 : ℕ) : K) + 1 = (n : K) := by exact_mod_cast hn'
  rw [h2] at h1
  exact (mul_eq_zero.mp h1).resolve_right hne



variable {k : ℕ} {s t : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ}

/-- **The second response of the mixed chart with waves.** -/
theorem mixed_wave_second_response (hmix : L.μ.case.IsMixed) (hs : s ∈ lowGPositions L t)
    (hr : L.μ.period.toNat ≠ 0) (hl : MixedWholeLists L B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det) (σ : Fin k)
    (o : OutIn L) (hin : inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ)
    (hfix : ∀ c ∈ movedMixed L s,
      partialField c (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 0 o) = 0) :
    coeffZ 2 (mixedKindF (inKind L o) (landingAlphabet L s t) L.μ.period.toNat B₀ C₀ σ δ
        (inPos L o))
      = fineMap L (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 2 o) +
        ∑ j : OutIn L, fineMap L (partialField (inFine L j)
            (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 o)) *
            PowerSeries.coeff 1 (waveTail L j) -
        fineMap L (partialField (clockG L s)
            (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 o)) *
          PowerSeries.coeff 1 (returnedTail L) := by
  have h := mixedF_wave_eq_twist (L := L) s t hmix hs hr δ B₀ C₀ hl hD σ
    (inKind L o) (inPos L o) hin 2
  have h' : coeffZ 2 (mixedKindF (inKind L o) (landingAlphabet L s t) L.μ.period.toNat B₀ C₀ σ δ
      (inPos L o)) = _ := h
  rw [h']
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have e0 : PowerSeries.coeff (2 - 0) (mixedWaveTwistMap L s (coeffZ ((0 : ℕ) : ℤ)
      (mixedKindF (inKind L o) (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀ σ δ (inPos L o))))
      = 0 :=
    coeff_mixedWaveTwistMap_of_fixed s _ hfix 2 (by norm_num)
  have e1 : coeffZ ((1 : ℕ) : ℤ) (mixedKindF (inKind L o) (alphabet (fineH L t))
      L.μ.period.toNat B₀ C₀ σ δ (inPos L o))
      = fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 o := rfl
  have e2 : coeffZ ((2 : ℕ) : ℤ) (mixedKindF (inKind L o) (alphabet (fineH L t))
      L.μ.period.toNat B₀ C₀ σ δ (inPos L o))
      = fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 2 o := rfl
  rw [e0, e1, e2, zero_add]
  rw [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_mixedWaveTwistMap]
  rw [show 2 - 1 = 1 from rfl, coeff_one_mixedWaveTwistMap]
  ring

end SkewRibbonRecognition.Comparison
