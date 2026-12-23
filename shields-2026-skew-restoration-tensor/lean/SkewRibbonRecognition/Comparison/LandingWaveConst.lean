-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingWaveConst.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingWaveConst.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingWaveConst.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingWaveSecond
import SkewRibbonRecognition.Comparison.LandingStageC2Coherent

/-!
# An element fixed by the moved coordinates is constant under the wave substitution

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`: if a fine element
`x` has zero partial derivative along the clock and along every outside input, its image under the
wave substitution has no positive-order coefficient.  Then the `u²` coefficient of the response
of the chart with waves needs no hypothesis on the neutral order beyond that independence.

* `coeff_waveTwistMap_of_fixed`: `[u^n] ψ_w x = 0` for `n ≥ 1`.
* `wave_second_response'`: `wave_second_response` with `F₀` only independent of the moved
  coordinates.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open MvPolynomial Polynomial SkewGluing

variable {L : LandingData}

theorem coeff_waveTwistMap_of_fixed (s : ℕ) (x : CoordField (FineCoords L))
    (hx : ∀ c ∈ moved L s, partialField c x = 0) (n : ℕ) (hn : 1 ≤ n) :
    PowerSeries.coeff n (waveTwistMap L s x) = 0 := by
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
  have hS : ∀ c, c ∉ moved L s → D (waveCoord L s c) = 0 := by
    intro c hc
    have hc1 : c ≠ clockCoord L s := fun h => hc (by simp [moved, h])
    have hc2 : ∀ o, c ≠ inFine L o := fun o h => hc (by simp [moved, h])
    have : waveCoord L s c = PowerSeries.C (coordElt (fineEmb L c)) := by
      unfold waveCoord wholeCoord
      rw [if_neg hc1]
      rcases c with c | c
      · exfalso
        exact hc2 c (by cases c <;> rfl)
      · simp
    rw [this]
    simp [D]
  have h := derivation_wholeSubst_fin_fun D hadd hleib hconst (waveCoord L s)
    (waveCoord_unit L s) (moved L s) hS x
  have h0 : D (waveTwistMap L s x) = 0 := by
    rw [waveTwistMap, h]
    refine Finset.sum_eq_zero fun c hc => ?_
    rw [hx c hc, map_zero, zero_mul]
  have h1 : PowerSeries.coeff (n - 1)
      (PowerSeries.derivative (R := K) (waveTwistMap L s x)) = 0 := by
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


variable {k : ℕ} {s t : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ} {M : ℕ}

/-- **The second response of the chart with waves**, with the neutral order only independent of
the moved coordinates. -/
theorem wave_second_response' (d : WholeData L s t δ B₀ C₀ M) (o : OutIn L)
    (hfix : ∀ c ∈ moved L s,
      partialField c (fineF L t L.μ.period.toNat s δ B₀ C₀ 0 o) = 0) :
    coeffZ 2 (kindF (inKind L o) (landingAlphabet L s t) L.μ.period.toNat s δ B₀ C₀ (inPos L o))
      = fineMap L (fineF L t L.μ.period.toNat s δ B₀ C₀ 2 o) +
        ∑ j : OutIn L, fineMap L (fineA t L.μ.period.toNat s δ B₀ C₀ o j) *
            PowerSeries.coeff 1 (waveTail L j) +
        fineMap L (partialField (clockCoord L s)
            (fineF L t L.μ.period.toNat s δ B₀ C₀ 1 o)) *
          PowerSeries.coeff 1 (returnedTail L) := by
  have h := waveF_eq_twist (L := L) s t d.hmix d.hs d.hr δ B₀ C₀ d.lists d.hD
    (inKind L o) (inPos L o) (d.hin o) 2
  have h' : coeffZ 2 (kindF (inKind L o) (landingAlphabet L s t) L.μ.period.toNat s δ B₀ C₀
      (inPos L o)) = _ := h
  rw [h']
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have e0 : PowerSeries.coeff (2 - 0) (waveTwistMap L s (coeffZ ((0 : ℕ) : ℤ)
      (kindF (inKind L o) (alphabet (fineH L t)) L.μ.period.toNat s δ B₀ C₀ (inPos L o)))) = 0 :=
    coeff_waveTwistMap_of_fixed s _ hfix 2 (by norm_num)
  have e1 : coeffZ ((1 : ℕ) : ℤ) (kindF (inKind L o) (alphabet (fineH L t)) L.μ.period.toNat s δ
      B₀ C₀ (inPos L o)) = fineF L t L.μ.period.toNat s δ B₀ C₀ 1 o := rfl
  have e2 : coeffZ ((2 : ℕ) : ℤ) (kindF (inKind L o) (alphabet (fineH L t)) L.μ.period.toNat s δ
      B₀ C₀ (inPos L o)) = fineF L t L.μ.period.toNat s δ B₀ C₀ 2 o := rfl
  rw [e0, e1, e2, zero_add]
  rw [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_waveTwistMap]
  rw [show 2 - 1 = 1 from rfl, coeff_one_waveTwistMap]
  unfold fineA
  ring


theorem coeff_one_waveTail (hM : 2 ≤ L.M) (o : OutsideP L.μ.E L.μ.width ⊕ OutsideG L.μ.E L.μ.width) :
    PowerSeries.coeff 1 (waveTail L o) =
      landingX L (.inr (.inl (⟨L.M - 1, by omega⟩, o))) := by
  classical
  unfold waveTail
  rw [map_sum, Finset.sum_eq_single (⟨L.M - 1, by omega⟩ : Fin L.M)]
  · have h1 : 1 ≤ L.M - 1 := by omega
    rw [if_pos h1, PowerSeries.coeff_C_mul_X_pow]
    have : L.M - (L.M - 1) = 1 := by omega
    simp [this]
  · intro a _ ha
    by_cases h1 : 1 ≤ a.val
    · rw [if_pos h1, PowerSeries.coeff_C_mul_X_pow, if_neg]
      intro h
      apply ha
      apply Fin.ext
      have := a.isLt
      simp only
      omega
    · rw [if_neg h1]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

end SkewRibbonRecognition.Comparison
