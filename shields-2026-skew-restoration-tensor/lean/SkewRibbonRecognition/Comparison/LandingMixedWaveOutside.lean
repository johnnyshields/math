-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingMixedWaveOutside.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingMixedWaveOutside.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingMixedWaveOutside.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingMixedWaveSecond
import SkewRibbonRecognition.Cofaces.ResponseCoface2Reduced

/-!
# An outside-independent fine element is moved by the clock alone

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation`: a fine rational
function annihilated by every outside derivation involves no outside coordinate, so the wave
substitution moves it exactly as the clock substitution `mixedTwistMap` does.  The neutral order
`F_0` of the mixed response is such an element (`fineMixedF_zero_outside`), and depends on the
clock, so its `u²` term is a function of the returned clock and `R₁`, `R₂` only.

* `mixedWaveTwistMap_eq_of_outside_free`.
* `mixed_wave_second_response_clock`: `mixed_wave_second_response` with the `F_0` term
  `[u²] ψ(F_0)` retained.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open MvPolynomial Polynomial SkewGluing

variable {L : LandingData}

theorem mixedWaveTwistMap_eq_of_outside_free (s : ℕ) (x : CoordField (FineCoords L))
    (hx : ∀ j : OutIn L, partialField (inFine L j) x = 0) :
    mixedWaveTwistMap L s x = mixedTwistMap L s x := by
  classical
  obtain ⟨p, q, hq, hxe, hv⟩ := exists_reduced_of_partialField_eq_zero
    (Set.range (inFine L)) (a := x) (fun k hk => by obtain ⟨j, rfl⟩ := hk; exact hx j)
  have hout : ∀ c, c ∉ Set.range (inFine L) → mixedWaveCoord L s c = mixedCoord L s c := by
    intro c hc
    unfold mixedWaveCoord
    rcases c with c | c
    · exfalso; exact hc ⟨(match c with | .inl p => .inl p | .inr g => .inr g), by cases c <;> rfl⟩
    · simp
  have hpoly : ∀ r : MvPolynomial (FineCoords L) ℚ, (∀ k ∈ Set.range (inFine L), k ∉ r.vars) →
      aeval (mixedWaveCoord L s) r = aeval (mixedCoord L s) r := by
    intro r hr
    unfold MvPolynomial.aeval
    refine MvPolynomial.eval₂_congr _ _ _ ?_
    intro i c hi hc
    have hiv : i ∈ r.vars := by
      rw [MvPolynomial.mem_vars_iff_mem_support]
      exact ⟨c, MvPolynomial.mem_support_iff.mpr hc, hi⟩
    exact hout i (fun hiT => hr i hiT hiv)
  have hqne : algebraMap (MvPolynomial (FineCoords L) ℚ) (CoordField (FineCoords L)) q ≠ 0 :=
    fun h => hq ((IsFractionRing.injective _ _) (by rw [h, map_zero]))
  have hqw := hpoly q (fun k hk => (hv k hk).2)
  have hpw := hpoly p (fun k hk => (hv k hk).1)
  have hu : IsUnit (aeval (mixedWaveCoord L s) q) :=
    mixedWaveCoord_unit s q (mem_nonZeroDivisors_of_ne_zero hq)
  have hmul : x * algebraMap _ _ q = algebraMap _ _ p := by
    rw [hxe, div_mul_cancel₀ _ hqne]
  have h1 := congrArg (mixedWaveTwistMap L s) hmul
  have h2 := congrArg (mixedTwistMap L s) hmul
  have e1 : mixedWaveTwistMap L s x * aeval (mixedCoord L s) q = aeval (mixedCoord L s) p := by
    rw [← hqw, ← hpw]
    have := h1
    rw [map_mul] at this
    simpa [mixedWaveTwistMap, wholeSubst_algebraMap] using this
  have e2 : mixedTwistMap L s x * aeval (mixedCoord L s) q = aeval (mixedCoord L s) p := by
    have := h2
    rw [map_mul] at this
    simpa [mixedTwistMap, wholeSubst_algebraMap] using this
  have hu' : IsUnit (aeval (mixedCoord L s) q) := hqw ▸ hu
  exact (hu'.mul_left_inj).mp (e1.trans e2.symm)

variable {k : ℕ} {s t : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ}

/-- **The second response of the mixed chart with waves**, the neutral order retained: it depends
on the clock only. -/
theorem mixed_wave_second_response_clock (hmix : L.μ.case.IsMixed) (hs : s ∈ lowGPositions L t)
    (hr : L.μ.period.toNat ≠ 0) (hl : MixedWholeLists L B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det) (σ : Fin k)
    (o : OutIn L) (hin : inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ)
    (h0 : ∀ j : OutIn L,
      partialField (inFine L j) (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 0 o) = 0) :
    coeffZ 2 (mixedKindF (inKind L o) (landingAlphabet L s t) L.μ.period.toNat B₀ C₀ σ δ
        (inPos L o))
      = fineMap L (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 2 o) +
        ∑ j : OutIn L, fineMap L (partialField (inFine L j)
            (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 o)) *
            PowerSeries.coeff 1 (waveTail L j) -
        fineMap L (partialField (clockG L s)
            (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 o)) *
          PowerSeries.coeff 1 (returnedTail L) +
        PowerSeries.coeff 2 (mixedTwistMap L s
          (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 0 o)) := by
  have h := mixedF_wave_eq_twist (L := L) s t hmix hs hr δ B₀ C₀ hl hD σ
    (inKind L o) (inPos L o) hin 2
  have h' : coeffZ 2 (mixedKindF (inKind L o) (landingAlphabet L s t) L.μ.period.toNat B₀ C₀ σ δ
      (inPos L o)) = _ := h
  rw [h']
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have e0 : PowerSeries.coeff (2 - 0) (mixedWaveTwistMap L s (coeffZ ((0 : ℕ) : ℤ)
      (mixedKindF (inKind L o) (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀ σ δ (inPos L o))))
      = PowerSeries.coeff 2 (mixedTwistMap L s
          (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 0 o)) := by
    rw [Nat.sub_zero]
    exact congrArg (PowerSeries.coeff 2) (mixedWaveTwistMap_eq_of_outside_free s _ h0)
  have e1 : coeffZ ((1 : ℕ) : ℤ) (mixedKindF (inKind L o) (alphabet (fineH L t))
      L.μ.period.toNat B₀ C₀ σ δ (inPos L o))
      = fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 o := rfl
  have e2 : coeffZ ((2 : ℕ) : ℤ) (mixedKindF (inKind L o) (alphabet (fineH L t))
      L.μ.period.toNat B₀ C₀ σ δ (inPos L o))
      = fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 2 o := rfl
  rw [e0, e1, e2]
  rw [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_mixedWaveTwistMap]
  rw [show 2 - 1 = 1 from rfl, coeff_one_mixedWaveTwistMap]
  ring

end SkewRibbonRecognition.Comparison
