-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingWaves.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingWaves.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingWaves.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.BaseWaves
import SkewRibbonRecognition.Comparison.LandingPulses

/-!
# The keyed two-wave current on the landing chart

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, proof of `ph:finite-block`, `ph:two`).

`base_keyed_two_wave` with the base chart the grade-zero landing chart
`(landingNeutralP, landingBaseG)` over its rational coordinate field: the waves are at `0` (the two
waves are the formal wave variables of `BaseWaves`), and every positive return `R_ℓ`, `ℓ ≥ 1`, is at
`0`, the grade-zero compression that meets the first grade of the keyed array (`grade_current`).
With the returns present the neutral premise fails: the returned monomial `R_1 z^{r + s}` meets the
raised fixed row `β = s - δ` whenever `β` is a native row.  The ordinary chart is in scope.
The fine derivations the partial derivations along two outside
numerator coordinates `P'_i`, `P'_{i'}`, and the inverse the power-series inverse of the
denominator.  The pulse premises and the inverse are discharged here (`landingOutDer_neutralP`,
`landingOutDer_baseG`, `landingBaseGinv_mul`); the support premises of the fixed solve remain as
hypotheses of the base chart.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

theorem landingBaseAlphabet_eq (L : LandingData) (s t : ℕ) :
    landingBaseAlphabet L s t = alphabet
      ((landingBaseP L s : PowerSeries (CoordField (LandingCoords L))) *
        landingBaseGinv (L := L) s t) :=
  chartAlphabet_eq_alphabet _ _

open Polynomial in
/-- The grade-zero numerator of the landing chart: the low and outside coefficients, with every
positive return `R_ℓ`, `ℓ ≥ 1`, at `0`.  In the ordinary and empty cases it is `landingBaseP`
without its returned shift. -/
noncomputable def landingNeutralP (L : LandingData) : (CoordField (LandingCoords L))[X] :=
  ∑ k ∈ lowPPositions L, Polynomial.C (landingX L (.inr (.inr (.inl (.inl k))))) *
      Polynomial.X ^ k +
    ∑ p : OutsideP L.μ.E L.μ.width, Polynomial.C (landingX L (landingPC L p)) *
      Polynomial.X ^ p.val.toNat

open Polynomial in
theorem landingBaseP_eq_neutral (L : LandingData) (s : ℕ) (h : ¬ L.μ.case.IsMixed) :
    landingBaseP L s
      = landingNeutralP L + returnedShift L.M L.μ.period.toNat s (landingR L) := by
  unfold landingBaseP landingNeutralP
  rw [ite_eq_right_iff.mpr (fun h' => absurd h' h)]

open Polynomial in
/-- **The outside numerator pulse moves the grade-zero numerator at `i`.** -/
theorem landingOutDer_neutralP {L : LandingData} (p : OutsideP L.μ.E L.μ.width) (n : ℕ) :
    partialField (landingPC L p) ((landingNeutralP L).coeff n)
      = if n = p.val.toNat then 1 else 0 := by
  classical
  unfold landingNeutralP
  rw [coeff_add, map_add, der_coeff_lowP _ (fun _ h => by simp [landingPC] at h)]
  have h2 := der_coeff_sum_single L (Finset.univ : Finset (OutsideP L.μ.E L.μ.width))
    (landingPC L) (fun q => q.val.toNat) p (Finset.mem_univ _)
    (fun q _ h => by simpa [landingPC] using h) n
  rw [h2, zero_add]

/-- The alphabet of the grade-zero landing chart. -/
theorem landingNeutral_alphabet_eq (L : LandingData) (s t : ℕ) :
    chartAlphabet (landingNeutralP L) (landingBaseG L s t) = alphabet
      ((landingNeutralP L : PowerSeries (CoordField (LandingCoords L))) *
        landingBaseGinv (L := L) s t) :=
  chartAlphabet_eq_alphabet _ _

variable {m : Type*} [Fintype m] [DecidableEq m] [Finite m] {k' : ℕ}

/-- **The keyed two-wave current on the landing chart, at two outside numerator inputs.** -/
theorem landing_keyed_two_wave (L : LandingData) (s₀ t₀ : ℕ) (p p' : OutsideP L.μ.E L.μ.width)
    (M r v s t : ℕ) (B₀ C₀ : Fin k' → ℕ) (hB : ∀ b, B₀ b < r) (hC : ∀ c, C₀ c < r) (hs : s ≤ v)
    (hvr : v < r) (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (hBinj : Function.Injective B₀)
    (hsB : ∀ b, B₀ b ≠ s) (jx ky : m → ℕ) (hjx : ∀ j, jx j ≤ M) (hky : ∀ k, ky k + 1 ≤ M)
    (Q : ℕ) (δ : ℤ) (hQ : (Q : ℤ) = M * r + δ) (a a' : ℕ) (ha : 1 ≤ a) (haM : a ≤ M)
    (ha' : 1 ≤ a') (haM' : a' ≤ M) (hi0 : 0 ≤ (p.val.toNat : ℤ) - δ)
    (hi2 : (p.val.toNat : ℤ) - δ < 2 * r) (hi0' : 0 ≤ (p'.val.toNat : ℤ) - δ)
    (hi2' : (p'.val.toNat : ℤ) - δ < 2 * r)
    (hwrap : ∀ b, (p.val.toNat : ℤ) - δ ≠ r + B₀ b)
    (hwrap' : ∀ b, (p'.val.toNat : ℤ) - δ ≠ r + B₀ b)
    (hinj : Function.Injective (colVal (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2)))
    (hcoarse₀ : ∀ k₀ k, shiftCoeff ((landingBaseG L s₀ t₀ : Polynomial (CoordField (LandingCoords L))) : PowerSeries (CoordField (LandingCoords L))) (ky k₀ * r) (ky k * r + t)
      = if k = k₀ then 1 else 0)
    (hY₀ : ∀ k₀ n', (landingBaseG L s₀ t₀).coeff n' ≠ 0 → ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n')
    (hnull₀ : ∀ k₀ (q : FixIdx M v B₀), ky k₀ * r ≤ q.1.1.val * r + B₀ q.1.2 →
      (landingNeutralP L).coeff (q.1.1.val * r + B₀ q.1.2 - ky k₀ * r) = 0)
    (hoff : ∀ k₀ (q : FixIdx M v B₀), ky k₀ * r ≤ q.1.1.val * r + B₀ q.1.2 →
      q.1.1.val * r + B₀ q.1.2 - ky k₀ * r ≠ (M - a) * r + p.val.toNat ∧
        q.1.1.val * r + B₀ q.1.2 - ky k₀ * r ≠ (M - a') * r + p'.val.toNat)
    (hneutral₀ : ∀ k₀ (q : FixIdx M v B₀), ky k₀ * r ≤ Q + (q.1.1.val * r + B₀ q.1.2) →
      (landingNeutralP L).coeff (Q + (q.1.1.val * r + B₀ q.1.2) - ky k₀ * r) = 0)
    (hDu₀ : IsUnit (fixedBlock (alphabet (((landingNeutralP L : Polynomial (CoordField (LandingCoords L))) : PowerSeries (CoordField (LandingCoords L))) * landingBaseGinv (L := L) s₀ t₀)) r
      (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))).det)
    (hD₀ : IsUnit (actualFixed (((landingNeutralP L : Polynomial (CoordField (LandingCoords L))) : PowerSeries (CoordField (LandingCoords L))) * landingBaseGinv (L := L) s₀ t₀) M r v B₀
      C₀).det)
    (A : m → m → CoordField (LandingCoords L))
    (hcur : ∑ j, ∑ k, waveC (A j k) * actualCompress
      (waveP ((landingNeutralP L : Polynomial (CoordField (LandingCoords L))) : PowerSeries (CoordField (LandingCoords L))) ((M - a) * r + p.val.toNat)
        ((M - a') * r + p'.val.toNat) * waveLift (landingBaseGinv (L := L) s₀ t₀)) M r v s t B₀ C₀ jx ky Q j k
        = 0) :
    ∑ j, ∑ k, A j k *
      ((if a ≤ ky k then
          partialField (landingPC L p') (coeffZ ((jx j : ℤ) + a + a' - M - ky k) (ordinaryFP
            (chartAlphabet (landingNeutralP L) (landingBaseG L s₀ t₀)) r s δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))
            p.val.toNat))
        else 0)
      + (if a' ≤ ky k then
          partialField (landingPC L p) (coeffZ ((jx j : ℤ) + a + a' - M - ky k) (ordinaryFP
            (chartAlphabet (landingNeutralP L) (landingBaseG L s₀ t₀)) r s δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))
            p'.val.toNat))
        else 0)) = 0 := by
  let _ : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  rw [landingNeutral_alphabet_eq]
  exact base_keyed_two_wave (partialField (landingPC L p)) (partialField (landingPC L p'))
    ((landingNeutralP L : Polynomial (CoordField (LandingCoords L))) : PowerSeries (CoordField (LandingCoords L))) ((landingBaseG L s₀ t₀ : Polynomial (CoordField (LandingCoords L))) : PowerSeries (CoordField (LandingCoords L))) (landingBaseGinv (L := L) s₀ t₀)
    (landingBaseGinv_mul (L := L) s₀ t₀) M r v s t B₀ C₀ hB hC hs hvr hlo hBinj hsB jx ky hjx hky Q δ hQ a
    p.val.toNat a' p'.val.toNat ha haM ha' haM' hi0 hi2 hi0' hi2' hwrap hwrap'
    (fun n => by rw [Polynomial.coeff_coe]; exact landingOutDer_neutralP p n)
    (fun n => by rw [Polynomial.coeff_coe]; exact landingOutDer_neutralP p' n)
    (fun n => by rw [Polynomial.coeff_coe]; exact landingOutDer_baseG s₀ t₀ p n)
    (fun n => by rw [Polynomial.coeff_coe]; exact landingOutDer_baseG s₀ t₀ p' n) hinj hcoarse₀
    (fun k₀ n' h => hY₀ k₀ n' (by rwa [Polynomial.coeff_coe] at h))
    (fun k₀ q h => by rw [Polynomial.coeff_coe]; exact hnull₀ k₀ q h) hoff
    (fun k₀ q h => by rw [Polynomial.coeff_coe]; exact hneutral₀ k₀ q h) hDu₀ hD₀ A hcur

end SkewRibbonRecognition.Comparison
