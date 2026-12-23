-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedF0Zero.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedF0Zero.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedF0Zero.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedThetaRestricted
import SkewRibbonRecognition.Comparison.LandingMixedWaveOutside

/-!
# The neutral order of the mixed response vanishes at a private input

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:vanishing`, `ph:two-copy-equation`
("at an active private row, the order-zero response and first intercept are zero"): for an
outside input at a position `i` with `i - δ > v`, the order-zero coefficient of the mixed response
`F_0` is zero.  The record `ℓ₀ = e_σᵀ D₀⁻¹` vanishes at the private rows (`D₀` is block
lower-triangular), and the residual `Θ_d = ∑_b ℓ_b ℋ_{B₀ b - d}` has `h_{B₀ b - d} = 0` at the mark
rows, which lie at or below `v < d`.

* `coeff_zero_mixedKindF_private`.
* `fineMixedF_zero_private`: the fine response `F_0` at a private input, over the fine alphabet.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix PowerSeries SkewRibbonRecognition.Comparison

section Generic

variable {K : Type*} [Field K] {k : ℕ}

theorem det_const_ne_zero_of_isUnit (h : ℤ → K) (r : ℕ) (B₀ C₀ : Fin k → ℤ)
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) :
    (Matrix.of fun b c => h (B₀ b - C₀ c)).det ≠ 0 := by
  rw [← constantCoeff_fixedBlock h r B₀ C₀]
  have h1 : constantCoeff (fixedBlock h r B₀ C₀).det =
      ((fixedBlock h r B₀ C₀).map (constantCoeff : PowerSeries K →+* K)).det :=
    RingHom.map_det _ _
  rw [← h1]
  exact (isUnit_iff_ne_zero.mp ((PowerSeries.isUnit_iff_constantCoeff).mp hD))

theorem coeff_zero_mixedKindF_private (h : ℤ → K) (hneg : ∀ m < 0, h m = 0) (r : ℕ)
    (B₀ C₀ : Fin k → ℤ) (v : ℤ) (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v)
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (σ : Fin k) (hσ : B₀ σ ≤ v) (κ : Bool) (δ i : ℤ)
    (hi : v < i - δ) : coeff 0 (mixedKindF κ h r B₀ C₀ σ δ i) = 0 := by
  classical
  have hD0 := det_const_ne_zero_of_isUnit h r B₀ C₀ hD
  have hzero : ∀ b c, B₀ b ≤ v → ¬ B₀ c ≤ v → h (B₀ b - C₀ c) = 0 := by
    intro b c hb hc
    have : ¬ C₀ c ≤ v := fun h' => hc ((hlo c).mpr h')
    exact hneg _ (by omega)
  have hell : ∀ b, ¬ B₀ b ≤ v → coeff 0 (mixedEll h r B₀ C₀ σ b) = 0 := fun b hb =>
    mixedEll_coeff_zero_private h r B₀ C₀ (fun b => B₀ b ≤ v) hzero hD0 σ hσ b hb
  cases κ
  · simp only [mixedKindF, Bool.false_eq_true, ite_false, mixedFG, mixedTheta, map_neg, map_sum]
    rw [neg_eq_zero]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
    by_cases hb : B₀ b ≤ v
    · have : constantCoeff (respSeries h r (B₀ b - (i - δ))) = 0 := by
        simp only [respSeries, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_mk, zero_mul,
          Nat.cast_zero, zero_add]
        exact hneg _ (by omega)
      rw [this, mul_zero]
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply (mixedEll h r B₀ C₀ σ b), hell b hb,
        zero_mul]
  · simp only [mixedKindF, ite_true, mixedFP]
    by_cases hb : ∃ b, B₀ b = i - δ
    · rw [dif_pos hb]
      exact hell _ (by have := hb.choose_spec; omega)
    · rw [dif_neg hb, map_zero]

end Generic

section Fine

variable {L : LandingData}

/-- **`F_0` of the fine mixed chart vanishes at an input past the width.** -/
theorem fineMixedF_zero_private (t r : ℕ) (δ : ℤ) {k : ℕ} (B₀ C₀ : Fin k → ℤ) (σ : Fin k)
    (hlo : ∀ b, B₀ b ≤ L.μ.width ↔ C₀ b ≤ L.μ.width)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) r B₀ C₀).det) (hσ : B₀ σ ≤ L.μ.width)
    (o : OutIn L) (hi : (L.μ.width : ℤ) < (inPos L o : ℤ) - δ) :
    fineMixedF L t r δ B₀ C₀ σ 0 o = 0 := by
  unfold fineMixedF
  rw [show ((0 : ℤ)) = ((0 : ℕ) : ℤ) from rfl, coeffZ_natCast]
  exact coeff_zero_mixedKindF_private _ (fun m hm => alphabet_neg _ hm) r B₀ C₀ L.μ.width hlo hD
    σ hσ _ δ _ hi

/-- **The second response at a private input**: `F_0 = 0`, so the second response of the chart
with waves has no neutral-order term. -/
theorem mixed_wave_second_response_private {s t : ℕ} {δ : ℤ} {k : ℕ} {B₀ C₀ : Fin k → ℤ}
    (hmix : L.μ.case.IsMixed) (hs : s ∈ lowGPositions L t)
    (hr : L.μ.period.toNat ≠ 0) (hl : MixedWholeLists L B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det) (σ : Fin k)
    (hlo : ∀ b, B₀ b ≤ L.μ.width ↔ C₀ b ≤ L.μ.width) (hσ : B₀ σ ≤ L.μ.width)
    (o : OutIn L) (hi : (L.μ.width : ℤ) < (inPos L o : ℤ) - δ) :
    coeffZ 2 (mixedKindF (inKind L o) (landingAlphabet L s t) L.μ.period.toNat B₀ C₀ σ δ
        (inPos L o))
      = fineMap L (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 2 o) +
        ∑ j : OutIn L, fineMap L (partialField (inFine L j)
            (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 o)) *
            PowerSeries.coeff 1 (waveTail L j) -
        fineMap L (partialField (clockG L s)
            (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 o)) *
          PowerSeries.coeff 1 (returnedTail L) := by
  have h0 := fineMixedF_zero_private t L.μ.period.toNat δ B₀ C₀ σ hlo hD hσ o hi
  refine mixed_wave_second_response hmix hs hr hl hD σ o (fun _ => by omega) fun c _ => ?_
  rw [h0, map_zero]

end Fine

end SkewRibbonRecognition
