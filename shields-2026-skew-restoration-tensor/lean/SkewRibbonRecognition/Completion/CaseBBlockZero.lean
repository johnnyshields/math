-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/CaseBBlockZero.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/CaseBBlockZero.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/CaseBBlockZero.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CaseBUnits
import SkewRibbonRecognition.Cofaces.FixedBlockConst
import SkewRibbonRecognition.Cofaces.BaseSupport
import SkewRibbonRecognition.Completion.NatRowsImage
import SkewRibbonRecognition.Completion.CaseBLanding

/-!
# The constant block of the case-(b) native lists is invertible

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-flags`.  The hypothesis `h0`
(`(blockZero h B₀ C₀).det ≠ 0`) of the left-record lemmas at the case-(b) native lists, for the
neutral alphabet, from the proved unit property of the fixed block (`ordinaryB_fixed_units`).

* `blockZero_det_ne_zero_of_unit`: `IsUnit (fixedBlock h r B₀ C₀).det → (blockZero h B₀ C₀).det ≠ 0`.
* `blockZero_det_ne_zero_caseB`: the case-(b) neutral alphabet.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

theorem blockZero_det_ne_zero_of_unit {K : Type*} [Field K] {k : ℕ} (h : ℤ → K) (r : ℕ)
    (B₀ C₀ : Fin k → ℤ) (hu : IsUnit (fixedBlock h r B₀ C₀).det) :
    (blockZero h B₀ C₀).det ≠ 0 := by
  have h1 : PowerSeries.constantCoeff (fixedBlock h r B₀ C₀).det =
      ((fixedBlock h r B₀ C₀).map (PowerSeries.constantCoeff : PowerSeries K →+* K)).det :=
    RingHom.map_det _ _
  have h2 : (fixedBlock h r B₀ C₀).map (PowerSeries.constantCoeff : PowerSeries K →+* K) =
      blockZero h B₀ C₀ := by
    ext b c; simp [fixedBlock, respSeries, blockZero]
  rw [← h2, ← h1]
  exact isUnit_iff_ne_zero.mp (PowerSeries.isUnit_iff_constantCoeff.mp hu)

variable {L : LandingData}

theorem blockZero_det_ne_zero_caseB (hc : L.μ.case = .b) {s t : ℕ}
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hW : L.μ.W.Nonempty) (s₀ M r v : ℕ)
    (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ)
    (hBinj : Function.Injective B₀) (hCinj : Function.Injective C₀)
    (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (s : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) :
    (blockZero (alphabet ((landingNeutralP L : PowerSeries (CoordField (LandingCoords L))) *
        landingBaseGinv (L := L) s₀ s)) (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))).det ≠ 0 :=
  blockZero_det_ne_zero_of_unit _ r _ _
    (ordinaryB_fixed_units hc hph hW s₀ M r v hr hv B₀ C₀ hBinj hCinj hρ hκ hlo).1

/-- The neutral alphabet agrees with the wave-free chart alphabet below the period: the returned
shift starts at `s + r`. -/
theorem neutral_alphabet_eq_base (hmix : ¬ L.μ.case.IsMixed) (s t : ℕ) (n : ℤ)
    (hn : n < (L.μ.period.toNat : ℤ)) :
    alphabet ((landingNeutralP L : PowerSeries (CoordField (LandingCoords L))) *
        landingBaseGinv (L := L) s t) n = landingBaseAlphabet L s t n := by
  unfold alphabet landingBaseAlphabet chartAlphabet
  by_cases h0 : n < 0
  · simp [h0, not_le.mpr h0]
  · rw [if_pos (not_lt.mp h0), if_neg h0, landingBaseGinv]
    refine coeff_mul_inv_congr (m := L.μ.period.toNat) (fun e he => ?_) (fun e he => rfl) _
      (by omega)
    have hz := coeff_returnedShift_lt (K := CoordField (LandingCoords L)) L.M L.μ.period.toNat s
      (landingR L) (n := e) (by omega)
    rw [Polynomial.coeff_coe] at hz
    rw [Polynomial.coeff_coe, Polynomial.coeff_coe, landingBaseP_eq_neutral L s hmix,
      Polynomial.coeff_add, hz]
    ring

/-- **`h0` on the full wave-free chart alphabet.**  The returned shift does not enter the constant
block, since its entries have indices below the period. -/
theorem blockZero_base_det_ne_zero_caseB (hc : L.μ.case = .b) {s t : ℕ}
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hW : L.μ.W.Nonempty) (s₀ M r v : ℕ)
    (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ)
    (hBinj : Function.Injective B₀) (hCinj : Function.Injective C₀)
    (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (s : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (hBr : ∀ b, B₀ b < r) :
    (blockZero (landingBaseAlphabet L s₀ s) (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det ≠ 0 := by
  have hmix : ¬ L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  have hrz : L.μ.period.toNat = r := by
    have := (period_span L.legal).1; omega
  have h := blockZero_det_ne_zero_caseB hc hph hW s₀ M r v hr hv B₀ C₀ hBinj hCinj hρ hκ hlo
  convert h using 2
  ext b c
  simp only [blockZero, Matrix.of_apply]
  symm
  exact neutral_alphabet_eq_base hmix s₀ s _ (by rw [hrz]; have := hBr b; omega)


/-- Native rows lie below the period. -/
theorem natRows_lt_period (L : LandingData)
    (hBset : ∀ x, x ∈ FoldSupplied.mixRowSet L.μ.E L.μ.period.toNat ↔ ∃ b, natRows L b = x)
    (b : Fin (landingRows L).card) : natRows L b < L.μ.period.toNat := by
  have h := natRows_image L hBset
  have hm : ((natRows L b : ℕ) : ℤ) ∈ Finset.univ.image (fun b => ((natRows L b : ℕ) : ℤ)) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ b)
  rw [h, Finset.mem_filter] at hm
  have := hm.2.2
  omega

/-- **`h0` at the case-(b) native lists of a landing**, with no side hypothesis. -/
theorem blockZero_base_det_ne_zero_natListsB (hc : L.μ.case = .b) {s t : ℕ}
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hW : L.μ.W.Nonempty) (s₀ : ℕ) :
    (blockZero (landingBaseAlphabet L s₀ s) (fun b => (natRows L b : ℤ))
      (fun c => (natCols L s c : ℤ))).det ≠ 0 := by
  have nl := natListFactsB' hc hph hW
  have hrz : (L.μ.period.toNat : ℤ) = L.μ.period := Int.toNat_of_nonneg (by
    have := (period_span L.legal).1; omega)
  exact blockZero_base_det_ne_zero_caseB hc hph hW s₀ L.M L.μ.period.toNat L.μ.width hrz rfl
    (natRows L) (natCols L s) nl.hBinj nl.hCinj nl.hρ nl.hκ nl.hlo
    (natRows_lt_period L nl.hBset)

/-- **Index range of the shift.**  The neutral alphabet agrees with the wave-free chart alphabet at
every index below `s + r`, the first position of the returned shift. -/
theorem neutral_alphabet_eq_base_lt_shift (hmix : ¬ L.μ.case.IsMixed) (s t : ℕ) (n : ℤ)
    (hn : n < (s : ℤ) + L.μ.period.toNat) :
    alphabet ((landingNeutralP L : PowerSeries (CoordField (LandingCoords L))) *
        landingBaseGinv (L := L) s t) n = landingBaseAlphabet L s t n := by
  unfold alphabet landingBaseAlphabet chartAlphabet
  by_cases h0 : n < 0
  · simp [h0, not_le.mpr h0]
  · rw [if_pos (not_lt.mp h0), if_neg h0, landingBaseGinv]
    refine coeff_mul_inv_congr (m := s + L.μ.period.toNat) (fun e he => ?_) (fun e he => rfl) _
      (by omega)
    have hz := coeff_returnedShift_lt (K := CoordField (LandingCoords L)) L.M L.μ.period.toNat s
      (landingR L) (n := e) (by omega)
    rw [Polynomial.coeff_coe] at hz
    rw [Polynomial.coeff_coe, Polynomial.coeff_coe, landingBaseP_eq_neutral L s hmix,
      Polynomial.coeff_add, hz]
    ring

end SkewRibbonRecognition.Comparison
