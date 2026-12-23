-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedWholeUnits.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedWholeUnits.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedWholeUnits.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedClipSupport
import SkewRibbonRecognition.Comparison.LandingMixed5Units
import SkewRibbonRecognition.Comparison.LandingMixed4Currents

/-!
# The whole mixed alphabet agrees with the neutral one below the period

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet`: the alphabet of the
whole mixed chart, with every returned monomial present, agrees with the grade-zero alphabet
through degree `r - 1`, because the returned shift starts at `z^{s+r}`.  Hence the fixed block and
the actual baseline of the whole chart are invertible exactly as the neutral ones.

* `wholeH_agree`, `mixed_whole_units`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints

variable {L : LandingData}

local notation "F" => CoordField (LandingCoords L)

/-- The series of the whole mixed chart. -/
noncomputable def wholeH (L : LandingData) (s t : ℕ) : PowerSeries (CoordField (LandingCoords L)) :=
  ((landingBaseP L s : Polynomial (CoordField (LandingCoords L))) :
    PowerSeries (CoordField (LandingCoords L))) * landingBaseGinv s t

theorem wholeH_agree (hc : L.μ.case = .d) (s t : ℕ) (n : ℕ) (hn : n < L.μ.period.toNat) :
    coeff n (wholeH L s t) = coeff n (mixedNeutralH L t) := by
  have hr0 : L.μ.period.toNat = L.μ.period.toNat := rfl
  have hGi := landingBaseGinv_mul (L := L) s t
  have hgi := mixedGinv_mul (L := L) t
  set sh : F⟦X⟧ := ((returnedShift L.M L.μ.period.toNat s (landingR L) : Polynomial F) : F⟦X⟧)
    with hsh
  have hG : ((landingBaseG L s t : Polynomial F) : F⟦X⟧) =
      ((baseGPoly L (landingX L) t : Polynomial F) : F⟦X⟧) - sh := by
    rw [landingBaseG_eq_mixed s t (isMixed_of_d hc), Polynomial.coe_sub]
  have hP : ((landingBaseP L s : Polynomial F) : F⟦X⟧) = (landingNeutralP L : F⟦X⟧) := by
    rw [landingBaseP_eq_mixed s (isMixed_of_d hc)]
  have hdiff : wholeH L s t - mixedNeutralH L t =
      sh * ((landingNeutralP L : F⟦X⟧) * landingBaseGinv s t * mixedGinv L t) := by
    unfold wholeH mixedNeutralH
    rw [hP]
    have e : mixedGinv L t = ((baseGPoly L (landingX L) t : Polynomial F) : F⟦X⟧)⁻¹ := rfl
    rw [← e]
    set g0 : F⟦X⟧ := ((baseGPoly L (landingX L) t : Polynomial F) : F⟦X⟧)
    set G : F⟦X⟧ := ((landingBaseG L s t : Polynomial F) : F⟦X⟧)
    have h1 : landingBaseGinv s t * G = 1 := hGi
    have h2 : mixedGinv L t * g0 = 1 := hgi
    have : landingBaseGinv s t - mixedGinv L t = sh * (landingBaseGinv s t * mixedGinv L t) := by
      have hG' : G = g0 - sh := hG
      calc landingBaseGinv s t - mixedGinv L t
          = landingBaseGinv s t * (mixedGinv L t * g0) - (landingBaseGinv s t * G) * mixedGinv L t
            := by rw [h2, h1]; ring
        _ = sh * (landingBaseGinv s t * mixedGinv L t) := by rw [hG']; ring
    calc (landingNeutralP L : F⟦X⟧) * landingBaseGinv s t - (landingNeutralP L : F⟦X⟧) * mixedGinv L t
        = (landingNeutralP L : F⟦X⟧) * (landingBaseGinv s t - mixedGinv L t) := by ring
      _ = _ := by rw [this]; ring
  have hz : coeff n (wholeH L s t - mixedNeutralH L t) = 0 := by
    rw [hdiff]
    refine coeff_mul_lt_of_coeff_lt sh _ (N := s + L.μ.period.toNat) (fun i hi => ?_) (by omega)
    rw [hsh, Polynomial.coeff_coe]
    exact_mod_cast (by
      have := coeff_returnedShift_lt L.M L.μ.period.toNat s (landingR L) (n := i) hi
      rwa [Polynomial.coeff_coe] at this)
  rw [map_sub] at hz
  exact sub_eq_zero.mp hz

/-- **`hDu` and `hD` for the whole mixed chart** at the native lists. -/
theorem mixed_whole_units (hc : L.μ.case = .d) {s t : ℕ} (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) :
    IsUnit (fixedBlock (alphabet (wholeH L s t)) L.μ.period.toNat
      (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ))).det ∧
    IsUnit (actualFixed (wholeH L s t) L.M L.μ.period.toNat L.μ.width (natRows L)
      (natColsMix L s t)).det := by
  obtain ⟨hDu₀, hD₀⟩ := mixed_landing_units (L := L) hc hph
  have nl := mixedListFacts hc hph
  obtain ⟨hr1, hspan⟩ := period_span L.legal
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  obtain ⟨hB, -⟩ := mixed_flags_of_lists hc hph hrz.symm.symm rfl (natRows L) (natColsMix L s t)
    nl.hρ nl.hκ
  have hH := fun n hn => wholeH_agree hc s t n hn
  exact ⟨fixedBlock_isUnit_congr _ _ _ _ _ hB hH hDu₀, by
    rw [actualFixed_det_congr _ _ _ _ _ _ _ hB hH]; exact hD₀⟩

end SkewRibbonRecognition.Comparison
