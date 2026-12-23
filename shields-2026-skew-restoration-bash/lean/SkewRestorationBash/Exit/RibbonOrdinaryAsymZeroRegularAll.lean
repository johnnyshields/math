/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymCutBoard
import SkewRestorationBash.Exit.RibbonOrdinaryAsymZeroRegular
import SkewRestorationBash.Exit.RibbonOrdinaryAsymAllocation

/-!
# Regularity of the normalized zero reference, all nonspanning cases

The zero board of a native reading omits the initial column, omits the terminal row, or has a
square cut.  In each case its physical inverse is the image of a polynomial matrix in the pole
variable, and normalizing by the affine cap gauge keeps it polynomial.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial
open SkewAreaInduction (PhysicalCoframeField physicalCoframeLetters)

variable {w : ℕ}
local notation "Kp" => PhysicalCoframeField
local notation "Low" => markedCapLowerField w

/-- The mapped cap center is the image of the cap polynomial. -/
theorem ordinaryMappedCapCenter_eq (D : SkewGluing.Diagram) (α : Low) :
    ordinaryMappedCapCenter D w α =
      ((directedMarkedCapCenter D w α : Polynomial Low) : PowerSeries Low).map
        (algebraMap Low Kp) := by
  ext n
  simp [ordinaryMappedCapCenter, PowerSeries.coeff_map, Polynomial.coeff_coe,
    Polynomial.coeff_map]

/-- The mapped cap slope is the image of the cap polynomial. -/
theorem ordinaryMappedCapSlope_eq (D : SkewGluing.Diagram) :
    ordinaryMappedCapSlope D w =
      ((directedMarkedCapSlope D w : Polynomial Low) : PowerSeries Low).map
        (algebraMap Low Kp) := by
  ext n
  simp [ordinaryMappedCapSlope, PowerSeries.coeff_map, Polynomial.coeff_coe,
    Polynomial.coeff_map]

/-- The normalized zero reference of a nonspanning reading with lower-field center and slope is
regular at the pole. -/
theorem normalized_zero_regular (hw : 0 < w) (α : Low)
    (A : OrdinaryBalancedReading (rawBeforePole w : Matrix (Fin (w + 1)) (Fin (w + 1)) Kp)
      (ordinaryBalancedRaw w α))
    (c s : PowerSeries Low) (hc : A.center = c.map (algebraMap Low Kp))
    (hs : A.slope = s.map (algebraMap Low Kp)) :
    ∃ Z₀ : Matrix (Fin (w + 1)) (Fin (w + 1)) Low,
      RemoteMatrixValue (markedCapRawEval w) α (A.normalized A.zero.physicalInverse) Z₀ := by
  rcases A.nonspanning with h | h | h
  · exact normalized_zero_regular_of_missing_extreme hw α A (Or.inl h) c s hc hs
  · exact normalized_zero_regular_of_missing_extreme hw α A (Or.inr h) c s hc hs
  · let φ : Low →+* Kp := algebraMap Low Kp
    let e := markedCapRawEval w
    have hφ : ∀ l, e (C l) = φ l := fun l => by simp [e, markedCapRawEval, φ]
    have hχ : e (X - C α) = ordinaryBalancedRaw w α := by
      simp [e, markedCapRawEval, ordinaryBalancedRaw]
    have hχα : e (X - C α) ≠ 0 :=
      (map_ne_zero_iff e (marked_cap_raw_eval_injective hw)).mpr (Polynomial.X_sub_C_ne_zero α)
    have hc1 : PowerSeries.constantCoeff c = 1 := by
      have h' := A.unit_center
      rw [hc, constantCoeff_map'] at h'
      exact (RingHom.injective φ) (by rw [h', map_one])
    have hg : (A.gauge : PowerSeries Kp) =
        c.map φ + PowerSeries.C (e (X - C α)) * s.map φ := by
      rw [A.affine, hc, hs, hχ]
    obtain ⟨Ph, hPh⟩ := board_physicalInverse_polynomial_of_cut A.zero h
    obtain ⟨N, hN⟩ := normalizedInverse_affine_gauge e φ hφ α c s hc1 A.gauge A.unit_gauge hg hχα
      (RingHom.injective φ) Ph
    rw [← hPh] at hN
    exact ⟨N.map (evalRingHom α), RemoteMatrixValue.of_exact N hN.symm rfl⟩

/-- The `NormalizedZeroRegular` statement, for every nonspanning reading of an actual cap. -/
theorem normalizedZeroRegular_of_cap (hw : 0 < w) (D : SkewGluing.Diagram) (α : Low)
    (A : OrdinaryBalancedReading (rawBeforePole w : Matrix (Fin (w + 1)) (Fin (w + 1)) Kp)
      (ordinaryBalancedRaw w α))
    (hc : A.center = ordinaryMappedCapCenter D w α)
    (hs : A.slope = ordinaryMappedCapSlope D w) :
    NormalizedZeroRegular D α A hc hs :=
  normalized_zero_regular hw α A _ _ (hc.trans (ordinaryMappedCapCenter_eq D α))
    (hs.trans (ordinaryMappedCapSlope_eq D))

end SkewRestorationBash
