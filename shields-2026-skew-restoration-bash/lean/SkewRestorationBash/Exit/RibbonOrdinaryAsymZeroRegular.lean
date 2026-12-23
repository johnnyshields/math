/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymLowerBoard
import SkewRestorationBash.OrdinaryRemotePoleValues

/-!
# Regularity of the normalized zero reference at the pole

For a native reading of the physical raw matrix whose gauge is affine in the pole variable with
lower-field center and slope, and whose zero board omits the initial column or the terminal row,
the normalized zero reference is the image of a polynomial matrix over the lower field in the pole
variable, and so has a regular value at the pole.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial
open SkewAreaInduction (PhysicalCoframeField physicalCoframeLetters)

variable {w : ℕ}
local notation "Kp" => PhysicalCoframeField
local notation "Low" => markedCapLowerField w

/-- Regularity of the normalized zero reference of a reading with lower-field center and slope,
when the zero board omits the corner. -/
theorem normalized_zero_regular_of_missing_extreme (hw : 0 < w) (α : Low)
    (A : OrdinaryBalancedReading (rawBeforePole w : Matrix (Fin (w + 1)) (Fin (w + 1)) Kp)
      (ordinaryBalancedRaw w α))
    (hmiss : (0 : Fin (w + 1)) ∉ A.zero.cols ∨ Fin.last w ∉ A.zero.rows)
    (c s : PowerSeries Low) (hc : A.center = c.map (algebraMap Low Kp))
    (hs : A.slope = s.map (algebraMap Low Kp)) :
    ∃ Z₀ : Matrix (Fin (w + 1)) (Fin (w + 1)) Low,
      RemoteMatrixValue (markedCapRawEval w) α (A.normalized A.zero.physicalInverse) Z₀ := by
  let φ : Low →+* Kp := algebraMap Low Kp
  let e := markedCapRawEval w
  have hφ : ∀ l, e (C l) = φ l := fun l => by simp [e, markedCapRawEval, φ]
  have hχ : e (X - C α) = ordinaryBalancedRaw w α := by
    simp [e, markedCapRawEval, ordinaryBalancedRaw]
  have hχα : e (X - C α) ≠ 0 :=
    (map_ne_zero_iff e (marked_cap_raw_eval_injective hw)).mpr (Polynomial.X_sub_C_ne_zero α)
  have hφinj : Function.Injective φ := RingHom.injective φ
  have hc1 : PowerSeries.constantCoeff c = 1 := by
    have h := A.unit_center
    rw [hc, constantCoeff_map'] at h
    exact hφinj (by rw [h, map_one])
  have hg : (A.gauge : PowerSeries Kp) = c.map φ + PowerSeries.C (e (X - C α)) * s.map φ := by
    rw [A.affine, hc, hs, hχ]
  obtain ⟨P₀, hP₀⟩ := board_physicalInverse_lower A.zero hmiss
  have hmapC : (P₀.map (C : Low →+* Low[X])).map e = P₀.map φ := by
    rw [Matrix.map_map]
    congr 1
    funext l
    exact hφ l
  obtain ⟨N, hN⟩ := normalizedInverse_affine_gauge e φ hφ α c s hc1 A.gauge A.unit_gauge hg hχα
    hφinj (P₀.map (C : Low →+* Low[X]))
  rw [hmapC, ← hP₀] at hN
  exact ⟨N.map (evalRingHom α), RemoteMatrixValue.of_exact N hN.symm rfl⟩

end SkewRestorationBash
