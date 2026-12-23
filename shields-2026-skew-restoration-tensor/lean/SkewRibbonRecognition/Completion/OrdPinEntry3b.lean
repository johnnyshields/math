-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdPinEntry3b.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdPinEntry3b.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdPinEntry3b.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.OrdPinEntry2

/-!
# The two corner determinants coincide

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`: the profile of `rotate J` is
the rotation of the profile of `J` (`cellProfile_rotate`), so the corner determinant `hR` of
`DualDetInputs` is the corner determinant of `J`'s rotated profile, up to the scaling by
`h_0` between the letters `ψ(h_m)` and the alphabet.  Hence `hdetTJ` follows from `hR`.

* `hdetTJ_of_hR`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

variable {L : LandingData}

theorem jtK_det_scale {K : Type*} [Field K] (hk : ℤ → K) (c : K) {k : ℕ} (ξ ζ : Fin k → ℤ) :
    (jtK (fun m => c * hk m) ξ ζ).det = c ^ k * (jtK hk ξ ζ).det := by
  rw [jtK_smul, Matrix.det_smul]; simp

/-- **`hdetTJ` from `hR`.** -/
theorem hdetTJ_of_hR (hW : L.μ.W.Nonempty) {s t : ℕ} (hca : L.μ.case = .a)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ))
    (hin : DualDetInputs hW s t) :
    (jtK (chartAlphabet (landingNeutralP L) (landingBaseG L s t))
      (properRows (cellProfile L.μ.E).2.rotate) (properCols (cellProfile L.μ.E).2.rotate)).det
      ≠ 0 := by
  haveI : CharZero (CoordField (LandingCoords L)) := charZero_coordField _
  have hJ : IsConnectedSkew L.μ.E := L.legal.1.1
  have hc : (alphaOf (landingNeutralP L) (landingBaseG L s t) 0) ≠ 0 := by
    rw [alphaOf_zero _ _ (coeff_zero_landingNeutralP_ne_zero L)
      (coeff_zero_landingBaseG_ne_zero s t)]
    exact mul_ne_zero (coeff_zero_landingNeutralP_ne_zero L)
      (inv_ne_zero (coeff_zero_landingBaseG_ne_zero s t))
  have hneg : ∀ m < 0, alphaOf (landingNeutralP L) (landingBaseG L s t) m = 0 :=
    fun m hm => by simp [alphaOf, hm]
  have hrot := cellProfile_rotate hJ
  have hR := hin.hR
  rw [hrot] at hR
  intro h0
  apply hR
  have e : (fun m => neutralPsi L s t (hh m)) =
      fun m => (alphaOf (landingNeutralP L) (landingBaseG L s t) 0)⁻¹ *
        alphaOf (landingNeutralP L) (landingBaseG L s t) m := by
    funext m; unfold neutralPsi; rw [alphaPsi_hh _ hneg hc, div_eq_inv_mul]
  have e2 : (neutralPsi L s t) (SkewGluing.jtMatrix (properRows (cellProfile L.μ.E).2.rotate)
      (properCols (cellProfile L.μ.E).2.rotate)).det =
      (jtK (fun m => neutralPsi L s t (hh m)) (properRows (cellProfile L.μ.E).2.rotate)
        (properCols (cellProfile L.μ.E).2.rotate)).det := by
    rw [RingHom.map_det]; congr 1
  show (neutralPsi L s t) (SkewGluing.jtMatrix (properRows (cellProfile L.μ.E).2.rotate)
      (properCols (cellProfile L.μ.E).2.rotate)).det = 0
  have h0' : (jtK (alphaOf (landingNeutralP L) (landingBaseG L s t))
      (properRows (cellProfile L.μ.E).2.rotate) (properCols (cellProfile L.μ.E).2.rotate)).det = 0 := h0
  rw [e2, e, jtK_det_scale, h0', mul_zero]

end SkewRibbonRecognition
