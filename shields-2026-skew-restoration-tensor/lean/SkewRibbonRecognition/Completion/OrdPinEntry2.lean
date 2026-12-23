-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdPinEntry2.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdPinEntry2.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdPinEntry2.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.OrdPinEntry1
import SkewRibbonRecognition.Completion.OrdPinPsi
import SkewRibbonRecognition.Cofaces.PhaseSumHomogeneity

/-!
# `φ` carries the dual coframe to the numerator of the rotation

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`: step 2 of the per-entry
identity.  A field homomorphism commutes with the coframe `cfK`, and under `φ` the dual alphabet is
`h_0⁻¹ ψ(e_m)`, so `φ(cf†_x) = (-1)^{N-x} P^{rot}_{N-x}` over the neutral alphabet.

* `cfK_map`, `phi_dualCf`.

Hypotheses: `phi_dualCf` takes `hR` (the corner determinant of `rotate J` at the neutral alphabet).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix

section Map

variable {K K' : Type*} [Field K] [Field K'] (f : K →+* K') (hk : ℤ → K) {n : ℕ}

theorem cfK_map (P : Profile n) (x : ℤ) :
    f (cfK hk P x) = cfK (fun m => f (hk m)) P x := by
  classical
  unfold cfK
  by_cases h0 : x = P.xi 0
  · simp [h0]
  · by_cases hx : ∃ j : Fin n, P.xi j.succ = x
    · simp only [h0, hx, if_false, dif_pos]
      exact cofaceGK_map f hk _ _
    · simp [h0, hx]

end Map

section Phi

variable {L : LandingData}

/-- **`φ` carries the dual coframe to the numerator of the rotation**, over the neutral alphabet. -/
theorem phi_dualCf (hW : L.μ.W.Nonempty) {s t : ℕ} (hca : L.μ.case = .a)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ))
    (hR : neutralPsi L s t (SkewGluing.jtMatrix
      (properRows (cellProfile (SkewGluing.rotate L.μ.E)).2)
      (properCols (cellProfile (SkewGluing.rotate L.μ.E)).2)).det ≠ 0)
    (x : ℤ) (hx0 : 0 < x) (hx : x ≤ (span L.μ.E : ℤ)) :
    phiAnti hW s t (dualCf hW s t x) =
      (-1) ^ (((span L.μ.E : ℤ) - x).toNat) *
        cofacePK (fun m => neutralPsi L s t (hh m))
          (cellProfile (SkewGluing.rotate L.μ.E)).2 (((span L.μ.E : ℤ) - x).toNat : ℤ) := by
  have hJ : IsConnectedSkew L.μ.E := L.legal.1.1
  have hc : (alphaOf (landingNeutralP L) (landingBaseG L s t) 0) ≠ 0 := by
    rw [alphaOf_zero _ _ (coeff_zero_landingNeutralP_ne_zero L)
      (coeff_zero_landingBaseG_ne_zero s t)]
    exact mul_ne_zero (coeff_zero_landingNeutralP_ne_zero L)
      (inv_ne_zero (coeff_zero_landingBaseG_ne_zero s t))
  unfold dualCf
  rw [cfK_map]
  have e : (fun m => phiAnti hW s t (dualAlphabet hW s t m)) =
      fun m => (alphaOf (landingNeutralP L) (landingBaseG L s t) 0)⁻¹ *
        (neutralPsi L s t) (schurInvolution (hh m)) := funext (phi_dualAlphabet hW hca hph)
  rw [e, cfK_smul _ _ (inv_ne_zero hc)]
  have := cfK_dual_spec_of_omega hJ (omegaDetDual hJ) x hx0 hx (neutralPsi L s t) hR
  exact this

end Phi

end SkewRibbonRecognition
