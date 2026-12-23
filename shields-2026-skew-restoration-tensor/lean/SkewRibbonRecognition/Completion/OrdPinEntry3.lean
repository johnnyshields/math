-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdPinEntry3.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdPinEntry3.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdPinEntry3.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.OrdPinEntry3b
import SkewRibbonRecognition.Completion.JNeutralLeftRecord
import SkewRibbonRecognition.Comparison.SplLambdaOne
import SkewRibbonRecognition.Cofaces.LandingListFlags

/-!
# The neutral first response of `L` at a numerator row, at phases `(v, 0)`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:first-response`: step 3 of the per-entry
identity, in the template case of contacts `(v, 0)`.  The numerator entry of the neutral first
response is `-cf_{p-δ}` over the neutral alphabet.

* `NeutralDualInputs`, `landingF₁N_inl_cf`.

Hypotheses: `NeutralDualInputs` (= `DualDetInputs`); `D₀` invertible is `neutral_blockZero_det_ne_zero`
and the corner determinant of `J`'s rotated profile follows from `hR` (`hdetTJ_of_hR`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

variable {L : LandingData}

/-- The named inputs of the neutral per-entry identity: the dual inputs.  The block determinant
`D₀` and the corner determinant of `J` itself are theorems. -/
abbrev NeutralDualInputs (hW : L.μ.W.Nonempty) (s t : ℕ) : Prop := DualDetInputs hW s t

/-- **The numerator entry of the neutral first response is `-cf_{p-δ}`**, at phases `(v, 0)`. -/
theorem landingF₁N_inl_cf (hW : L.μ.W.Nonempty) {s t : ℕ} (hca : L.μ.case = .a)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (ht : t = 0) (hsv : (s : ℤ) = L.μ.width)
    (hin : NeutralDualInputs hW s t) (σ : Fin (landingRows L).card)
    (p : OutsideP L.μ.E L.μ.width) :
    landingF₁N L s t σ (.inl p) =
      -cfK (chartAlphabet (landingNeutralP L) (landingBaseG L s t))
        (cellProfile L.μ.E).2 (p.val - L.δ) := by
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hBi, hCi, hB, hC⟩ := landing_list_flags hca hW hph
  rw [landingF₁N_inl]
  simp only [Int.toNat_natCast] at hBi hCi hB hC
  exact lambda_order_one_ordinary_det (chartAlphabet (landingNeutralP L) (landingBaseG L s t))
    (fun m hm => by unfold chartAlphabet; simp [hm]) hl hW hca hph
    (by exact_mod_cast ht) hsv _ _ hBi hCi hB hC (neutral_blockZero_det_ne_zero hca hW hph _ _ hBi hCi hB hC) (hdetTJ_of_hR hW hca hph hin) _

end SkewRibbonRecognition
