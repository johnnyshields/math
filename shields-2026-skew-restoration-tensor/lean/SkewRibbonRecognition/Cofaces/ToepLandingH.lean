-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepLandingH.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepLandingH.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepLandingH.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepAlphabet
import SkewRibbonRecognition.Cofaces.LandingListFlags

/-!
# The Toeplitz left coframe of an alphabet at the listings of a landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`:
`toep_left_coframe_h` at the increasing listings of the landing's rows and columns.

* `toep_left_coframe_landing_h`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewCofactorIndependence
  SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap Matrix

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) {s t : ℤ}
  (hph : L.μ.IsPhases s t)
include hc hW hph

theorem toep_left_coframe_landing_h (h : ℤ → FractionRing Lambda)
    (hag : ∀ m, m ≤ 2 * L.μ.period + L.μ.width → h m = letterOf Endpoints.fracLetters m) :
    toepNormOf L.μ s (toepEllH h L.μ s (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t.toNat) (landingRows L).card)) ≠ 0 ∧
      toepNormOf L.μ s (toepEllH h L.μ s (listOf (landingRows L) (landingRows L).card)
          (listOf (landingColsOrd L t.toNat) (landingRows L).card)) *
        mixedGt (SkewGluing.rotate (twoCopy L.μ)) (L.μ.widthZ - s) = 1 ∧
      ∀ b ∈ ordBm L.μ, mixedGt (SkewGluing.rotate (twoCopy L.μ))
          (2 * L.μ.period + L.μ.width - b) =
        -toepEllH h L.μ s (listOf (landingRows L) (landingRows L).card)
            (listOf (landingColsOrd L t.toNat) (landingRows L).card) b 2 /
          toepNormOf L.μ s (toepEllH h L.μ s (listOf (landingRows L) (landingRows L).card)
            (listOf (landingColsOrd L t.toNat) (landingRows L).card)) := by
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hBi, hCi, hB, hC⟩ := landing_list_flags hc hW hph
  exact toep_left_coframe_h hl hW hc hph h hag _ _ hBi
    (Finset.ext fun x => (hB x).trans (ordBpm_mem_iff hl hW hc hph x).symm)
    (Finset.ext fun x => (hC x).trans (ordCpm_mem_iff hl hW hc hph x).symm)

end SkewRibbonRecognition
