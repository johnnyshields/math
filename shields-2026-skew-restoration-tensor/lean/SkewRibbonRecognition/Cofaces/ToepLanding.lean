-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepLanding.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepLanding.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepLanding.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepLeftCoframe
import SkewRibbonRecognition.Cofaces.LandingF1Ord

/-!
# The Toeplitz left coframe at the listings of a landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`: the native row
and column sets `B₊ ⊔ B₋ = X_J ∩ (0, r)` and `C₊ ⊔ C₋ = (Y_J ∩ [0, r)) \\ {t}` of the ordinary
two-copy order are the images of the increasing listings `listOf (landingRows L)` and
`listOf (landingColsOrd L t)` of a landing, so `toep_left_coframe` applies to them.

* `ordBpm_mem_iff`, `ordCpm_mem_iff`: the native sets by membership in `β_X`, `β_Y`.
* `toep_left_coframe_landing`: `toep_left_coframe` at the landing listings.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

section Sets

variable {μ : MarkedInner} {s t : ℤ} (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a)
  (hph : μ.IsPhases s t)
include hμ hW hca hph

theorem ordBpm_mem_iff (x : ℤ) :
    x ∈ ordBp μ ∪ ordBm μ ↔ x ∈ betaX μ.E ∧ 0 < x ∧ x < μ.period := by
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hμ hW hca hph
  rw [Finset.mem_union, mem_ordBp, mem_ordBm, mem_betaX_iff_Xw hμ.1.1]
  omega

theorem ordCpm_mem_iff (x : ℤ) :
    x ∈ ordCp μ t ∪ ordCm μ ↔ x ∈ betaY μ.E ∧ 0 ≤ x ∧ x < μ.period ∧ x ≠ t := by
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hμ hW hca hph
  rw [Finset.mem_union, mem_ordCp, mem_ordCm, mem_betaY_iff_Yw hμ.1.1]
  omega

end Sets

section Landing

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) {s t : ℤ}
  (hph : L.μ.IsPhases s t)
include hc hW hph

/-- **`toep_left_coframe` at the listings of a landing.** -/
theorem toep_left_coframe_landing {k : ℕ} (hk : (landingRows L).card = k) :
    toepNorm L.μ s (listOf (landingRows L) k) (listOf (landingColsOrd L t.toNat) k) ≠ 0 ∧
      toepNorm L.μ s (listOf (landingRows L) k) (listOf (landingColsOrd L t.toNat) k) *
        mixedGt (SkewGluing.rotate (twoCopy L.μ)) (L.μ.widthZ - s) = 1 ∧
      ∀ b ∈ ordBm L.μ, mixedGt (SkewGluing.rotate (twoCopy L.μ))
          (2 * L.μ.period + L.μ.width - b) =
        -toepEll L.μ s (listOf (landingRows L) k) (listOf (landingColsOrd L t.toNat) k) b 2 /
          toepNorm L.μ s (listOf (landingRows L) k) (listOf (landingColsOrd L t.toNat) k) := by
  have hl : L.μ.IsLegal := L.legal
  have hcard : (landingColsOrd L t.toNat).card = k := hk ▸ landing_lists_card hc hW hph
  refine toep_left_coframe hl hW hc hph _ _ (listOf_injective _ hk) ?_ ?_
  · ext x
    rw [mem_image_listOf _ hk, landingRows_eq L, ordBpm_mem_iff hl hW hc hph]
    unfold nativeRows
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, betaX_pos h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  · ext y
    rw [mem_image_listOf _ hcard, landingColsOrd_eq_f1 hc hW hph, ordCpm_mem_iff hl hW hc hph]
    unfold nativeCols
    simp only [Finset.mem_erase, Finset.mem_filter]
    constructor
    · rintro ⟨hyt, hy, hyr⟩
      exact ⟨hy, ((mem_betaY_iff_Yw hl.1.1 y).1 hy).1, hyr, hyt⟩
    · rintro ⟨hy, -, hyr, hyt⟩
      exact ⟨hyt, hy, hyr⟩

end Landing

end SkewRibbonRecognition
