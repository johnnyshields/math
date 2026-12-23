/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.LandingListFlags
import SkewRibbonRecognition.Cofaces.LandingF1OrdH
import SkewRibbonRecognition.Cofaces.RowRecordGenH

/-!
# The listings of a landing satisfy the flag hypotheses, at phases of either kind

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`:
`landing_list_flags` and `blockZero_hΛ_det_ne_zero` for phases of either kind (`HasPhases`), the
empty finer included.

* `landing_list_flagsH`, `blockZero_hΛ_det_ne_zeroH`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

variable {L : LandingData} (hc : L.μ.case = .a) {s t : ℤ}
  (hph : L.μ.HasPhases s t)
include hc hph

theorem landing_list_flagsH :
    Function.Injective (listOf (landingRows L) (landingRows L).card) ∧
    Function.Injective (listOf (landingColsOrd L t.toNat) (landingRows L).card) ∧
    (∀ x, x ∈ Finset.univ.image (listOf (landingRows L) (landingRows L).card) ↔
      x ∈ betaX L.μ.E ∧ 0 < x ∧ x < L.μ.period) ∧
    (∀ y, y ∈ Finset.univ.image (listOf (landingColsOrd L t.toNat) (landingRows L).card) ↔
      y ∈ betaY L.μ.E ∧ 0 ≤ y ∧ y < L.μ.period ∧ y ≠ t) := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  have hcard := landing_lists_cardH hc hph
  refine ⟨listOf_injective _ rfl, listOf_injective _ hcard, fun x => ?_, fun y => ?_⟩
  · rw [mem_image_listOf _ rfl, landingRows_eq L]
    unfold nativeRows
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, betaX_pos h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  · rw [mem_image_listOf _ hcard, landingColsOrd_eq_f1H hc hph]
    unfold nativeCols
    simp only [Finset.mem_erase, Finset.mem_filter]
    constructor
    · rintro ⟨hyt, hy, hyr⟩
      exact ⟨hy, ((mem_betaY_iff_Yw hJ y).1 hy).1, hyr, hyt⟩
    · rintro ⟨hy, -, hyr, hyt⟩
      exact ⟨hyt, hy, hyr⟩

theorem blockZero_hΛ_det_ne_zeroH :
    (blockZero hΛ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t.toNat) (landingRows L).card)).det ≠ 0 := by
  obtain ⟨hBi, hCi, hB, hC⟩ := landing_list_flagsH hc hph
  exact ordinary_blockZero_det_ne_zero_genH hΛ
    (fun {k} {ξ ζ} hξ hζ hle => by rw [jtK_hΛ_eq_jtF]; exact det_jtF_ne_zero hξ hζ hle)
    L.legal hc hph _ _ hBi hCi hB hC

end SkewRibbonRecognition
