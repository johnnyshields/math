-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/ChartLandingDuality.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/ChartLandingDuality.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/ChartLandingDuality.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.ChartZeroOrd
import SkewRibbonRecognition.Cofaces.LandingF1Ord

/-!
# The endpoint duality from `ph:row-value` at a landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-splice`): the `n = 0` case of `ph:row-value`
(`landingRowValue`) at an ordinary landing with contact phases `(s, t) = (v, 0)` gives
`w ∈ X_J ↔ δ ∈ Y_J`, by the nonvanishing of the left coframe at the rows of `J` and of the chart
denominator at the columns of `J`.

* `landing_endpoint_duality`: the statement.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

section Landing

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty)
  (hph : L.μ.IsPhases (L.μ.width : ℤ) 0)
include hc hW hph

set_option maxHeartbeats 800000 in
-- the landing lists and the chart transfer need the larger budget
/-- **The endpoint duality at a landing.**  `ph:row-value` at the contact phases `(v, 0)` gives
`w ∈ X_J ↔ δ ∈ Y_J` for the original upper width `0 < w < v`. -/
theorem landing_endpoint_duality (hRV : landingRowValue L L.μ.width 0) (hw0 : 0 < (L.w : ℤ))
    (hwv : (L.w : ℤ) < L.μ.width) :
    (L.w : ℤ) ∈ betaX L.μ.E ↔ L.δ ∈ betaY L.μ.E := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hl hW hc hph
  have hcard := landing_lists_card (L := L) (t := 0) hc hW hph
  set B₀ := listOf (landingRows L) (landingRows L).card with hB₀
  set C₀ := listOf (landingColsOrd L (0 : ℤ).toNat) (landingRows L).card with hC₀
  have hBi : Function.Injective B₀ := listOf_injective _ rfl
  have hCi : Function.Injective C₀ := listOf_injective _ hcard
  have hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX L.μ.E ∧ 0 < x ∧ x < L.μ.period := fun x => by
    rw [hB₀, mem_image_listOf _ rfl, landingRows_eq L]
    unfold nativeRows
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, betaX_pos h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have hC : ∀ y, y ∈ Finset.univ.image C₀ ↔
      y ∈ betaY L.μ.E ∧ 0 ≤ y ∧ y < L.μ.period ∧ y ≠ 0 := fun y => by
    rw [hC₀, mem_image_listOf _ hcard, landingColsOrd_eq_f1 hc hW hph]
    unfold nativeCols
    simp only [Finset.mem_erase, Finset.mem_filter]
    constructor
    · rintro ⟨hyt, hy, hyr⟩
      exact ⟨hy, ((mem_betaY_iff_Yw hJ y).1 hy).1, hyr, hyt⟩
    · rintro ⟨hy, -, hyr, hyt⟩
      exact ⟨hyt, hy, hyr⟩
  have h0 := landingRowValue_zero hRV
  have hδ : ¬ ((L.μ.width : ℤ) < L.δ) := by unfold LandingData.δ; omega
  simp only [if_neg hδ, zero_mul, zero_sub, Nat.cast_zero, neg_zero] at h0
  have hδ0 : (0 : ℤ) ≤ L.δ := by unfold LandingData.δ; omega
  rw [if_pos (by omega)] at h0
  simp only [zero_add, add_zero] at h0
  have hβ : (L.μ.width : ℤ) - L.δ = L.w := by unfold LandingData.δ; ring
  rw [hβ] at h0
  have hδw : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have := chartBase_endpoint_duality (L := L) (s := (L.μ.width : ℤ)) (t := 0) hc hW hph B₀ C₀
    hBi hCi hB hC (w := L.w) hw0 hwv rfl rfl (by simpa [hδw, hB₀, hC₀] using h0)
  rwa [← hδw] at this

end Landing

end SkewRibbonRecognition
