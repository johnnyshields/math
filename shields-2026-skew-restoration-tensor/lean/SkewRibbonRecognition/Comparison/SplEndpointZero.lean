-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplEndpointZero.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplEndpointZero.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplEndpointZero.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplRowValueProp
import SkewRibbonRecognition.Endpoints.ChartLandingDuality

/-!
# The endpoint duality from the `n = 0` row value alone

`landing_endpoint_duality` takes the whole `landingRowValue`, but consumes only its `n = 0`
coefficient (`landingRowValue_zero`).  `RowValueZero` is that coefficient as a Prop;
`rowValueZero_of_record` produces it from the single record identity
`T_0(H_R) = -fineMap(G'_{-τ r + δ + t})`, which the `τ = 0` row-value chain proves without the top
order; `landing_endpoint_duality_of_zero` is the duality from it.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- The `n = 0` coefficient of `ph:row-value` at a landing. -/
def RowValueZero (L : LandingData) (s t : ℕ) : Prop :=
  PowerSeries.coeff 0 (rowRecordAt (landingBaseAlphabet L s t) L.μ.period.toNat s
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t) (landingRows L).card)
        ((s : ℤ) - L.δ + (if (s : ℤ) < L.δ then 1 else 0) * L.μ.period.toNat)) =
      -(if 0 ≤ (((0 : ℕ) : ℤ) - (if (s : ℤ) < L.δ then 1 else 0)) * L.μ.period.toNat + L.δ + t then
        (landingBaseG L s t).coeff
          (Int.toNat ((((0 : ℕ) : ℤ) - (if (s : ℤ) < L.δ then 1 else 0)) * L.μ.period.toNat
            + L.δ + t)) else 0)

theorem rowValueZero_of_landingRowValue {L : LandingData} {s t : ℕ} (h : landingRowValue L s t) :
    RowValueZero L s t := landingRowValue_zero h

/-- **`RowValueZero` from the order-zero row record.** -/
theorem rowValueZero_of_record {L : LandingData} {s t : ℕ} (hmix : ¬ L.μ.case.IsMixed)
    (B₀ C₀ : Fin (landingRows L).card → ℕ)
    (hB : (fun b => (B₀ b : ℤ)) = listOf (landingRows L) (landingRows L).card)
    (hC : (fun c => (C₀ c : ℤ)) = listOf (landingColsOrd L t) (landingRows L).card)
    (β : ℕ) (hβ : (β : ℤ) = (s : ℤ) - L.δ + (if (s : ℤ) < L.δ then 1 else 0) *
      L.μ.period.toNat)
    (hRec : landingRecord L s t L.μ.period.toNat B₀ C₀ β 0
        = -fineMap L (fineGz L t ((((0 : ℕ) : ℤ) - (if (s : ℤ) < L.δ then 1 else 0)) *
            L.μ.period.toNat + L.δ + t))) :
    RowValueZero L s t := by
  unfold RowValueZero
  unfold landingRecord at hRec
  rw [hB, hC, hβ] at hRec
  rw [hRec, fineMap_fineGz (s := s) hmix]

section Landing

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty)
  (hph : L.μ.IsPhases (L.μ.width : ℤ) 0)
include hc hW hph

set_option maxHeartbeats 800000 in
-- the landing lists and the chart transfer need the larger budget
/-- **The endpoint duality at a landing.**  `ph:row-value` at the contact phases `(v, 0)` gives
`w ∈ X_J ↔ δ ∈ Y_J` for the original upper width `0 < w < v`. -/
theorem landing_endpoint_duality_of_zero (hRV : RowValueZero L L.μ.width 0) (hw0 : 0 < (L.w : ℤ))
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
  have h0 := hRV
  unfold RowValueZero at h0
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
