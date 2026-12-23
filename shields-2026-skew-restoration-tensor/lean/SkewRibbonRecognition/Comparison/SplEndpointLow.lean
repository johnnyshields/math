-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplEndpointLow.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplEndpointLow.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplEndpointLow.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplEndpointBridge
import SkewRibbonRecognition.Endpoints.CofactorEquality
import SkewRibbonRecognition.Endpoints.EndpointScalarWrapper

/-!
# The returned low equation from the `n = 0` row value

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`, the cofactor equality
`A_{w,0}(W) = A_{v,δ}(W)` at the contacts `(v, 0)`.  The `n = 0` chart row value (`RowValueZero`)
gives, through `chart_cfK_eq_coeff` and `actual_cfK_eq_gfullK`, the row value at the actual
letters (`actual_row_zero`), and `endpoint_cofactor_eq` turns that into the cofactor equality
(`markCofactor_eq_of_rowValueZero`).  `endpointLowEquation_of_rowValueZero` is
`EndpointLowEquation` conditional on the `n = 0` row value at every endpoint landing.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Endpoints

section Coframe

theorem coframeCoordOrZero_eq_gfullK (J : Diagram) {δ : ℤ} (hδ0 : δ ≠ 0) :
    coframeCoordOrZero J δ = gfullK hΛK (cellProfile J).2 δ := by
  classical
  by_cases h : ∃ j, properCols (cellProfile J).2 j = δ
  · have hδ : δ = (cellProfile J).2.zeta h.choose.castSucc := h.choose_spec.symm
    unfold coframeCoordOrZero
    rw [dif_pos h]
    conv_rhs => rw [hδ, gfullK_castSucc]
    exact (cofaceGK_hΛ_eq _ _).symm
  · unfold coframeCoordOrZero
    rw [dif_neg h]
    refine (gfullK_eq_zero hΛK _ δ fun i hi => ?_).symm
    by_cases hl : i = Fin.last _
    · rw [hl, Profile.zeta_last] at hi; exact hδ0 hi.symm
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hl
      exact h ⟨j, hi⟩

end Coframe

section Low

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty)
  (hph : L.μ.IsPhases (L.μ.width : ℤ) 0)
include hc hW hph

set_option maxHeartbeats 1600000 in
/-- **The row value at the actual letters.** -/
theorem actual_row_zero (hRV : RowValueZero L L.μ.width 0) (hw0 : 0 < (L.w : ℤ))
    (hwv : (L.w : ℤ) < L.μ.width) :
    PowerSeries.coeff 0 (rowRecordAt hF L.μ.period.toNat (L.μ.width : ℤ)
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L (0 : ℤ).toNat) (landingRows L).card) (L.w : ℤ)) =
      -coframeCoordOrZero L.μ.E ((L.μ.width : ℤ) - L.w) := by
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
  have hdual := landing_endpoint_duality_of_zero hc hW hph hRV hw0 hwv
  have hδw : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hδ0 : (0 : ℤ) ≤ L.δ := by unfold LandingData.δ; omega
  have hδv : (L.μ.width : ℤ) - L.w ≤ L.μ.width := by omega
  have h0 := hRV
  unfold RowValueZero at h0
  have hδ : ¬ ((L.μ.width : ℤ) < L.δ) := by unfold LandingData.δ; omega
  simp only [if_neg hδ, zero_mul, zero_sub, Nat.cast_zero, neg_zero] at h0
  rw [if_pos (by omega)] at h0
  simp only [zero_add, add_zero] at h0
  have hβ : (L.μ.width : ℤ) - L.δ = L.w := by unfold LandingData.δ; ring
  rw [hβ] at h0
  have hrow_ch : PowerSeries.coeff 0 (rowRecordAt (landingBaseAlphabet L (L.μ.width : ℤ).toNat
        (0 : ℤ).toNat) L.μ.period.toNat (L.μ.width : ℤ) B₀ C₀ (L.w : ℤ)) =
      -(landingBaseG L (L.μ.width : ℤ).toNat (0 : ℤ).toNat).coeff
        ((L.μ.width : ℤ) - L.w).toNat := by
    simpa [hδw, hB₀, hC₀] using h0
  have hN : (cellProfile L.μ.E).2.xi 0 = (L.μ.period : ℤ) + L.μ.width := by
    have := span_eq_xi_zero hl.1.1
    rw [← this]; exact hsp
  by_cases hex : ∃ b, B₀ b = (L.w : ℤ)
  · obtain ⟨b, hb⟩ := hex
    have hwX : (L.w : ℤ) ∈ betaX L.μ.E := by
      have := ((hB (B₀ b)).1 (Finset.mem_image_of_mem _ (Finset.mem_univ b))).1
      rwa [hb] at this
    have hδY : ((L.μ.width : ℤ) - L.w) ∈ betaY L.μ.E := hdual.mp hwX
    have hδne : (L.μ.width : ℤ) - L.w ≠ 0 := by omega
    have hch := chart_cfK_eq_coeff hc hW hph B₀ C₀ hBi hCi hB hC hw0 hwv b hb hrow_ch
    obtain ⟨hXlow, hXr, hsX, hXhigh, hWX⟩ := ordinary_row_flag hl hW hc hph
    have hrw : (L.μ.period : ℤ) + L.w ∈ betaX L.μ.E :=
      hWX _ (mem_ordMarkRows.2 (Or.inr ⟨hwX, by omega⟩))
    obtain ⟨i, hi⟩ := Endpoints.mem_betaX_iff.mp hrw
    have hi0 : i ≠ 0 := fun h => by rw [h, hN] at hi; omega
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi0
    have hact := actual_cfK_eq_gfullK hc hW hph j hi hδY hδv hδne hch
    have hex' : ∃ b, B₀ b = (L.w : ℤ) := ⟨b, hb⟩
    have hcf0 : cfK hΛK (cellProfile L.μ.E).2 ((L.μ.period : ℤ) + L.μ.width) ≠ 0 := by
      rw [← hN, cfK_xi_zero]; exact one_ne_zero
    have hh0 := ordinary_blockZero_det_ne_zero_gen hΛK hΛK_detK hl hW hc hph B₀ C₀ hBi hCi hB hC
    have hdetT : (jtK hΛK (properRows (cellProfile L.μ.E).2.rotate)
        (properCols (cellProfile L.μ.E).2.rotate)).det ≠ 0 :=
      hΛK_detK (properRows_strictAnti _) (properCols_strictAnti _)
        (fun i => (cellProfile L.μ.E).2.rotate.zeta_le_xi_succ i)
    have hz := leftRecord_zero_ordinary_det hΛK (fun m hm => hΛK_neg hm) hl hW hc hph B₀ C₀ hBi hCi
      hB hC hh0 hdetT hcf0 hex'.choose
    have hbc : B₀ hex'.choose = (L.w : ℤ) := hex'.choose_spec
    rw [hbc, if_pos (by omega), ← hN, cfK_xi_zero, div_one] at hz
    unfold rowRecordAt
    rw [dif_pos hex']
    show PowerSeries.coeff 0 (SkewRibbonRecognition.Comparison.leftRecord hΛK L.μ.period.toNat (L.μ.width : ℤ) B₀ C₀ _) = _
    rw [hz, hact, coframeCoordOrZero_eq_gfullK _ hδne]
  · unfold rowRecordAt
    rw [dif_neg hex, map_zero]
    have : coframeCoordOrZero L.μ.E ((L.μ.width : ℤ) - L.w) = 0 := by
      unfold coframeCoordOrZero
      rw [dif_neg]
      rintro ⟨j, hj⟩
      have hδY : ((L.μ.width : ℤ) - L.w) ∈ betaY L.μ.E :=
        Endpoints.mem_betaY_iff.mpr ⟨j.castSucc, hj⟩
      have hwX := hdual.mpr hδY
      obtain ⟨b, hb⟩ := Finset.mem_image.1 ((hB (L.w : ℤ)).2 ⟨hwX, hw0, by omega⟩)
      exact hex ⟨b, hb.2⟩
    rw [this, neg_zero]

set_option maxHeartbeats 1600000 in
/-- **The cofactor equality `A_{w,0}(W) = A_{v,δ}(W)` from the `n = 0` row value.** -/
theorem markCofactor_eq_of_rowValueZero (hRV : RowValueZero L L.μ.width 0) (hw0 : 0 < (L.w : ℤ))
    (hwv : (L.w : ℤ) < L.μ.width) :
    markCofactor L.μ.W (L.w : ℤ) 0 = markCofactor L.μ.W L.μ.width L.δ := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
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
  have hrow := actual_row_zero hc hW hph hRV hw0 hwv
  have := endpoint_cofactor_eq hl hc hW hph B₀ C₀ hBi hCi hB hC hwv hw0 hrow
  exact this

end Low

/-- **`EndpointLowEquation` from the `n = 0` row value at every endpoint landing.** -/
theorem endpointLowEquation_of_rowValueZero
    (hRV : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
      BranchCtx n F H χ ψ L → EndpointHyp L → 0 < L.w → RowValueZero L L.μ.width 0) :
    EndpointLowEquation := by
  intro n F H χ ψ L hb hy hw
  have hca := endpoint_case_a L hy
  have hW := endpoint_nonempty L hy
  have hwv := hy.w_lt
  exact markCofactor_eq_of_rowValueZero hca hW hy.contacts (hRV n F H χ ψ L hb hy hw)
    (by exact_mod_cast hw) (by exact_mod_cast hwv)

end SkewRibbonRecognition
