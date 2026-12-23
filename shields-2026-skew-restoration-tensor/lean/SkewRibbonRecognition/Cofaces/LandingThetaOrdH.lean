-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/LandingThetaOrdH.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/LandingThetaOrdH.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/LandingThetaOrdH.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.LandingF1OrdH
import SkewRibbonRecognition.Cofaces.LandingFirstOrdH
import SkewRibbonRecognition.Cofaces.OrdFlagsH
import SkewRibbonRecognition.Cofaces.OrdRowsH

/-!
# The denominator entries of the first response of an ordinary landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:first-response`, `ph:P-borders`): for an ordinary
landing and an available denominator position `g` with `p = g - δ > v`,
`F_{1,G_g} = [u¹] Θ_{g-δ} = (∑_{x ∈ X_J} cf_x h_{x-(g-δ)}) / cf_{r+s}`, the left coframe of `J`
paired with the wave-free letters.  Since `P*' = [H G*']_{<N}` and `G*'_{N-x} = cf_x / cf_{r+s}`,
this is the paper's `F_{1,G_j} = P*'_{N_J+δ-j}`.

* `thetaOne_ordinary_detH`: the statement for any field of letters with the three nonvanishing
  inputs.
* `landingF₁_inr_closedH`: the statement for `landingF₁` over the coordinate field.
* `landingF₁_inl_absent_waveH`: the second-period entry whose row is absent.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix


section Landing

variable {L : LandingData} (hc : L.μ.case = .a) {s t : ℤ}
  (hph : L.μ.HasPhases s t)
include hc hph

/-- The chart's listings of the native rows and columns satisfy the listing hypotheses. -/
theorem landing_listingsH :
    Function.Injective (listOf (landingRows L) (landingRows L).card) ∧
    Function.Injective (listOf (landingColsOrd L t.toNat) (landingRows L).card) ∧
    (∀ x, x ∈ Finset.univ.image (listOf (landingRows L) (landingRows L).card) ↔
      x ∈ betaX L.μ.E ∧ 0 < x ∧ x < L.μ.period) ∧
    (∀ y, y ∈ Finset.univ.image (listOf (landingColsOrd L t.toNat) (landingRows L).card) ↔
      y ∈ betaY L.μ.E ∧ 0 ≤ y ∧ y < L.μ.period ∧ y ≠ t) := by
  classical
  have hl := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  have hcard : (landingColsOrd L t.toNat).card = (landingRows L).card :=
    landing_lists_cardH hc hph
  refine ⟨listOf_injective _ rfl, listOf_injective _ hcard, fun x => ?_, fun y => ?_⟩
  · rw [mem_image_listOf _ rfl, landingRows_eq L]
    unfold nativeRows
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hx, hxr⟩
      exact ⟨hx, by have := ((mem_betaX_iff_Xw hJ x).1 hx).1; omega, hxr⟩
    · rintro ⟨hx, -, hxr⟩
      exact ⟨hx, hxr⟩
  · rw [mem_image_listOf _ hcard, landingColsOrd_eq_f1H hc hph]
    unfold nativeCols
    rw [Finset.mem_erase, Finset.mem_filter]
    constructor
    · rintro ⟨hyt, hy, hyr⟩
      exact ⟨hy, ((mem_betaY_iff_Yw hJ y).1 hy).1, hyr, hyt⟩
    · rintro ⟨hy, -, hyr, hyt⟩
      exact ⟨hyt, hy, hyr⟩

/-- **The denominator entries of the first response of an ordinary landing**
(`F_{1,G_j} = P*'_{N_J+δ-j}`): for an available column `g` with `v < g - δ`,
`F₁(g) = (∑_{x ∈ X_J} cf_x h_{x-(g-δ)}) / cf_{r+s}` for the wave-free alphabet. -/
theorem landingF₁_inr_closedH (σ : Fin (landingRows L).card) (g : OutsideG L.μ.E L.μ.width)
    (hg : (L.μ.width : ℤ) < g.val - L.δ) :
    landingF₁ L s.toNat t.toNat σ (.inr g) =
      (∑ x ∈ betaX L.μ.E, cfK (landingBaseAlphabet L s.toNat t.toNat) (cellProfile L.μ.E).2 x *
          landingBaseAlphabet L s.toNat t.toNat (x - (g.val - L.δ))) /
        cfK (landingBaseAlphabet L s.toNat t.toNat) (cellProfile L.μ.E).2 (L.μ.period + s) := by
  have hl := L.legal
  obtain ⟨hs1, hsv, -⟩ := ordWordsH hl hc hph
  obtain ⟨hXlow, hsX, hXhigh, hWX, hcol⟩ := ordinary_flagsH hl hc hph
  obtain ⟨hBi, hCi, hB, hC⟩ := landing_listingsH hc hph
  have hsW : s ∈ ordMarkRows L.μ s := mem_ordMarkRows.2 (Or.inl rfl)
  have hsz : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg (by omega)
  rw [landingF₁_inr_eq hc, hsz]
  exact thetaOne_ordinary_detH (landingBaseAlphabet L s.toNat t.toNat)
    (fun m hm => landingBaseAlphabet_negH _ _ hm) hl hc hph _ _ hBi hCi hB hC
    (base_blockZero_det_ne_zeroH hc hph _ _ hBi hCi hB hC) (base_rotate_det_ne_zeroH hc hph)
    (base_cfK_ne_zeroH hc hph (hWX s hsW)) _ hg

omit hc hph in
/-- **An absent wave row gives `0`.**  If `0 < p - δ - r < r` and `p - δ - r` is neither a native
row nor `s`, the first response at `p` vanishes. -/
theorem landingF₁_inl_absent_waveH (hc : L.μ.case = .a) {s t : ℤ}
    (hph : L.μ.HasPhases s t) (σ : Fin (landingRows L).card) (p : OutsideP L.μ.E L.μ.width)
    (hb0 : L.μ.period ≤ p.val - L.δ) (hbr : p.val - L.δ < 2 * L.μ.period)
    (hbs : p.val - L.δ - L.μ.period ≠ s) (hbm : p.val - L.δ - L.μ.period ∉ landingRows L) :
    landingF₁ L s.toNat t.toNat σ (.inl p) = 0 := by
  obtain ⟨hr0, hrz⟩ := period_toNat_pos L
  have hsz : ((s.toNat : ℕ) : ℤ) = s := by
    obtain ⟨hs1, -⟩ := ordWordsH L.legal hc hph; omega
  have habs : ∀ β, listOf (landingRows L) (landingRows L).card β ≠ p.val - L.δ - L.μ.period :=
    fun β hβ => hbm ((mem_image_listOf _ rfl _).1
      (hβ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ β)))
  have hdm := (Int.ediv_emod_unique (a := p.val - L.δ) (b := (L.μ.period.toNat : ℤ)) (q := 1)
    (r := p.val - L.δ - L.μ.period) (by omega)).2 ⟨by omega, by omega, by omega⟩
  rw [landingF₁_inl_eq hc, coeff_one_lambdaSeries _ _ _ _ _ hr0, hsz, if_neg (by omega), hdm.1,
    if_neg (by omega), if_pos rfl, hdm.2, lambdaBase_of_absent _ _ _ _ _ hbs habs]
  simp

end Landing

end SkewRibbonRecognition
