-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/LandingThetaOrd.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/LandingThetaOrd.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/LandingThetaOrd.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ThetaOneFlags

/-!
# The denominator entries of the first response of an ordinary landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:first-response`, `ph:P-borders`): for an ordinary
landing and an available denominator position `g` with `p = g - δ > v`,
`F_{1,G_g} = [u¹] Θ_{g-δ} = (∑_{x ∈ X_J} cf_x h_{x-(g-δ)}) / cf_{r+s}`, the left coframe of `J`
paired with the wave-free letters.  Since `P*' = [H G*']_{<N}` and `G*'_{N-x} = cf_x / cf_{r+s}`,
this is the paper's `F_{1,G_j} = P*'_{N_J+δ-j}`.

* `thetaOne_ordinary_det`: the statement for any field of letters with the three nonvanishing
  inputs.
* `landingF₁_inr_closed`: the statement for `landingF₁` over the coordinate field.
* `landingF₁_inl_absent_wave`: the second-period entry whose row is absent.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix

section Gen

variable {K : Type*} [Field K] (hk : ℤ → K) (hneg : ∀ m < 0, hk m = 0)
variable {μ : MarkedInner} {s t : ℤ}
variable (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) (hph : μ.IsPhases s t)
include hμ hW hca hph hneg

/-- **The first-order residual of an ordinary finer is the left coframe paired with the letters**,
for `d > v`. -/
theorem thetaOne_ordinary_det {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀)
    (hCi : Function.Injective C₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX μ.E ∧ 0 < x ∧ x < μ.period)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔ y ∈ betaY μ.E ∧ 0 ≤ y ∧ y < μ.period ∧ y ≠ t)
    (h0 : (blockZero hk B₀ C₀).det ≠ 0)
    (hdetT : (jtK hk (properRows (cellProfile μ.E).2.rotate)
      (properCols (cellProfile μ.E).2.rotate)).det ≠ 0)
    (hcf0 : cfK hk (cellProfile μ.E).2 ((μ.period : ℤ) + s) ≠ 0)
    (d : ℤ) (hd : (μ.width : ℤ) < d) :
    PowerSeries.coeff 1 (thetaSeries hk μ.period.toNat s B₀ C₀ d) =
      (∑ x ∈ betaX μ.E, cfK hk (cellProfile μ.E).2 x * hk (x - d)) /
        cfK hk (cellProfile μ.E).2 ((μ.period : ℤ) + s) := by
  classical
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, -⟩ := ordWords hμ hW hca hph
  obtain ⟨hXlow, hXr, hsX, hXhigh, hWX⟩ := ordinary_row_flag hμ hW hca hph
  have hcol := ordinary_col_flag hμ hW hca hph
  have hrz : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  have hcard : Fintype.card {b : Fin k // (μ.width : ℤ) < B₀ b} =
      Fintype.card {c : Fin k // (μ.width : ℤ) < C₀ c} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have h1 : (Finset.univ.filter fun b : Fin k => (μ.width : ℤ) < B₀ b).card =
        ((betaX μ.E).filter fun x => (μ.width : ℤ) < x ∧ x < μ.period).card := by
      rw [← Finset.card_image_of_injective _ hBi]
      congr 1; ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨b', hb', rfl⟩
        obtain ⟨hx, -, hr⟩ := (hB _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ b'))
        exact ⟨hx, hb', hr⟩
      · rintro ⟨hx, hv, hr⟩
        obtain ⟨b', -, rfl⟩ := Finset.mem_image.1 ((hB x).2 ⟨hx, by omega, hr⟩)
        exact ⟨b', hv, rfl⟩
    have h2 : (Finset.univ.filter fun c : Fin k => (μ.width : ℤ) < C₀ c).card =
        ((betaY μ.E).filter fun y => (μ.width : ℤ) < y ∧ y < μ.period).card := by
      rw [← Finset.card_image_of_injective _ hCi]
      congr 1; ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨c', hc', rfl⟩
        obtain ⟨hy, -, hr, -⟩ := (hC _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ c'))
        exact ⟨hy, hc', hr⟩
      · rintro ⟨hy, hv, hr⟩
        obtain ⟨c', -, rfl⟩ := Finset.mem_image.1
          ((hC y).2 ⟨hy, by omega, hr, by omega⟩)
        exact ⟨c', hv, rfl⟩
    rw [h1, h2]
    exact ordinary_private_count hμ hW hca hph
  have hcf : ∀ y ∈ betaY μ.E, y ≠ 0 →
      ∑ x ∈ betaX μ.E, cfK hk (cellProfile μ.E).2 x * hk (x - y) = 0 := by
    intro y hy hy0
    obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hy
    have hk' : k' ≠ Fin.last _ := fun h => hy0 (by rw [h, Profile.zeta_last])
    obtain ⟨k'', rfl⟩ := Fin.exists_castSucc_eq.2 hk'
    exact cfK_relation_det hk _ hdetT k''
  have key := thetaOne_of_flags hk hneg μ.period.toNat s t μ.width (by omega) hsv
    (by omega) (by omega) (betaX μ.E) (betaY μ.E) (ordMarkRows μ s) hXlow
    (by rw [hrz]; exact hXr) (by rw [hrz]; exact hXhigh) (by rw [hrz]; exact hWX)
    (fun w => mem_ordMarkRows) hsX B₀ C₀ hBi (by rw [hrz]; exact hB) (by rw [hrz]; exact hC)
    (by rw [hrz]; exact hcol) h0 hcard (cfK hk (cellProfile μ.E).2) hcf (by rw [hrz]; exact hcf0)
    d hd
  rw [hrz] at key
  exact key

end Gen

section Landing

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) {s t : ℤ}
  (hph : L.μ.IsPhases s t)
include hc hW hph

/-- The chart's listings of the native rows and columns satisfy the listing hypotheses. -/
theorem landing_listings :
    Function.Injective (listOf (landingRows L) (landingRows L).card) ∧
    Function.Injective (listOf (landingColsOrd L t.toNat) (landingRows L).card) ∧
    (∀ x, x ∈ Finset.univ.image (listOf (landingRows L) (landingRows L).card) ↔
      x ∈ betaX L.μ.E ∧ 0 < x ∧ x < L.μ.period) ∧
    (∀ y, y ∈ Finset.univ.image (listOf (landingColsOrd L t.toNat) (landingRows L).card) ↔
      y ∈ betaY L.μ.E ∧ 0 ≤ y ∧ y < L.μ.period ∧ y ≠ t) := by
  classical
  have hl := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  have hcard : (landingColsOrd L t.toNat).card = (landingRows L).card := by
    rw [landingColsOrd_eq hc hph hW, landingRows_eq L]
    exact (ordinary_native_counts hl hc hph hW).1.symm
  refine ⟨listOf_injective _ rfl, listOf_injective _ hcard, fun x => ?_, fun y => ?_⟩
  · rw [mem_image_listOf _ rfl, landingRows_eq L]
    unfold nativeRows
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hx, hxr⟩
      exact ⟨hx, by have := ((mem_betaX_iff_Xw hJ x).1 hx).1; omega, hxr⟩
    · rintro ⟨hx, -, hxr⟩
      exact ⟨hx, hxr⟩
  · rw [mem_image_listOf _ hcard, landingColsOrd_eq hc hph hW]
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
theorem landingF₁_inr_closed (σ : Fin (landingRows L).card) (g : OutsideG L.μ.E L.μ.width)
    (hg : (L.μ.width : ℤ) < g.val - L.δ) :
    landingF₁ L s.toNat t.toNat σ (.inr g) =
      (∑ x ∈ betaX L.μ.E, cfK (landingBaseAlphabet L s.toNat t.toNat) (cellProfile L.μ.E).2 x *
          landingBaseAlphabet L s.toNat t.toNat (x - (g.val - L.δ))) /
        cfK (landingBaseAlphabet L s.toNat t.toNat) (cellProfile L.μ.E).2 (L.μ.period + s) := by
  have hl := L.legal
  obtain ⟨hs1, hsv, -⟩ := ordWords hl hW hc hph
  obtain ⟨hXlow, hXr, hsX, hXhigh, hWX⟩ := ordinary_row_flag hl hW hc hph
  obtain ⟨hBi, hCi, hB, hC⟩ := landing_listings hc hW hph
  have hsW : s ∈ ordMarkRows L.μ s := mem_ordMarkRows.2 (Or.inl rfl)
  have hsz : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg (by omega)
  rw [landingF₁_inr_eq hc, hsz]
  exact thetaOne_ordinary_det (landingBaseAlphabet L s.toNat t.toNat)
    (fun m hm => landingBaseAlphabet_neg _ _ hm) hl hW hc hph _ _ hBi hCi hB hC
    (base_blockZero_det_ne_zero hc hW hph _ _ hBi hCi hB hC) (base_rotate_det_ne_zero hc hW hph)
    (base_cfK_ne_zero hc hW hph (hWX s hsW)) _ hg

omit hc hW hph in
/-- **An absent wave row gives `0`.**  If `0 < p - δ - r < r` and `p - δ - r` is neither a native
row nor `s`, the first response at `p` vanishes. -/
theorem landingF₁_inl_absent_wave (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) {s t : ℤ}
    (hph : L.μ.IsPhases s t) (σ : Fin (landingRows L).card) (p : OutsideP L.μ.E L.μ.width)
    (hb0 : L.μ.period ≤ p.val - L.δ) (hbr : p.val - L.δ < 2 * L.μ.period)
    (hbs : p.val - L.δ - L.μ.period ≠ s) (hbm : p.val - L.δ - L.μ.period ∉ landingRows L) :
    landingF₁ L s.toNat t.toNat σ (.inl p) = 0 := by
  obtain ⟨hr0, hrz⟩ := period_toNat_pos L
  have hsz : ((s.toNat : ℕ) : ℤ) = s := by
    obtain ⟨hs1, -⟩ := ordWords L.legal hW hc hph; omega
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
