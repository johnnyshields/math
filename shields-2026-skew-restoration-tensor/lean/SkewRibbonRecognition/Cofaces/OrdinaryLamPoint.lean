-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryLamPoint.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryLamPoint.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryLamPoint.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryLamRow
import SkewRibbonRecognition.Cofaces.OrdinaryLeftOrderZeroLanding
import SkewRibbonRecognition.Cofaces.LandingThetaOrd
import SkewRibbonRecognition.Cofaces.OrdinaryLandingRows

/-!
# The extended left row at the landing lists

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-zero`, `ph:row-value`: for the
native listings `B`, `C` of an ordinary landing and letters `h` whose constant block and rotated
proper matrix are invertible with `cf_{r+s} ≠ 0`, the extended left row `λ = lamE` is supported on
the rows `X_J`, its sum against the letters over `X_J` is `-[u¹]Θ_d`, and it kills every column
`y ∈ Y_J`, `y ≠ t`.

* `ordinary_lam_support`, `ordinary_lam_sum`, `ordinary_lam_kernel`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix

/-- A column of `J` at least `r` is `r + c` for a column `c ≠ t` below `v`. -/
theorem ordinary_Y_high {μ : MarkedInner} (hl : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a)
    {s t : ℤ} (hph : μ.IsPhases s t) {y : ℤ} (hy : y ∈ betaY μ.E) (hyr : (μ.period : ℤ) ≤ y) :
    ∃ c : ℤ, y = μ.period + c ∧ c ∈ betaY μ.E ∧ c ≠ t ∧ 0 ≤ c ∧ c < μ.width := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, hts, hv1, hvr, hsp, hXr, hcopy, hXs, hXN, hYr, hcopyY, hYt, hYv, -⟩ :=
    ordWords hl hW hca hph
  have hY := mem_betaY_iff_Yw hJ
  obtain ⟨hy0, hyN, hy1⟩ := (hY y).mp hy
  by_cases hb0 : y = μ.period
  · refine ⟨0, by omega, (hY 0).mpr ⟨le_rfl, by omega, Yw_zero _⟩, ?_, le_rfl, by omega⟩
    subst hb0
    rw [hYr] at hy1
    by_contra h0
    rw [if_neg (by omega)] at hy1
    omega
  · have hb1 : 1 ≤ y - μ.period := by omega
    have hbv : y - μ.period < μ.width := by omega
    have := hcopyY (y - μ.period) hb1 hbv
    rw [show μ.period + (y - μ.period) = y by ring, hy1] at this
    have hbt : y - μ.period ≠ t := by
      intro h
      rw [h, hYt] at this
      simp at this
    have hbY : Yw μ.E (y - μ.period) = 1 := by
      by_cases h : y - μ.period = t
      · exact absurd h hbt
      · rw [if_neg h] at this; omega
    exact ⟨y - μ.period, by ring, (hY _).mpr ⟨by omega, by omega, hbY⟩, hbt, by omega, hbv⟩


section Landing

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) {s t : ℤ}
  (hph : L.μ.IsPhases s t)
include hc hW hph

variable {K : Type*} [Field K] (hk : ℤ → K) (hneg : ∀ m < 0, hk m = 0)
  (h0 : (blockZero hk (listOf (landingRows L) (landingRows L).card)
    (listOf (landingColsOrd L t.toNat) (landingRows L).card)).det ≠ 0)
  (hdetT : (jtK hk (properRows (cellProfile L.μ.E).2.rotate)
    (properCols (cellProfile L.μ.E).2.rotate)).det ≠ 0)
  (hcf0 : cfK hk (cellProfile L.μ.E).2 ((L.μ.period : ℤ) + s) ≠ 0)
include hneg h0 hdetT hcf0

/-- **The extended row vanishes off the rows of `J`.** -/
theorem ordinary_lam_support (x : ℤ) (hx : x ∉ betaX L.μ.E) :
    lamE hk L.μ.period.toNat s (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t.toNat) (landingRows L).card) x = 0 := by
  classical
  have hl := L.legal
  obtain ⟨hs1, hsv, ht0, hts, hv1, hvr, -⟩ := ordWords hl hW hc hph
  obtain ⟨hBi, hCi, hB, hC⟩ := landing_listings hc hW hph
  obtain ⟨hXlow, hXr, hsX, hXhigh, hWX⟩ := ordinary_row_flag hl hW hc hph
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hrs := rowSucc_mem_betaX hc hph hW
  unfold lamE
  have e1 : (if x = (L.μ.period.toNat : ℤ) + s then (-1 : K) else 0) = 0 := by
    rw [hrz]; exact if_neg (fun h => hx (by rw [h]; exact hrs))
  have e2 : ∑ β, (if listOf (landingRows L) (landingRows L).card β = x then
      PowerSeries.coeff 1 (Comparison.leftRecord hk L.μ.period.toNat s
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t.toNat) (landingRows L).card) β) else 0) = 0 := by
    refine Finset.sum_eq_zero fun β _ => ?_
    rw [if_neg]
    intro h
    obtain ⟨hxX, -⟩ := (hB _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ β))
    exact hx (by rw [← h]; exact hxX)
  have e3 : ∑ β, (if (L.μ.period.toNat : ℤ) + listOf (landingRows L) (landingRows L).card β = x then
      PowerSeries.coeff 0 (Comparison.leftRecord hk L.μ.period.toNat s
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t.toNat) (landingRows L).card) β) else 0) = 0 := by
    refine Finset.sum_eq_zero fun β _ => ?_
    split_ifs with hβ
    · rw [leftRecord_order_zero_ordinary_det hk hneg hl hW hc hph _ _ hBi hCi hB hC h0 hdetT hcf0 β]
      split_ifs with hmark
      · exfalso
        obtain ⟨hbX, hb0, hbr⟩ := (hB _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ β))
        have : (L.μ.period : ℤ) + listOf (landingRows L) (landingRows L).card β ∈ betaX L.μ.E :=
          hWX _ (mem_ordMarkRows.2 (Or.inr ⟨hbX, hmark⟩))
        rw [hrz] at hβ
        exact hx (by rw [← hβ]; exact this)
      · rfl
    · rfl
  rw [e1, e2, e3]; ring

/-- **The sum of the extended row over `X_J` is `-[u¹]Θ_d`.** -/
theorem ordinary_lam_sum (d : ℤ) :
    ∑ x ∈ betaX L.μ.E, lamE hk L.μ.period.toNat s (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t.toNat) (landingRows L).card) x * hk (x - d) =
      -PowerSeries.coeff 1 (thetaSeries hk L.μ.period.toNat s
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t.toNat) (landingRows L).card) d) := by
  classical
  have hl := L.legal
  obtain ⟨hs1, hsv, ht0, hts, hv1, hvr, -⟩ := ordWords hl hW hc hph
  obtain ⟨hBi, hCi, hB, hC⟩ := landing_listings hc hW hph
  obtain ⟨hXlow, hXr, hsX, hXhigh, hWX⟩ := ordinary_row_flag hl hW hc hph
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hrs := rowSucc_mem_betaX hc hph hW
  set S : Finset ℤ := betaX L.μ.E ∪ (privX L.μ).image (fun y => (L.μ.period.toNat : ℤ) + y) with hS
  have hsum := sum_lamE hk L.μ.period.toNat s (listOf (landingRows L) (landingRows L).card)
    (listOf (landingColsOrd L t.toNat) (landingRows L).card) S
    (by rw [hS, hrz]; exact Finset.mem_union_left _ hrs)
    (fun β => by
      obtain ⟨hbX, -⟩ := (hB _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ β))
      exact Finset.mem_union_left _ hbX)
    (fun β => by
      obtain ⟨hbX, hb0, hbr⟩ := (hB _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ β))
      by_cases hmark : listOf (landingRows L) (landingRows L).card β ≤ L.μ.width
      · exact Finset.mem_union_left _ (by
          rw [hrz]; exact hWX _ (mem_ordMarkRows.2 (Or.inr ⟨hbX, hmark⟩)))
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,
          Finset.mem_filter.mpr ⟨hbX, by omega, hbr⟩, rfl⟩)) d
  have hrest : ∑ x ∈ betaX L.μ.E, lamE hk L.μ.period.toNat s
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t.toNat) (landingRows L).card) x * hk (x - d) =
      ∑ x ∈ S, lamE hk L.μ.period.toNat s (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t.toNat) (landingRows L).card) x * hk (x - d) := by
    refine Finset.sum_subset Finset.subset_union_left fun x _ hx => ?_
    rw [ordinary_lam_support hc hW hph hk hneg h0 hdetT hcf0 x hx, zero_mul]
  rw [hrest, hsum, coeff_one_thetaSeries]
  simp only [← add_sub_assoc]
  ring


/-- **The extended row kills every column `y ≠ t` of `J`.** -/
theorem ordinary_lam_kernel {y : ℤ} (hy : y ∈ betaY L.μ.E) (hyt : y ≠ t) :
    ∑ x ∈ betaX L.μ.E, lamE hk L.μ.period.toNat s (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t.toNat) (landingRows L).card) x * hk (x - y) = 0 := by
  classical
  have hl := L.legal
  obtain ⟨hs1, hsv, ht0, hts, hv1, hvr, -⟩ := ordWords hl hW hc hph
  obtain ⟨hBi, hCi, hB, hC⟩ := landing_listings hc hW hph
  obtain ⟨hXlow, hXr, hsX, hXhigh, hWX⟩ := ordinary_row_flag hl hW hc hph
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hrs := rowSucc_mem_betaX hc hph hW
  have hu : IsUnit (blockZero hk (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t.toNat) (landingRows L).card)).det := isUnit_iff_ne_zero.mpr h0
  set S : Finset ℤ := betaX L.μ.E ∪ (privX L.μ).image (fun y => (L.μ.period.toNat : ℤ) + y) with hS
  have hsS : (L.μ.period.toNat : ℤ) + s ∈ S := by rw [hS, hrz]; exact Finset.mem_union_left _ hrs
  have hbS : ∀ β, listOf (landingRows L) (landingRows L).card β ∈ S := fun β => by
    obtain ⟨hbX, -⟩ := (hB _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ β))
    exact Finset.mem_union_left _ hbX
  have hrbS : ∀ β, (L.μ.period.toNat : ℤ) + listOf (landingRows L) (landingRows L).card β ∈ S :=
    fun β => by
      obtain ⟨hbX, hb0, hbr⟩ := (hB _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ β))
      by_cases hmark : listOf (landingRows L) (landingRows L).card β ≤ L.μ.width
      · exact Finset.mem_union_left _ (by
          rw [hrz]; exact hWX _ (mem_ordMarkRows.2 (Or.inr ⟨hbX, hmark⟩)))
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,
          Finset.mem_filter.mpr ⟨hbX, by omega, hbr⟩, rfl⟩)
  have hrest : ∑ x ∈ betaX L.μ.E, lamE hk L.μ.period.toNat s
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t.toNat) (landingRows L).card) x * hk (x - y) =
      ∑ x ∈ S, lamE hk L.μ.period.toNat s (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t.toNat) (landingRows L).card) x * hk (x - y) := by
    refine Finset.sum_subset Finset.subset_union_left fun x _ hx => ?_
    rw [ordinary_lam_support hc hW hph hk hneg h0 hdetT hcf0 x hx, zero_mul]
  rw [hrest]
  by_cases hlow : y < L.μ.period
  · obtain ⟨c, hc'⟩ := Finset.mem_image.mp ((hC y).mpr ⟨hy, by
      have := ((mem_betaY_iff_Yw L.legal.1.1 y).mp hy).1; exact this, hlow, hyt⟩)
    rw [← hc'.2]
    exact lamE_kernel_low hk _ s _ _ hu S hsS hbS hrbS c
  · obtain ⟨c, hyc, hcY, hct, hc0, hcv⟩ := ordinary_Y_high hl hW hc hph hy (by omega)
    obtain ⟨c', hc'⟩ := Finset.mem_image.mp ((hC c).mpr ⟨hcY, hc0, by omega, hct⟩)
    rw [hyc, ← hc'.2, ← hrz]
    exact lamE_kernel_high hk hneg _ s _ _ hu (fun β => by
      obtain ⟨-, -, hbr⟩ := (hB _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ β))
      rw [hrz]; exact hbr) (fun c'' => by
      have := ((hC _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ c''))).2.1; exact this)
      S hsS hbS hrbS c'

/-- **The extended row kills the shifted native columns `r + c`.** -/
theorem ordinary_lam_kernel_shift {c : ℤ} (hcC : c ∈ Finset.univ.image (listOf (landingColsOrd L t.toNat) (landingRows L).card)) :
    ∑ x ∈ betaX L.μ.E, lamE hk L.μ.period.toNat s (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t.toNat) (landingRows L).card) x * hk (x - ((L.μ.period.toNat : ℤ) + c)) = 0 := by
  classical
  have hl := L.legal
  obtain ⟨hs1, hsv, ht0, hts, hv1, hvr, -⟩ := ordWords hl hW hc hph
  obtain ⟨hBi, hCi, hB, hC⟩ := landing_listings hc hW hph
  obtain ⟨hXlow, hXr, hsX, hXhigh, hWX⟩ := ordinary_row_flag hl hW hc hph
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hrs := rowSucc_mem_betaX hc hph hW
  have hu : IsUnit (blockZero hk (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t.toNat) (landingRows L).card)).det := isUnit_iff_ne_zero.mpr h0
  set S : Finset ℤ := betaX L.μ.E ∪ (privX L.μ).image (fun y => (L.μ.period.toNat : ℤ) + y) with hS
  have hsS : (L.μ.period.toNat : ℤ) + s ∈ S := by rw [hS, hrz]; exact Finset.mem_union_left _ hrs
  have hbS : ∀ β, listOf (landingRows L) (landingRows L).card β ∈ S := fun β => by
    obtain ⟨hbX, -⟩ := (hB _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ β))
    exact Finset.mem_union_left _ hbX
  have hrbS : ∀ β, (L.μ.period.toNat : ℤ) + listOf (landingRows L) (landingRows L).card β ∈ S :=
    fun β => by
      obtain ⟨hbX, hb0, hbr⟩ := (hB _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ β))
      by_cases hmark : listOf (landingRows L) (landingRows L).card β ≤ L.μ.width
      · exact Finset.mem_union_left _ (by
          rw [hrz]; exact hWX _ (mem_ordMarkRows.2 (Or.inr ⟨hbX, hmark⟩)))
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,
          Finset.mem_filter.mpr ⟨hbX, by omega, hbr⟩, rfl⟩)
  have hrest : ∑ x ∈ betaX L.μ.E, lamE hk L.μ.period.toNat s
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t.toNat) (landingRows L).card) x * hk (x - ((L.μ.period.toNat : ℤ) + c)) =
      ∑ x ∈ S, lamE hk L.μ.period.toNat s (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t.toNat) (landingRows L).card) x * hk (x - ((L.μ.period.toNat : ℤ) + c)) := by
    refine Finset.sum_subset Finset.subset_union_left fun x _ hx => ?_
    rw [ordinary_lam_support hc hW hph hk hneg h0 hdetT hcf0 x hx, zero_mul]
  rw [hrest]
  obtain ⟨c', hc'⟩ := Finset.mem_image.mp hcC
  rw [← hc'.2]
  exact lamE_kernel_high hk hneg _ s _ _ hu (fun β => by
    obtain ⟨-, -, hbr⟩ := (hB _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ β))
    rw [hrz]; exact hbr) (fun c'' => by
    have := ((hC _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ c''))).2.1; exact this)
    S hsS hbS hrbS c'

/-- The extended row at the contact row `r + s` is `-1`. -/
theorem ordinary_lam_contact :
    lamE hk L.μ.period.toNat s (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t.toNat) (landingRows L).card) ((L.μ.period : ℤ) + s) = -1 := by
  classical
  have hl := L.legal
  obtain ⟨hs1, hsv, ht0, hts, hv1, hvr, -⟩ := ordWords hl hW hc hph
  obtain ⟨hBi, hCi, hB, hC⟩ := landing_listings hc hW hph
  obtain ⟨hXlow, hXr, hsX, hXhigh, hWX⟩ := ordinary_row_flag hl hW hc hph
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  unfold lamE
  rw [hrz, if_pos rfl]
  have e2 : ∑ β, (if listOf (landingRows L) (landingRows L).card β = (L.μ.period : ℤ) + s then
      PowerSeries.coeff 1 (Comparison.leftRecord hk L.μ.period.toNat s
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t.toNat) (landingRows L).card) β) else 0) = 0 := by
    refine Finset.sum_eq_zero fun β _ => ?_
    rw [if_neg]
    obtain ⟨-, -, hbr⟩ := (hB _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ β))
    omega
  have e3 : ∑ β, (if (L.μ.period : ℤ) + listOf (landingRows L) (landingRows L).card β =
      (L.μ.period : ℤ) + s then PowerSeries.coeff 0 (Comparison.leftRecord hk L.μ.period.toNat s
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t.toNat) (landingRows L).card) β) else 0) = 0 := by
    refine Finset.sum_eq_zero fun β _ => ?_
    rw [if_neg]
    intro h
    obtain ⟨hbX, -⟩ := (hB _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ β))
    have h2 : listOf (landingRows L) (landingRows L).card β = s := by omega
    exact hsX (by rw [← h2]; exact hbX)
  rw [e2, e3]; ring

/-- **The residual identity.**  For a solution `g` of the fixed-word system, the row `λ` against
the letters at the column `t` is minus the residual at the contact row `r + s`. -/
theorem ordinary_lam_residual (g : ℤ → K)
    (hrow : ∀ x ∈ betaX L.μ.E, x ≠ (L.μ.period : ℤ) + s →
      hk (x - t) + ∑ y ∈ fixedColsA L.μ t, g y * hk (x - y) = 0) :
    ∑ x ∈ betaX L.μ.E, lamE hk L.μ.period.toNat s (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t.toNat) (landingRows L).card) x * hk (x - t) =
      -(∑ y ∈ fixedColsA L.μ t, g y * hk (L.μ.period + s - y) + hk (L.μ.period + s - t)) := by
  classical
  have hl := L.legal
  obtain ⟨hs1, hsv, ht0, hts, hv1, hvr, -⟩ := ordWords hl hW hc hph
  obtain ⟨hBi, hCi, hB, hC⟩ := landing_listings hc hW hph
  have hrs := rowSucc_mem_betaX hc hph hW
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  set lam := lamE hk L.μ.period.toNat s (listOf (landingRows L) (landingRows L).card)
    (listOf (landingColsOrd L t.toNat) (landingRows L).card) with hlam
  -- the kernel on the unknown columns
  have hker : ∀ y ∈ fixedColsA L.μ t, ∑ x ∈ betaX L.μ.E, lam x * hk (x - y) = 0 := by
    intro y hy
    rcases Finset.mem_union.mp hy with h | h
    · exact ordinary_lam_kernel hc hW hph hk hneg h0 hdetT hcf0 (Finset.mem_of_mem_erase h)
        (Finset.ne_of_mem_erase h)
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
      have hz' := Finset.mem_filter.mp hz
      have hzC : z ∈ Finset.univ.image (listOf (landingColsOrd L t.toNat) (landingRows L).card) :=
        (hC z).mpr ⟨hz'.1, by have := ((mem_betaY_iff_Yw L.legal.1.1 z).mp hz'.1).1; exact this,
          by have := hz'.2; omega, by have := hz'.2; omega⟩
      have := ordinary_lam_kernel_shift hc hW hph hk hneg h0 hdetT hcf0 hzC
      rw [hrz] at this
      exact this
  have hlamc : lam ((L.μ.period : ℤ) + s) = -1 := ordinary_lam_contact hc hW hph hk hneg h0 hdetT hcf0
  have key : ∑ x ∈ betaX L.μ.E, lam x * (hk (x - t) + ∑ y ∈ fixedColsA L.μ t, g y * hk (x - y)) =
      lam ((L.μ.period : ℤ) + s) * (hk ((L.μ.period : ℤ) + s - t) +
        ∑ y ∈ fixedColsA L.μ t, g y * hk ((L.μ.period : ℤ) + s - y)) := by
    rw [Finset.sum_eq_single ((L.μ.period : ℤ) + s)]
    · intro x hx hne
      rw [hrow x hx hne, mul_zero]
    · intro hn; exact absurd hrs hn
  have hexp : ∑ x ∈ betaX L.μ.E, lam x * (hk (x - t) + ∑ y ∈ fixedColsA L.μ t, g y * hk (x - y)) =
      ∑ x ∈ betaX L.μ.E, lam x * hk (x - t) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    have : ∑ x ∈ betaX L.μ.E, ∑ y ∈ fixedColsA L.μ t, lam x * (g y * hk (x - y)) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun y hy => ?_
      have := hker y hy
      calc ∑ x ∈ betaX L.μ.E, lam x * (g y * hk (x - y)) =
          g y * ∑ x ∈ betaX L.μ.E, lam x * hk (x - y) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
        _ = 0 := by rw [this, mul_zero]
    rw [this, add_zero]
  rw [← hexp, key, hlamc]
  ring

/-- **The top entry of the extended row is `-1 / cf_{r+s}`.** -/
theorem ordinary_lam_top :
    lamE hk L.μ.period.toNat s (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t.toNat) (landingRows L).card)
      ((L.μ.period : ℤ) + L.μ.width) = -1 / cfK hk (cellProfile L.μ.E).2 ((L.μ.period : ℤ) + s) := by
  classical
  have hl := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, hts, hv1, hvr, hsp, -⟩ := ordWords hl hW hc hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  obtain ⟨hBi, hCi, hB, hC⟩ := landing_listings hc hW hph
  obtain ⟨hXlow, hXr, hsX, hXhigh, hWX⟩ := ordinary_row_flag hl hW hc hph
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hN : (L.μ.period : ℤ) + L.μ.width = (cellProfile L.μ.E).2.xi 0 := by
    rw [← span_eq_xi_zero hJ, hspan]
  have hcfN : cfK hk (cellProfile L.μ.E).2 ((L.μ.period : ℤ) + L.μ.width) = 1 := by
    rw [hN]; exact cfK_xi_zero _ _
  by_cases hvs : (L.μ.width : ℤ) = s
  · have := ordinary_lam_contact hc hW hph hk hneg h0 hdetT hcf0
    rw [hvs, this]
    have h2 : cfK hk (cellProfile L.μ.E).2 ((L.μ.period : ℤ) + s) = 1 := by rw [← hvs]; exact hcfN
    rw [h2]; norm_num
  · have hvX : (L.μ.width : ℤ) ∈ betaX L.μ.E := by
      have htop : (L.μ.period : ℤ) + L.μ.width ∈ betaX L.μ.E := by
        rw [hN]; exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
      obtain ⟨w, hw, hwe⟩ := hXhigh _ htop (by omega)
      have hwv : w = L.μ.width := by omega
      rw [hwv] at hw
      rcases mem_ordMarkRows.1 hw with h | ⟨h, -⟩
      · exact absurd h hvs
      · exact h
    obtain ⟨β0, hβ0⟩ := Finset.mem_image.mp ((hB (L.μ.width : ℤ)).mpr ⟨hvX, by omega, hvr⟩)
    unfold lamE
    rw [hrz]
    have e1 : (if (L.μ.period : ℤ) + L.μ.width = (L.μ.period : ℤ) + s then (-1 : K) else 0) = 0 := by
      rw [if_neg]; omega
    have e2 : ∑ β, (if listOf (landingRows L) (landingRows L).card β =
        (L.μ.period : ℤ) + L.μ.width then PowerSeries.coeff 1 (Comparison.leftRecord hk
        L.μ.period.toNat s (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t.toNat) (landingRows L).card) β) else 0) = 0 := by
      refine Finset.sum_eq_zero fun β _ => ?_
      rw [if_neg]
      obtain ⟨-, -, hbr⟩ := (hB _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ β))
      omega
    have e3 : ∑ β, (if (L.μ.period : ℤ) + listOf (landingRows L) (landingRows L).card β =
        (L.μ.period : ℤ) + L.μ.width then PowerSeries.coeff 0 (Comparison.leftRecord hk
        L.μ.period.toNat s (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t.toNat) (landingRows L).card) β) else 0) =
        PowerSeries.coeff 0 (Comparison.leftRecord hk L.μ.period.toNat s
          (listOf (landingRows L) (landingRows L).card)
          (listOf (landingColsOrd L t.toNat) (landingRows L).card) β0) := by
      rw [Finset.sum_eq_single β0]
      · rw [if_pos (by rw [hβ0.2])]
      · intro β _ hne
        rw [if_neg]
        intro h
        exact hne (listOf_injective _ rfl (by omega))
      · intro hn; exact absurd (Finset.mem_univ _) hn
    rw [e1, e2, e3]
    rw [leftRecord_order_zero_ordinary_det hk hneg hl hW hc hph _ _ hBi hCi hB hC h0 hdetT hcf0 β0,
      if_pos (by rw [hβ0.2]), hβ0.2, hcfN]
    ring

end Landing

end SkewRibbonRecognition
