-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/DualNullVector.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/DualNullVector.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/DualNullVector.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ChartRowRelation
import SkewRibbonRecognition.Completion.CaseBLeftRecordFlags

/-!
# The right null vector of the dual chart, without `φ`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`.  For any non-mixed landing `L`
and an erased column `e` that is a column of `J` with `e ≤ v` (for `L.anti`, the erased column `s`),
the neutral chart alphabet `h = chartAlphabet (landingNeutralP L) (landingBaseG L s₀ e)` satisfies
`H G = P` with `P` the neutral numerator, which vanishes at the rows of `J`.  The coefficients of
`G` are supported on the columns of `J`, so `G` is a right null vector of `(h(x - y))_{x ∈ X, y ∈ Y}`
and `G_0 ≠ 0` when `e ≠ 0`.  This supplies the fields `hG`, `hG0` of
`dualLeftRecordFlags_of_relations` directly in the coordinate field of `L` (take `L := L.anti`).

* `coeff_landingBaseG_support_of_col`, `neutral_HG_coeff`, `neutral_right_null`,
  `baseG_zero_ne_zero_of_ne`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Polynomial SkewGluing

variable {L : LandingData}

theorem coeff_landingBaseG_support_of_col (hnm : ¬ L.μ.case.IsMixed) (s₀ e : ℕ)
    (he : (e : ℤ) ∈ betaY L.μ.E) (y : ℕ) (hy : (y : ℤ) ∉ betaY L.μ.E) :
    (landingBaseG L s₀ e).coeff y = 0 := by
  classical
  unfold landingBaseG
  rw [if_neg hnm, sub_zero, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow]
  have e1 : (if y = e then (1 : CoordField (LandingCoords L)) else 0) = 0 := by
    rw [if_neg]; rintro rfl; exact hy he
  have e2 : (∑ k ∈ lowGPositions L e,
      Polynomial.C (landingX L (.inr (.inr (.inl (.inr k))))) * Polynomial.X ^ k).coeff y = 0 := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    rintro rfl
    simp only [lowGPositions, Finset.mem_filter] at hk
    exact hy hk.2.2
  have e3 : (∑ g : OutsideG L.μ.E L.μ.width,
      Polynomial.C (landingX L (landingGC L g)) * Polynomial.X ^ g.val.toNat).coeff y = 0 := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    intro hyg
    have hg := g.2
    simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo] at hg
    have hpos : 0 < g.val := by
      have := hg.1.1
      have : (0 : ℤ) ≤ L.μ.width := by positivity
      omega
    have : (y : ℤ) = g.val := by rw [hyg]; exact Int.toNat_of_nonneg hpos.le
    exact hy (this ▸ hg.2)
  rw [e1, e2, e3]; simp


theorem neutral_HG_coeff (s₀ e x : ℕ) :
    ∑ y ∈ Finset.range (x + 1), (landingBaseG L s₀ e).coeff y *
        chartAlphabet (landingNeutralP L) (landingBaseG L s₀ e) ((x : ℤ) - y) =
      (landingNeutralP L).coeff x := by
  have hHG : ((landingNeutralP L : PowerSeries (CoordField (LandingCoords L))) *
      landingBaseGinv (L := L) s₀ e) * (landingBaseG L s₀ e : PowerSeries (CoordField (LandingCoords L)))
      = (landingNeutralP L : PowerSeries (CoordField (LandingCoords L))) := by
    rw [mul_assoc, landingBaseGinv_mul, mul_one]
  have := congrArg (PowerSeries.coeff x) hHG
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at this
  rw [Polynomial.coeff_coe] at this
  rw [← this]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hyx : y ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
  simp only [Polynomial.coeff_coe, chartAlphabet]
  rw [if_neg (by omega), landingBaseGinv]
  congr 3 <;> omega

theorem baseG_zero_ne_zero_of_ne (s₀ e : ℕ) (he : e ≠ 0) :
    (landingBaseG L s₀ e).coeff 0 ≠ 0 := by
  rw [coeff_zero_landingBaseG, if_neg he]
  exact landingX_ne_zero _

/-- **The coefficients of `G` form a right null vector on the rows of `J`.** -/
theorem neutral_right_null (hnm : ¬ L.μ.case.IsMixed) (s₀ e : ℕ) (he : (e : ℤ) ∈ betaY L.μ.E)
    (x : ℕ) (hx : (x : ℤ) ∈ betaX L.μ.E) (hvN : L.μ.width < span L.μ.E) :
    ∑ y ∈ betaY L.μ.E, baseGZ L s₀ e y *
        chartAlphabet (landingNeutralP L) (landingBaseG L s₀ e) ((x : ℤ) - y) = 0 := by
  classical
  have hJ : IsConnectedSkew L.μ.E := (L.legal.1.1)
  have hP : (landingNeutralP L).coeff x = 0 :=
    coeff_landingNeutralP_eq_zero _ (Or.inl hx) (by positivity) hvN
  rw [← hP, ← neutral_HG_coeff]
  have hY0 : ∀ y ∈ betaY L.μ.E, 0 ≤ y := fun y hy => ((mem_betaY_iff_Yw hJ y).mp hy).1
  set U : Finset ℤ := betaY L.μ.E ∪ (Finset.range (x + 1)).image (Nat.cast : ℕ → ℤ) with hU
  have h1 : ∑ y ∈ betaY L.μ.E, baseGZ L s₀ e y *
      chartAlphabet (landingNeutralP L) (landingBaseG L s₀ e) ((x : ℤ) - y) =
      ∑ y ∈ U, baseGZ L s₀ e y * chartAlphabet (landingNeutralP L) (landingBaseG L s₀ e) ((x : ℤ) - y) := by
    refine Finset.sum_subset Finset.subset_union_left fun y hyU hyY => ?_
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ((Finset.mem_union.mp hyU).resolve_left hyY)
    have : (landingBaseG L s₀ e).coeff n = 0 := coeff_landingBaseG_support_of_col hnm s₀ e he n hyY
    simp [baseGZ, this]
  have h2 : ∑ n ∈ Finset.range (x + 1), (landingBaseG L s₀ e).coeff n *
      chartAlphabet (landingNeutralP L) (landingBaseG L s₀ e) ((x : ℤ) - n) =
      ∑ y ∈ (Finset.range (x + 1)).image (Nat.cast : ℕ → ℤ), baseGZ L s₀ e y *
        chartAlphabet (landingNeutralP L) (landingBaseG L s₀ e) ((x : ℤ) - y) := by
    rw [Finset.sum_image (fun a _ b _ h => by exact_mod_cast h)]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [baseGZ]
  have h3 : ∑ y ∈ (Finset.range (x + 1)).image (Nat.cast : ℕ → ℤ), baseGZ L s₀ e y *
        chartAlphabet (landingNeutralP L) (landingBaseG L s₀ e) ((x : ℤ) - y) =
      ∑ y ∈ U, baseGZ L s₀ e y * chartAlphabet (landingNeutralP L) (landingBaseG L s₀ e) ((x : ℤ) - y) := by
    refine Finset.sum_subset Finset.subset_union_right fun y hyU hyI => ?_
    have hy := (Finset.mem_union.mp hyU).resolve_right hyI
    have hxy : (x : ℤ) < y := by
      by_contra hle
      push Not at hle
      apply hyI
      refine Finset.mem_image.mpr ⟨y.toNat, Finset.mem_range.mpr (by have := hY0 y hy; omega), ?_⟩
      exact Int.toNat_of_nonneg (hY0 y hy)
    have : chartAlphabet (landingNeutralP L) (landingBaseG L s₀ e) ((x : ℤ) - y) = 0 := by
      unfold chartAlphabet; simp [show (x : ℤ) - y < 0 by omega]
    rw [this, mul_zero]
  rw [h1, h2, h3]

end SkewRibbonRecognition.Comparison
