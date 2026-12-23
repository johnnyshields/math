-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ChartRowRelation.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ChartRowRelation.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ChartRowRelation.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.OrdPinSchur
import SkewRibbonRecognition.Completion.CaseBBlockZero
import SkewRibbonRecognition.Cofaces.ChartBaseSystem
import SkewRibbonRecognition.Comparison.NeutralChartSupport

/-!
# The row relation of the landing chart

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`.  The wave-free chart alphabet
`h = P / G` of a landing satisfies `H G = P` coefficientwise,
`∑_{y ≤ x} G_y h_{x-y} = P_x` (`base_HG_coeff`), where `P = landingBaseP` carries the returned shift
`returnedShift` and `G = landingBaseG`.  Together with `cellProfile_rotate_eq` this is the input of
`shift_defect` on the side of `J`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing

variable {L : LandingData}

theorem base_HG_coeff (s t x : ℕ) :
    ∑ y ∈ Finset.range (x + 1), (landingBaseG L s t).coeff y *
        landingBaseAlphabet L s t ((x : ℤ) - y) = (landingBaseP L s).coeff x := by
  have hHG : ((landingBaseP L s : PowerSeries (CoordField (LandingCoords L))) *
      landingBaseGinv (L := L) s t) * (landingBaseG L s t : PowerSeries (CoordField (LandingCoords L)))
      = (landingBaseP L s : PowerSeries (CoordField (LandingCoords L))) := by
    rw [mul_assoc, landingBaseGinv_mul, mul_one]
  have := congrArg (PowerSeries.coeff x) hHG
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at this
  rw [Polynomial.coeff_coe] at this
  rw [← this]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hyx : y ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
  simp only [Polynomial.coeff_coe, landingBaseAlphabet, chartAlphabet]
  rw [if_neg (by omega), landingBaseGinv]
  congr 3 <;> omega


theorem landingBaseAlphabet_neg (s t : ℕ) {n : ℤ} (hn : n < 0) :
    landingBaseAlphabet L s t n = 0 := by
  unfold landingBaseAlphabet chartAlphabet; simp [hn]

/-- The coefficient function `y ↦ G_y` on `ℤ`, zero below zero. -/
noncomputable def baseGZ (L : LandingData) (s t : ℕ) (y : ℤ) : CoordField (LandingCoords L) :=
  if 0 ≤ y then (landingBaseG L s t).coeff y.toNat else 0

end SkewRibbonRecognition.Comparison

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) {s t : ℤ}
  (hph : L.μ.IsPhases s t)
include hc hW hph

/-- **The row relation of `J`'s chart over the columns of `J`.**  At a row `x` of `J`,
`∑_{y ∈ Y_J} G_y h_{x-y}` is the coefficient of the returned shift at `x`: the neutral numerator
vanishes at the rows of `J`. -/
theorem J_row_relation (x : ℕ) (hx : (x : ℤ) ∈ betaX L.μ.E) :
    ∑ y ∈ betaY L.μ.E, baseGZ L s.toNat t.toNat y *
        landingBaseAlphabet L s.toNat t.toNat ((x : ℤ) - y) =
      (returnedShift L.M L.μ.period.toNat s.toNat (landingR L)).coeff x := by
  classical
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hl hW hc hph
  have hmix : ¬ L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  have hP : (landingBaseP L s.toNat).coeff x =
      (returnedShift L.M L.μ.period.toNat s.toNat (landingR L)).coeff x := by
    rw [landingBaseP_eq_neutral L _ hmix, Polynomial.coeff_add,
      coeff_landingNeutralP_eq_zero _ (Or.inl hx) (by omega) (by omega), zero_add]
  rw [← hP, ← base_HG_coeff]
  have hY0 : ∀ y ∈ betaY L.μ.E, 0 ≤ y := fun y hy =>
    ((mem_betaY_iff_Yw hl.1.1 y).mp hy).1
  set U : Finset ℤ := betaY L.μ.E ∪ (Finset.range (x + 1)).image (Nat.cast : ℕ → ℤ) with hU
  have h1 : ∑ y ∈ betaY L.μ.E, baseGZ L s.toNat t.toNat y *
      landingBaseAlphabet L s.toNat t.toNat ((x : ℤ) - y) =
      ∑ y ∈ U, baseGZ L s.toNat t.toNat y * landingBaseAlphabet L s.toNat t.toNat ((x : ℤ) - y) := by
    refine Finset.sum_subset Finset.subset_union_left fun y hyU hyY => ?_
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ((Finset.mem_union.mp hyU).resolve_left hyY)
    have : (landingBaseG L s.toNat t.toNat).coeff n = 0 :=
      coeff_landingBaseG_support hc hW hph n hyY
    simp [baseGZ, this]
  have h2 : ∑ n ∈ Finset.range (x + 1), (landingBaseG L s.toNat t.toNat).coeff n *
      landingBaseAlphabet L s.toNat t.toNat ((x : ℤ) - n) =
      ∑ y ∈ (Finset.range (x + 1)).image (Nat.cast : ℕ → ℤ), baseGZ L s.toNat t.toNat y *
        landingBaseAlphabet L s.toNat t.toNat ((x : ℤ) - y) := by
    rw [Finset.sum_image (fun a _ b _ h => by exact_mod_cast h)]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [baseGZ]
  have h3 : ∑ y ∈ (Finset.range (x + 1)).image (Nat.cast : ℕ → ℤ), baseGZ L s.toNat t.toNat y *
        landingBaseAlphabet L s.toNat t.toNat ((x : ℤ) - y) =
      ∑ y ∈ U, baseGZ L s.toNat t.toNat y * landingBaseAlphabet L s.toNat t.toNat ((x : ℤ) - y) := by
    refine Finset.sum_subset Finset.subset_union_right fun y hyU hyI => ?_
    have hy := (Finset.mem_union.mp hyU).resolve_right hyI
    have hxy : (x : ℤ) < y := by
      by_contra hle
      push Not at hle
      apply hyI
      refine Finset.mem_image.mpr ⟨y.toNat, Finset.mem_range.mpr (by have := hY0 y hy; omega), ?_⟩
      exact Int.toNat_of_nonneg (hY0 y hy)
    rw [Comparison.landingBaseAlphabet_neg (L := L) s.toNat t.toNat (n := (x : ℤ) - y) (by omega), mul_zero]
  rw [h1, h2, h3]

end SkewRibbonRecognition
