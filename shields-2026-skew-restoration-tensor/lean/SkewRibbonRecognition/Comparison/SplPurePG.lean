-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplPurePG.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplPurePG.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplPurePG.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplRowRecursion

/-!
# Decomposition of the pure `PG` cutoff input

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`.  Under the vanishing of the
`PP` and `GG` blocks of the first matrix (`C_PP = C_GG = 0`), the linear part of the whole
response at every order `2 ≤ n ≤ M` is zero, so `wholeResp n o = wholeConst n o`
(`wholeResp_eq_const_of_pure`).  Hence `PurePGCutoffInput` reduces to the cutoff sum of the
constants (`ConstResidue`), which are outside constant by `wholeConst_const`
(`purePG_of_constResidue`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing

variable {L : LandingData} {k : ℕ} {s t : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ} {M : ℕ}

/-- **With pure `PG` first matrix, the whole response is its constant part.** -/
theorem wholeResp_eq_const_of_pure (d : WholeData L s t δ B₀ C₀ M)
    (hPP : ∀ p p' : OutsideP L.μ.E L.μ.width,
      fineA t L.μ.period.toNat s δ B₀ C₀ (.inl p) (.inl p') = 0)
    (hGG : ∀ g g' : OutsideG L.μ.E L.μ.width,
      fineA t L.μ.period.toNat s δ B₀ C₀ (.inr g) (.inr g') = 0)
    (n : ℕ) (hn : 2 ≤ n) (o : OutIn L) :
    wholeResp L s t δ B₀ C₀ n o = wholeConst L s t δ B₀ C₀ n o := by
  rw [wholeResp_matrix s t d.hmix d.hs d.hr δ B₀ C₀ d.lists d.hD d.hin d.coh n hn o]
  letI : Algebra ℚ (CoordField (FineCoords L)) := OreLocalization.instAlgebra
  have hcl : (coordElt (clockCoord L s) : CoordField (FineCoords L)) ≠ 0 := by
    intro h
    have := partialField_coordElt (ι := FineCoords L) (clockCoord L s) (clockCoord L s)
    rw [h, map_zero, if_pos rfl] at this
    exact zero_ne_one this
  have hz : ∀ j, WholeMatrix (fun i j => fineMap L (d.coh.C i j))
      (fun m => PowerSeries.coeff m (clockSeries L s)⁻¹)
      (fun m => PowerSeries.coeff m (clockSeries L s)) n o j = 0 := by
    intro j
    rcases o with p | g <;> rcases j with p' | g'
    · have h := d.coh.hPP p p'
      rw [hPP] at h
      have : d.coh.C (.inl p) (.inl p') = 0 := by
        have := (mul_eq_zero.mp h.symm).resolve_right (inv_ne_zero hcl)
        exact this
      simp [WholeMatrix, this]
    · simp [WholeMatrix]
    · simp [WholeMatrix]
    · have h := d.coh.hGG g g'
      rw [hGG] at h
      have : d.coh.C (.inr g) (.inr g') = 0 :=
        (mul_eq_zero.mp h.symm).resolve_left hcl
      simp [WholeMatrix, this]
  simp [hz]

/-- The cutoff sum of the order-`≥ 2` constants, minus the leading constants
`d_0 R_n + d_1 R_{n-1}`, vanishes: the residue of `PurePGCutoffInput` once the linear parts are
gone. -/
def ConstResidue (L : LandingData) (s t : ℕ) (B₀ C₀ : Fin k → ℤ)
    (d₀ d₁ : OutIn L → CoordField (LandingCoords L)) (a : ℕ) (o : OutIn L) : Prop :=
  ∑ n ∈ Finset.Icc 2 L.M, cutoffCoeff L.M a (landingArray L s) n *
    (wholeConst L s t L.δ B₀ C₀ n o
      - (d₀ o * PowerSeries.coeff n (clockSeries L s)
        + d₁ o * PowerSeries.coeff (n - 1) (clockSeries L s))) = 0

/-- **`PurePGCutoffInput` from the pure `PG` blocks and the constant residue.** -/
theorem purePG_of_constResidue (d : WholeData L s t L.δ B₀ C₀ L.M)
    (hPP : ∀ p p' : OutsideP L.μ.E L.μ.width,
      fineA t L.μ.period.toNat s L.δ B₀ C₀ (.inl p) (.inl p') = 0)
    (hGG : ∀ g g' : OutsideG L.μ.E L.μ.width,
      fineA t L.μ.period.toNat s L.δ B₀ C₀ (.inr g) (.inr g') = 0)
    (d₀ d₁ : OutIn L → CoordField (LandingCoords L)) (a : ℕ) (o : OutIn L)
    (h : ConstResidue L s t B₀ C₀ d₀ d₁ a o) :
    PurePGCutoffInput L s t B₀ C₀ d₀ d₁ a o := by
  unfold PurePGCutoffInput
  rw [← h]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' := Finset.mem_Icc.mp hn
  unfold respRest
  rw [wholeResp_eq_const_of_pure d hPP hGG n hn'.1 o]

end SkewRibbonRecognition.Comparison
