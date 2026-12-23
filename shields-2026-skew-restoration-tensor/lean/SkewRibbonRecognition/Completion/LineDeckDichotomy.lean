-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineDeckDichotomy.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineDeckDichotomy.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineDeckDichotomy.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineDeckHalf
import SkewRibbonRecognition.Comparison.ClippedWaveWiring
import SkewRibbonRecognition.Comparison.LandingFirstRespShape

/-!
# The pure `PG` dichotomy of `ph:gradient`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, the negative and empty
cases.  The cutoff equations give `H_a C_PP = 0`, `J_a C_GG = 0`, `K_a C_PG = 0`; either some
`K_a` is nonzero, or all vanish.

* `LandingPurePG L s t σ`: the numerator and denominator blocks of the first matrix vanish.  This
  is all that `OrdinaryShape` consumes of the gradient equation.
* `purePG_of_gradientEq`: the diagonal gradient equation with `H, J ≠ 0` gives `LandingPurePG`.
* `ordinaryShape_of_purePG`: `OrdinaryShape` from `LandingPurePG` and the killing conclusions.
* `LandingBranchI`: the statement of the branch where some `K_a` is nonzero.
* `landingPurePG_of_dichotomy`: `LandingPurePG` from `LandingBranchI` and the proved branch where
  every `K_a` vanishes, which forces a half-turn pair.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints

variable {L : LandingData}

/-- **Pure `PG`**: the numerator block and the denominator block of the first matrix vanish. -/
def LandingPurePG (L : LandingData) (s t : ℕ) (σ : Fin (landingRows L).card) : Prop :=
  (∀ p p' : OutsideP L.μ.E L.μ.width,
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inl p') = 0) ∧
    ∀ g g' : OutsideG L.μ.E L.μ.width,
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr g) (.inr g') = 0

variable {s t M : ℕ}

/-- The first matrix is the image of the fine first matrix, so it is skew and outside constant. -/
theorem firstMatrix_killing (hw : 0 ≤ L.μ.width) (σ : Fin (landingRows L).card)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) M)
    (hk : FineKilling L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card)) :
    (∀ i j, firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) i j =
      -firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) j i) ∧
    ∀ k i j, outsideDer (landingPC L) (landingGC L) k
      (firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) i j) = 0 := by
  classical
  let _ : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  have hfm := firstMatrix_eq_fineMap hw σ d
  refine ⟨fun i j => ?_, fun k i j => ?_⟩
  · rw [hfm, hfm, hk.skew i j, map_neg]
  · rw [hfm, outsideDer_eq, partialField_inCoord_fineMap, hk.const, map_zero]

/-- **The gradient equation gives pure `PG`** (the curl step of `ph:gradient`). -/
theorem purePG_of_gradientEq (hw : 0 ≤ L.μ.width) (σ : Fin (landingRows L).card)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) M)
    (hk : FineKilling L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card))
    (hgrad : LandingGradientEq L s t σ) : LandingPurePG L s t σ := by
  classical
  let _ : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  obtain ⟨hskew, hconst⟩ := firstMatrix_killing hw σ d hk
  obtain ⟨H, J, Φ, S, hH, hJ, hHc, hJc, hΦ, heq⟩ := hgrad
  have hcurl := curl_of_gradient (outsideDer (landingPC L) (landingGC L))
    (outsideCoord (landingPC L) (landingGC L))
    (outsideDer_coord (inCoord_injective (L := L)))
    (fun i j f => outsideDer_comm i j f) (firstMatrix (landingPC L) (landingGC L)
      (landingF₁ L s t σ)) hskew H J (fun k i j => hconst k i j) hHc hJc Φ S hΦ heq
  exact ⟨fun p p' => (mul_eq_zero.mp (hcurl.1 p p')).resolve_left hH,
    fun g g' => (mul_eq_zero.mp (hcurl.2 g g')).resolve_left hJ⟩

/-- **`OrdinaryShape` from pure `PG`.**  The gradient equation enters `ordinaryShape_of_gradient`
only through the vanishing of the two diagonal blocks. -/
theorem ordinaryShape_of_purePG (hw : 0 ≤ L.μ.width) (σ : Fin (landingRows L).card)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) M)
    (hk : FineKilling L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card))
    (hpg : LandingPurePG L s t σ) : OrdinaryShape L s t σ := by
  classical
  let _ : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  set B₀ := listOf (landingRows L) (landingRows L).card
  set C₀ := listOf (landingColsOrd L t) (landingRows L).card
  have hfm := firstMatrix_eq_fineMap hw σ d
  obtain ⟨hskew', hconst⟩ := firstMatrix_killing hw σ d hk
  refine ⟨hpg.1, hpg.2, hskew', fun i k => ?_⟩
  have hrem : landingF₁ L s t σ i - ∑ j, firstMatrix (landingPC L) (landingGC L)
        (landingF₁ L s t σ) i j * outsideCoord (landingPC L) (landingGC L) j
      = PowerSeries.coeff 1 (wholeTwistMap L s
          (fineF L t L.μ.period.toNat s L.δ B₀ C₀ 0 i))
        + fineMap L (fineB t L.μ.period.toNat s L.δ B₀ C₀ i) := by
    rw [landingF₁_eq_wholeResp d.hmix hw s t σ, wholeResp_one_eq d, fineB, map_sub, map_sum]
    have : ∀ j, outsideCoord (landingPC L) (landingGC L) j
        = fineMap L (coordElt (inFine L j)) := fun j => by
      rw [fineMap_coordElt, fineEmb_inFine, ← coordElt_inCoord]
    simp only [hfm, this, map_mul]
    ring
  rw [hrem, map_add, outsideDer_eq, outsideDer_eq, der_coeff_wholeTwistMap, d.h0, map_zero,
    map_zero, zero_add, partialField_inCoord_fineMap, d.hb, map_zero]

/-- **Branch (i) of `ph:gradient`**: when some cutoff `K_a` is nonzero the first matrix is pure
`PG`.  In the paper the numerator block vanishes by the opposite own field, whose first-response
equation would otherwise give a nonzero `GG` entry against the proved opposite `C_GG = 0`, and the
denominator block by `ph:all-J`. -/
def LandingBranchI (L : LandingData) (s t : ℕ) (σ : Fin (landingRows L).card) : Prop :=
  ¬ LineTail.LandingAllKZero L s → LandingPurePG L s t σ

/-- **The dichotomy of `ph:gradient`.**  If some `K_a` is nonzero the hypothesis `LandingBranchI`
gives pure `PG`.  If every `K_a` vanishes, the landing is a half-turn pair (`V' = V*`, since
`V' = V` is excluded) and the half-turn pipeline gives the gradient equation and then pure
`PG`. -/
theorem landingPurePG_of_dichotomy {r v : ℕ} (hw : 0 ≤ L.μ.width) (σ : Fin (landingRows L).card)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) L.M)
    (hk : FineKilling L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card))
    (B₀ C₀ : Fin (landingRows L).card → ℕ)
    (hB : ∀ b, (B₀ b : ℤ) = listOf (landingRows L) (landingRows L).card b)
    (hC : ∀ c, (C₀ c : ℤ) = listOf (landingColsOrd L t) (landingRows L).card c)
    (hr : r = L.μ.period.toNat) {Q β τ : ℕ} (D : RotSameData L s t r v B₀ C₀ Q β τ)
    (hτ : τ ≤ 1) (T : WaveTransportsRot L s t r v B₀ C₀ Q β)
    (hI : LandingBranchI L s t σ) : LandingPurePG L s t σ := by
  by_cases h : LineTail.LandingAllKZero L s
  · have hhalf : HalfTurnPair L := by
      rcases LineTail.coarse_of_allKZero h with ⟨t', ht⟩ | hr'
      · exact absurd ht (L.ne t')
      · exact hr'
    exact purePG_of_gradientEq hw σ d hk
      (landingGradientEq_of_halfTurn_rot hw σ d B₀ C₀ hB hC hr D hτ T hhalf)
  · exact hI h

end SkewRibbonRecognition.Comparison
