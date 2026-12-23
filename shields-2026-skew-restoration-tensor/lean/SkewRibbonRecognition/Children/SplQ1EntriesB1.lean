-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/SplQ1EntriesB1.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/SplQ1EntriesB1.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/SplQ1EntriesB1.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.SplFineSkew
import SkewRibbonRecognition.Children.SplThetaF1
import SkewRibbonRecognition.Children.SplTwistClockInt
import SkewRibbonRecognition.Cofaces.MixedQ1Instances
import SkewRibbonRecognition.Cofaces.ToepMixedBlockHyps

/-!
# `Q1Entries` from the clock-monomial form of a first-matrix entry

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`.  For two outside `G`
inputs `g₀, g₁` with `0 ≤ g - δ`, the clock-substituted entries `e₀ = q1Entry … g₁ β₀ 0` and
`e₁ = q1Entry … g₀ β₁ 0` of the `q = 1` identity (`β = (g - δ).toNat`) are the twists of
`-∂_{g₁}F₁(g₀)` and `-∂_{g₀}F₁(g₁)` (`F_{G} = -Θ_{g-δ}`).  If `∂_{g₁}F₁(g₀) = a ϑ^m` with
`∂_ϑ a = 0` then, by skewness of the first matrix, `Q1Entries` holds with
`ρ_n = [u^n] twistClockSeries m` (`q1Entries_of_b1`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

variable {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData} {s t : ℕ}

theorem q1Entries_of_b1 (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L)
    (hc : L.μ.case = .d) (hph0 : L.μ.IsPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card)
    (hσ : natColsMix L s t σ = s)
    (g₀ g₁ : OutsideG L.μ.E L.μ.width)
    (h0 : 0 ≤ (g₀.val.toNat : ℤ) - L.δ) (h1 : 0 ≤ (g₁.val.toNat : ℤ) - L.δ)
    (a : CoordField (FineCoords L)) (m : ℤ)
    (hmono : partialField (inFine L (Sum.inr g₁)) (fineMixedF L t L.μ.period.toNat L.δ
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (Sum.inr g₀)) =
      a * coordElt (clockG L s) ^ m)
    (ha : partialField (clockG L s) a = 0) (ha0 : a ≠ 0) :
    ∃ c : CoordField (LandingCoords L), c ≠ 0 ∧
      Q1Entries (q1Entry L s t (natRows L) (natColsMix L s t) σ g₁
          (((g₀.val.toNat : ℤ) - L.δ).toNat) 0)
        (q1Entry L s t (natRows L) (natColsMix L s t) σ g₀
          (((g₁.val.toNat : ℤ) - L.δ).toNat) 0) c
        (fun k => PowerSeries.coeff k (twistClockSeries L s m)) := by
  have hW : L.μ.W.Nonempty := nonempty_of_mixed L.legal (Or.inr hc)
  have hph : L.μ.HasPhases (s : ℤ) (t : ℤ) := Or.inr ⟨hW, hph0⟩
  have nl := mixedListFacts hc hph
  have hB : (fun b => ((natRows L b : ℕ) : ℤ)) = listOf (landingRows L) (landingRows L).card :=
    funext nl.hB
  have hC : (fun c => ((natColsMix L s t c : ℕ) : ℤ)) =
      listOf (landingColsMix L s t) (landingRows L).card := funext nl.hC
  have hσ' : listOf (landingColsMix L s t) (landingRows L).card σ = s := by
    rw [← nl.hC σ, hσ]
  have hsk := fine_skew_of_landing_skew hb hcur hc hph0 σ hσ' g₀ g₁
  have e0 := partial_fineMixedF_one_inr (L := L) t L.μ.period.toNat L.δ
    (listOf (landingRows L) (landingRows L).card)
    (listOf (landingColsMix L s t) (landingRows L).card) σ g₀
    (((g₀.val.toNat : ℤ) - L.δ).toNat) (by simp only [inPos, Sum.elim_inr]; exact Int.toNat_of_nonneg h0) (Sum.inr g₁)
  have e1 := partial_fineMixedF_one_inr (L := L) t L.μ.period.toNat L.δ
    (listOf (landingRows L) (landingRows L).card)
    (listOf (landingColsMix L s t) (landingRows L).card) σ g₁
    (((g₁.val.toNat : ℤ) - L.δ).toNat) (by simp only [inPos, Sum.elim_inr]; exact Int.toNat_of_nonneg h1) (Sum.inr g₀)
  have hx₀' : partialField (inFine L (Sum.inr g₁)) (PowerSeries.coeff (0 + 1)
      (mixedTheta (alphabet (fineH L t)) L.μ.period.toNat
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ
        ((((g₀.val.toNat : ℤ) - L.δ).toNat : ℕ) : ℤ))) =
      (-a) * coordElt (clockG L s) ^ m := by
    rw [neg_mul, ← hmono, e0, neg_neg]
  have hx₁' : partialField (inFine L (Sum.inr g₀)) (PowerSeries.coeff (0 + 1)
      (mixedTheta (alphabet (fineH L t)) L.μ.period.toNat
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ
        ((((g₁.val.toNat : ℤ) - L.δ).toNat : ℕ) : ℤ))) =
      -((-a) * coordElt (clockG L s) ^ m) := by
    rw [neg_mul, neg_neg]
    linear_combination e1 - hsk + hmono
  have hna : partialField (clockG L s) (-a) = 0 := by rw [map_neg, ha, neg_zero]
  obtain ⟨c, hc0, hE⟩ := q1Entries_of_euler_int_ne s _ _ (-a) m hx₀' hx₁' hna (neg_ne_zero.mpr ha0)
  refine ⟨c, hc0, ?_⟩
  have hq0 : q1Entry L s t (natRows L) (natColsMix L s t) σ g₁
      (((g₀.val.toNat : ℤ) - L.δ).toNat) 0 = fun n => PowerSeries.coeff n (mixedTwistMap L s
      (partialField (inFine L (Sum.inr g₁)) (PowerSeries.coeff (0 + 1)
        (mixedTheta (alphabet (fineH L t)) L.μ.period.toNat
          (listOf (landingRows L) (landingRows L).card)
          (listOf (landingColsMix L s t) (landingRows L).card) σ
          ((((g₀.val.toNat : ℤ) - L.δ).toNat : ℕ) : ℤ))))) := by
    funext n; unfold q1Entry; rw [hB, hC]
  have hq1 : q1Entry L s t (natRows L) (natColsMix L s t) σ g₀
      (((g₁.val.toNat : ℤ) - L.δ).toNat) 0 = fun n => PowerSeries.coeff n (mixedTwistMap L s
      (partialField (inFine L (Sum.inr g₀)) (PowerSeries.coeff (0 + 1)
        (mixedTheta (alphabet (fineH L t)) L.μ.period.toNat
          (listOf (landingRows L) (landingRows L).card)
          (listOf (landingColsMix L s t) (landingRows L).card) σ
          ((((g₁.val.toNat : ℤ) - L.δ).toNat : ℕ) : ℤ))))) := by
    funext n; unfold q1Entry; rw [hB, hC]
  rw [hq0, hq1]
  exact hE

end SkewRibbonRecognition.Comparison
