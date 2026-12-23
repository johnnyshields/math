-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedBlockHyps.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedBlockHyps.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedBlockHyps.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedFiniteBlockBranch
import SkewRibbonRecognition.Cofaces.ToepMixedHhom
import SkewRibbonRecognition.Cofaces.ToepMixedHyps
import SkewRibbonRecognition.Comparison.LandingMixed6Mates
import SkewRibbonRecognition.Cofaces.ToepMixedRat

/-!
# The scaling data of the second response at a branch context

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:finite-block`, `ph:vanishing`: at a
mixed landing of a branch context with `CurrentEq`, the outside derivatives of `F_m` vanish for
`2 ≤ m ≤ M`, and the mates exist, so the clock data and scaling relation of `F₂` and of
`∂_ϑ F₁` hold with no hypothesis beyond the clock-freeness of the first row.

* `fineMixed_outside_zero_of_block`.
* `mixed_b2_hhom_landing`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

attribute [local instance] Classical.propDecidable

variable {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData} {s t : ℕ}

theorem fineMixed_outside_zero_of_block (hb : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L)
    (hc : L.μ.case = .d) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s) {m : ℤ} (hm2 : 2 ≤ m)
    (hmM : m ≤ L.M) (o : OutIn L) (j : OutIn L) :
    partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ m o) = 0 := by
  have nl := mixedListFacts hc hph
  have hB : (fun b => ((natRows L b : ℕ) : ℤ)) = listOf (landingRows L) (landingRows L).card :=
    funext nl.hB
  have hC : (fun c => ((natColsMix L s t c : ℕ) : ℤ)) =
      listOf (landingColsMix L s t) (landingRows L).card := funext nl.hC
  obtain ⟨h1, h2, -⟩ := mixedFiniteBlock_of_current hb hcurE hc hph σ hσ
  rw [hB, hC] at h1 h2
  rcases lt_or_eq_of_le hmM with hlt | heq
  · exact h2 m hm2 hlt o j
  · rw [heq, h1 o, map_zero]

theorem mixed_b2_hhom_landing (hb : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L)
    (hc : L.μ.case = .d) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (hM3 : 3 ≤ L.M)
    (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - L.δ) (o : OutIn L)
    (hAconst : ∀ j, partialField (clockG L s) (partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 1 o)) = 0)
    (ρ w₂ w₁ : ℕ) (hρ : (ρ : ℤ) = (s : ℤ) - t)
    (hw₂ : (w₂ : ℤ) = s - ((inPos L o : ℤ) - L.δ) + L.μ.period.toNat * 2)
    (hw₁ : (w₁ : ℤ) = (L.μ.period.toNat : ℤ) + t - (inPos L o : ℤ) + L.δ) :
    (∃ P Q : Polynomial ℚ, Q ≠ 0 ∧
      Q.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt (clockG L s)) ≠ 0 ∧
      fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
          (listOf (landingColsMix L s t) (landingRows L).card) σ 2 o *
          Q.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt (clockG L s)) =
        P.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt (clockG L s)) ∧
      P.comp (Polynomial.C ((2 : ℚ) ^ ρ) * Polynomial.X) * Q =
        Polynomial.C ((2 : ℚ) ^ w₂) * P *
          Q.comp (Polynomial.C ((2 : ℚ) ^ ρ) * Polynomial.X)) ∧
    (∃ P Q : Polynomial ℚ, Q ≠ 0 ∧
      Q.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt (clockG L s)) ≠ 0 ∧
      partialField (clockG L s) (fineMixedF L t L.μ.period.toNat L.δ
          (listOf (landingRows L) (landingRows L).card)
          (listOf (landingColsMix L s t) (landingRows L).card) σ 1 o) *
          Q.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt (clockG L s)) =
        P.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt (clockG L s)) ∧
      P.comp (Polynomial.C ((2 : ℚ) ^ ρ) * Polynomial.X) * Q =
        Polynomial.C ((2 : ℚ) ^ w₁) * P *
          Q.comp (Polynomial.C ((2 : ℚ) ^ ρ) * Polynomial.X)) := by
  obtain ⟨hs, -, hl, hD, -, -⟩ := mixed_private_hyps hc hph σ hσ
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  exact mixed_b2_hhom hl hD hin (mixed_lowP_mate hc hph) (mixed_lowG_mate hc hph) σ hσ hs
    (by omega)
    (fun o j => fineMixed_outside_zero_of_block hb hcurE hc hph σ hσ (m := 2) le_rfl
      (by omega) o j)
    (fun o j => fineMixed_outside_zero_of_block hb hcurE hc hph σ hσ (m := 3) (by omega)
      (by omega) o j)
    o hAconst ρ w₂ w₁ hρ hw₂ hw₁

end SkewRibbonRecognition
