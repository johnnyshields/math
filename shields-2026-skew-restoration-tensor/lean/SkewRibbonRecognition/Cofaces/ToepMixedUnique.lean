-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedUnique.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedUnique.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedUnique.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepMixedPRow

/-!
# The active row has the single entry `a_{g_k}`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:first-response`: at a branch context
with `CurrentEq`, the numerator entries of the row of a denominator input vanish, by
`F_{1,P} = 0` and the skew-symmetry of the first matrix of the finite block; if the nonzero
denominator entries lie on the weight line, the row has the single entry at the partner `g_k`.

* `mixed_row_unique`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgTMU {ι : Type*} :
    Algebra ℚ (CoordField ι) := OreLocalization.instAlgebra

variable {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData} {s t : ℕ}

theorem mixed_row_unique (hb : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L)
    (hc : L.μ.case = .d) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - L.δ)
    (go gk : OutsideG L.μ.E L.μ.width) (line : ℤ) (a : OutIn L → ℚ)
    (hA : ∀ j, fineMap L (partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (.inr go))) =
          (a j : CoordField (LandingCoords L)))
    (hk : (gk.val : ℤ) = line - go.val)
    (hline : ∀ g' : OutsideG L.μ.E L.μ.width, a (Sum.inr g') ≠ 0 → go.val + g'.val = line) :
    ∀ x, x ≠ (Sum.inr gk : OutIn L) → a x = 0 := by
  have nl := mixedListFacts hc hph
  have hB : (fun b => ((natRows L b : ℕ) : ℤ)) = listOf (landingRows L) (landingRows L).card :=
    funext nl.hB
  have hC : (fun c => ((natColsMix L s t c : ℕ) : ℤ)) =
      listOf (landingColsMix L s t) (landingRows L).card := funext nl.hC
  obtain ⟨-, -, h3, h4, -⟩ := mixedFiniteBlock_of_current hb hcurE hc hph σ hσ
  rw [hB, hC] at h3 h4
  obtain ⟨hs, -, hl, hD, -, -⟩ := mixed_private_hyps hc hph σ hσ
  have hF2 := fun o j => fineMixed_outside_zero_of_block hb hcurE hc hph σ hσ (m := 2) le_rfl
    (by have := L.span_ge; unfold LandingData.M at *; omega) o j
  have hP0 := fineMixed_P_zero hl hD hin (mixed_lowP_mate hc hph) σ hF2 h4
  have hGP := fineMixed_GP_zero h3 hP0
  have hProw : ∀ p : OutsideP L.μ.E L.μ.width, a (Sum.inl p) = 0 := by
    intro p
    have h0 := hA (.inl p)
    rw [hGP go p, map_zero] at h0
    haveI := charZero_coordField (LandingCoords L)
    exact_mod_cast h0.symm
  exact unique_of_line gk go.val line hk hline hProw

/-- **The weight-line premise of an active row.**  Every nonzero entry `∂_j F_{1,o}` of the first
row lies on the weight line `i_o + i_j = s + r + δ + t` (the exclusion of nonconstant clock powers,
`ph:matrix-powers`).  This is the single input from which the rationality of the row and its
clock-freeness follow. -/
def MixedRowOnLine (L : LandingData) (s t : ℕ) (σ : Fin (landingRows L).card) (o : OutIn L) : Prop :=
  ∀ j : OutIn L, partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 1 o) ≠ 0 →
    (inPos L o : ℤ) + inPos L j = s + L.μ.period.toNat + L.δ + t

/-- **The row of an active pair is rational and clock-free**, from the weight-line premise. -/
theorem mixed_row_data (hb : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L)
    (hc : L.μ.case = .d) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - L.δ) (o : OutIn L)
    (hOL : MixedRowOnLine L s t σ o) :
    ∃ a : OutIn L → ℚ, (∀ j, fineMap L (partialField (inFine L j)
        (fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
          (listOf (landingColsMix L s t) (landingRows L).card) σ 1 o)) =
          (a j : CoordField (LandingCoords L))) ∧
      ∀ j, partialField (clockG L s) (partialField (inFine L j)
        (fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
          (listOf (landingColsMix L s t) (landingRows L).card) σ 1 o)) = 0 := by
  have nl := mixedListFacts hc hph
  have hB : (fun b => ((natRows L b : ℕ) : ℤ)) = listOf (landingRows L) (landingRows L).card :=
    funext nl.hB
  have hC : (fun c => ((natColsMix L s t c : ℕ) : ℤ)) =
      listOf (landingColsMix L s t) (landingRows L).card := funext nl.hC
  obtain ⟨-, -, h3, h4, -⟩ := mixedFiniteBlock_of_current hb hcurE hc hph σ hσ
  rw [hB, hC] at h3 h4
  obtain ⟨hs, -, hl, hD, -, -⟩ := mixed_private_hyps hc hph σ hσ
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  have hF2 := fun o j => fineMixed_outside_zero_of_block hb hcurE hc hph σ hσ (m := 2) le_rfl
    (by have := L.span_ge; unfold LandingData.M at *; omega) o j
  have hrat : ∀ j, ∃ q : ℚ, partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 1 o) =
        (q : CoordField (FineCoords L)) := by
    intro j
    by_cases h0 : partialField (inFine L j)
        (fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
          (listOf (landingColsMix L s t) (landingRows L).card) σ 1 o) = 0
    · exact ⟨0, by rw [h0]; simp⟩
    · exact fineMixedA_rat_of_weight_zero hl hD hin (mixed_lowP_mate hc hph)
        (mixed_lowG_mate hc hph) σ hs (by omega) hσ hF2 h4 o j (hOL j h0)
  choose a ha using hrat
  refine ⟨a, fun j => ?_, fun j => ?_⟩
  · rw [ha j]; exact map_ratCast _ _
  · rw [ha j]
    have : ((a j : ℚ) : CoordField (FineCoords L)) = algebraMap ℚ _ (a j) := by simp
    rw [this]; exact (partialField (clockG L s)).map_algebraMap (a j)

end SkewRibbonRecognition
