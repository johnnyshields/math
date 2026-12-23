-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/SplB1Mono.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/SplB1Mono.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/SplB1Mono.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.SplQ1EntriesB1
import SkewRibbonRecognition.Cofaces.ToepMixedB1Mono
import SkewRibbonRecognition.Cofaces.MixedHHess
import SkewRibbonRecognition.Cofaces.ToepMixedConv

/-!
# The first-matrix entry at two private inputs is a clock monomial

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`: at a landing in the
mixed case `(d)` with the branch hypotheses, the entry `∂_{g₁}F₁(g₀)` is `a ϑ^m` with `∂_ϑ a = 0`
(`b1_entry_monomial`), from `mixed_b1_monomial_rat`, the Hessian vanishing `hHess_mixed` and the
second-order vanishing `fineMixed_outside_zero_of_block`.  The case of a zero entry is excluded
by the nonvanishing hypothesis.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

noncomputable local instance (priority := 2000) oreAlgB1 {ι : Type*} :
    Algebra ℚ (CoordField ι) := OreLocalization.instAlgebra

variable {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData} {s t : ℕ}

theorem b1_entry_monomial (hb : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L)
    (hc : L.μ.case = .d) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (hM3 : 3 ≤ L.M)
    (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (g₀ g₁ : OutsideG L.μ.E L.μ.width)
    (hne : partialField (inFine L (Sum.inr g₁)) (fineMixedF L t L.μ.period.toNat L.δ
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (Sum.inr g₀)) ≠ 0) :
    ∃ (a : CoordField (FineCoords L)) (m : ℤ), partialField (clockG L s) a = 0 ∧ a ≠ 0 ∧
      partialField (inFine L (Sum.inr g₁)) (fineMixedF L t L.μ.period.toNat L.δ
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (Sum.inr g₀)) =
        a * coordElt (clockG L s) ^ m := by
  obtain ⟨hs, -, hl, hD, -, -⟩ := mixed_private_hyps hc hph σ hσ
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  have nl := mixedListFacts hc hph
  have hB : (fun b => ((natRows L b : ℕ) : ℤ)) = listOf (landingRows L) (landingRows L).card :=
    funext nl.hB
  have hC : (fun c => ((natColsMix L s t c : ℕ) : ℤ)) =
      listOf (landingColsMix L s t) (landingRows L).card := funext nl.hC
  have hHess := hHess_mixed hb hcurE hc hph σ hσ (Sum.inr g₀) (Sum.inr g₁)
  rw [hB, hC] at hHess
  have hF2 : ∀ o j, partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 2 o) = 0 :=
    fun o j => fineMixed_outside_zero_of_block hb hcurE hc hph σ hσ (m := 2) le_rfl
      (by omega) o j
  rcases mixed_b1_monomial_rat hl hD (fun o => hin_landing o) (mixed_lowP_mate hc hph)
      (mixed_lowG_mate hc hph) σ hσ hs hF2 (Sum.inr g₀) (Sum.inr g₁) hHess (by omega) with h | ⟨c, m, -, hx⟩
  · exact absurd h hne
  · refine ⟨(c : CoordField (FineCoords L)), m, ?_, ?_, hx⟩
    · have h := (partialField (clockG L s)).map_algebraMap c
      have e : algebraMap ℚ (CoordField (FineCoords L)) c = (c : CoordField (FineCoords L)) :=
        eq_ratCast _ c
      rw [e] at h
      exact h
    · intro h0
      apply hne
      rw [hx, h0, zero_mul]

theorem b1_entry_monomial_w (hb : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L)
    (hc : L.μ.case = .d) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (hM3 : 3 ≤ L.M)
    (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (g₀ g₁ : OutsideG L.μ.E L.μ.width)
    (hne : partialField (inFine L (Sum.inr g₁)) (fineMixedF L t L.μ.period.toNat L.δ
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (Sum.inr g₀)) ≠ 0) :
    ∃ (a : CoordField (FineCoords L)) (m : ℤ),
      ((s : ℤ) - t) * m = (s : ℤ) + L.μ.period.toNat + L.δ + t - (inPos L (Sum.inr g₀) : ℤ) -
        (inPos L (Sum.inr g₁) : ℤ) ∧ partialField (clockG L s) a = 0 ∧ a ≠ 0 ∧
      partialField (inFine L (Sum.inr g₁)) (fineMixedF L t L.μ.period.toNat L.δ
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (Sum.inr g₀)) =
        a * coordElt (clockG L s) ^ m := by
  obtain ⟨hs, -, hl, hD, -, -⟩ := mixed_private_hyps hc hph σ hσ
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  have nl := mixedListFacts hc hph
  have hB : (fun b => ((natRows L b : ℕ) : ℤ)) = listOf (landingRows L) (landingRows L).card :=
    funext nl.hB
  have hC : (fun c => ((natColsMix L s t c : ℕ) : ℤ)) =
      listOf (landingColsMix L s t) (landingRows L).card := funext nl.hC
  have hHess := hHess_mixed hb hcurE hc hph σ hσ (Sum.inr g₀) (Sum.inr g₁)
  rw [hB, hC] at hHess
  have hF2 : ∀ o j, partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 2 o) = 0 :=
    fun o j => fineMixed_outside_zero_of_block hb hcurE hc hph σ hσ (m := 2) le_rfl
      (by omega) o j
  rcases mixed_b1_monomial_rat hl hD (fun o => hin_landing o) (mixed_lowP_mate hc hph)
      (mixed_lowG_mate hc hph) σ hσ hs hF2 (Sum.inr g₀) (Sum.inr g₁) hHess (by omega) with h | ⟨c, m, hm, hx⟩
  · exact absurd h hne
  · refine ⟨(c : CoordField (FineCoords L)), m, hm, ?_, ?_, hx⟩
    · have h := (partialField (clockG L s)).map_algebraMap c
      have e : algebraMap ℚ (CoordField (FineCoords L)) c = (c : CoordField (FineCoords L)) :=
        eq_ratCast _ c
      rw [e] at h
      exact h
    · intro h0
      apply hne
      rw [hx, h0, zero_mul]
end SkewRibbonRecognition
