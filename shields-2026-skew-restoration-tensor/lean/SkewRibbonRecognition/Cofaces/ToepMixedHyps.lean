-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedHyps.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedHyps.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedHyps.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedF0Zero
import SkewRibbonRecognition.Comparison.LandingMixed5Block
import SkewRibbonRecognition.Comparison.LandingMixed5Units

/-!
# The hypotheses of the mixed second response hold at a mixed landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation`: every hypothesis of
`mixed_wave_second_response_private` holds at the native lists of a mixed landing with phases
`(s, t)` and the contact column `σ` of `s`: the clock lies in the low denominator positions, the
lists satisfy the substitution hypotheses, the fine fixed block is invertible, the mark rows and
mark columns are listed in aligned positions, and the contact row is a mark row.

* `mixed_private_hyps`.
* `mixed_second_response_at_landing`: the second response at a private input of a mixed landing,
  all hypotheses discharged.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

variable {L : LandingData} {s t : ℕ}

theorem mixed_private_hyps (hc : L.μ.case = .d) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s) :
    s ∈ lowGPositions L t ∧ L.μ.period.toNat ≠ 0 ∧
    MixedWholeLists L (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card) ∧
    IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card)).det ∧
    (∀ b, listOf (landingRows L) (landingRows L).card b ≤ L.μ.width ↔
      listOf (landingColsMix L s t) (landingRows L).card b ≤ L.μ.width) ∧
    listOf (landingRows L) (landingRows L).card σ ≤ L.μ.width := by
  obtain ⟨hr1, -⟩ := period_span L.legal
  have nl := mixedListFacts hc hph
  have hlo : ∀ b, listOf (landingRows L) (landingRows L).card b ≤ L.μ.width ↔
      listOf (landingColsMix L s t) (landingRows L).card b ≤ L.μ.width := fun b => by
    have := nl.hlo b
    rw [← nl.hB b, ← nl.hC b]
    exact_mod_cast this
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  have hu := (mixed_landing_units hc hph).1
  have hB : (fun b => ((natRows L b : ℕ) : ℤ)) = listOf (landingRows L) (landingRows L).card :=
    funext nl.hB
  have hC : (fun c => ((natColsMix L s t c : ℕ) : ℤ)) =
      listOf (landingColsMix L s t) (landingRows L).card := funext nl.hC
  rw [hB, hC] at hu
  refine ⟨mem_lowGPositions_clock hc hph, by omega, mixedWholeLists_landing hc hph,
    isUnit_fine_fixedBlock_mixed t L.μ.period.toNat _ _ hu, hlo, ?_⟩
  exact (hlo σ).mpr (by rw [hσ]; omega)

/-- **The second response at a private input of a mixed landing**, all hypotheses discharged. -/
theorem mixed_second_response_at_landing (hc : L.μ.case = .d)
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s) (o : OutIn L)
    (hi : (L.μ.width : ℤ) < (inPos L o : ℤ) - L.δ) :
    coeffZ 2 (mixedKindF (inKind L o) (landingAlphabet L s t) L.μ.period.toNat
        (listOf (landingRows L) (landingRows L).card) (listOf (landingColsMix L s t)
          (landingRows L).card) σ L.δ (inPos L o))
      = fineMap L (fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
          (listOf (landingColsMix L s t) (landingRows L).card) σ 2 o) +
        ∑ j : OutIn L, fineMap L (partialField (inFine L j)
            (fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
              (listOf (landingColsMix L s t) (landingRows L).card) σ 1 o)) *
            PowerSeries.coeff 1 (waveTail L j) -
        fineMap L (partialField (clockG L s)
            (fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
              (listOf (landingColsMix L s t) (landingRows L).card) σ 1 o)) *
          PowerSeries.coeff 1 (returnedTail L) := by
  have hmix : L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  obtain ⟨hs, hr, hl, hD, hlo, hσ'⟩ := mixed_private_hyps hc hph σ hσ
  exact mixed_wave_second_response_private hmix hs hr hl hD σ hlo hσ' o hi

end SkewRibbonRecognition
