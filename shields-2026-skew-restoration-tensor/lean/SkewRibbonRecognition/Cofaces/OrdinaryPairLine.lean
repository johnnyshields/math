-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryPairLine.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryPairLine.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryPairLine.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingFirstRespBlock
import SkewRibbonRecognition.Comparison.PairLandingLine

/-!
# The weight line of an active `PG` entry at an ordinary landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:first-response`, `ph:ordinary-pair`:
at a case-(a) landing with the whole data of `wholeData_ordinary_landing`, a nonzero `PG` entry
of the first matrix is a nonzero rational constant (the fine first matrix depends on the clock
alone), and so lies on the line `p + g = s + r + δ + t`, the weight relation of
`OrdinaryPairRat`.

* `ordinary_landing_PG_line`: the line, for the hypotheses of `wholeData_ordinary_landing`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints

variable {L : LandingData} {s t : ℕ}

theorem ordinary_landing_PG_line (o : OriginalMark L) (hc : L.μ.case = .a)
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (μ : ℕ)
    (hμ : ∃ j k, gradeDiff μ (cellProfile L.V).2 (cellProfile L.V').2 j k ≠ 0)
    (hfirst : ∀ g < μ, ∀ j k, gradeDiff g (cellProfile L.V).2 (cellProfile L.V').2 j k = 0)
    (hcur : LandingWaveCurrents L s t μ) (σ : Fin (landingRows L).card)
    (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width)
    (hne : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g) ≠ 0) :
    (p.val.toNat : ℤ) + g.val.toNat = s + L.μ.period.toNat + L.δ + t := by
  have hmix : ¬ L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  obtain ⟨hr1, hspan⟩ := period_span L.legal
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have nl := natListFacts hc hph
  obtain ⟨hBe, hCe⟩ := landing_lists_eq hc hph
  have h := finiteBlock_ordinary_landing o hc hph μ hμ hfirst hcur
  rw [hBe, hCe] at h
  obtain ⟨hDu₀, -⟩ := ordinary_fixed_units hc hph s L.M L.μ.period.toNat L.μ.width hrz rfl
    (natRows L) (natCols L t) nl.hBinj nl.hCinj nl.hρ nl.hκ nl.hlo
  have hD := isUnit_fine_fixedBlock L s t L.μ.period.toNat hmix _ _ hDu₀
  rw [hBe, hCe] at hD
  have fb := finiteBlockOut_of_conclusion h
  have hs := phase_mem_lowP hc hph
  have hl := landing_wholeLists hc hph
  have hin : ∀ o', inKind L o' = false → 0 ≤ (inPos L o' : ℤ) - L.δ := by
    intro o' ho'
    have := (outIn_kindInput o hph hc L.M L.μ.period.toNat L.μ.width hrz rfl
      (natRows L) (natCols L t) nl.hρ nl.hκ o').1
    simp only [inKind] at ho'
    exact this
  have hmates := fineMates_of_hasPhases hc hph
  have hmid : ∀ n : ℤ, 2 ≤ n → n ≤ L.M → ∀ i j,
      partialField (inFine L j) (fineF L t L.μ.period.toNat s L.δ
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t) (landingRows L).card) n i) = 0 := fun n h2 hn i j => by
    rcases hn.lt_or_eq with h' | h'
    · exact fb.mid n h2 h' i j
    · rw [h', fb.top i, map_zero]
  have hF2 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s L.δ
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) 2 o) = 0 := fun o j =>
    hmid 2 le_rfl (by have := L.span_ge; exact_mod_cast le_trans (by norm_num) this) o j
  have hAvan : ∀ c, c ≠ clockCoord L s → ∀ o j,
      partialField c (fineA t L.μ.period.toNat s L.δ
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t) (landingRows L).card) o j) = 0 :=
    fun c hc' o j => partialField_fineA_of_ne_clock hl hD hin hmates hF2
      (fun o j j' => fb.hess o j j') c hc' o j
  have hw : 0 ≤ L.μ.width := by positivity
  have d := wholeData_ordinary_landing o hc hph μ hμ hfirst hcur
  obtain ⟨q, hq⟩ := fineA_PG_rat hs hD hAvan p g
  have hqm : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g)
      = (q : CoordField (LandingCoords L)) := by
    rw [firstMatrix_eq_fineMap hw σ d, hq, map_ratCast]
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hne (by rw [hqm]; simp)
  exact pair_line_landing hw σ d p g q hq0 hqm

end SkewRibbonRecognition.Comparison
