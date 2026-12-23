-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryWaveSecondBranchH.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryWaveSecondBranchH.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryWaveSecondBranchH.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryWaveSecondBranch
import SkewRibbonRecognition.Cofaces.OrdinaryUniqueBranch
import SkewRibbonRecognition.Cofaces.OrdinaryPairSignMulBranchH

/-!
# The second response at an active numerator input, at phases of either kind

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`:
`firstMatrix_unique_branch` and `second_response_numerator_branch` for phases of either kind
(`HasPhases`), the empty finer included.

* `firstMatrix_unique_branchH`, `second_response_numerator_branchH`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

variable {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData} {s t : ℕ}

theorem firstMatrix_unique_branchH (hb : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L)
    (hc : L.μ.case = .a) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card)
    (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width)
    (hline : (p.val.toNat : ℤ) + g.val.toNat = s + L.μ.period.toNat + L.δ + t) :
    ∀ g' : OutsideG L.μ.E L.μ.width, g' ≠ g →
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g') = 0 := by
  classical
  have hph' := hph
  have Hb := emptyBaselineHyp_of_current (originalMark_of_branch hb) hcurE hc hph'
  obtain ⟨μ, hμ, hfirst⟩ := exists_first_grade L
  have hcur := landingWaveCurrents_of_first Hb μ hfirst
  have hw : 0 ≤ L.μ.width := by positivity
  intro g' hg'
  by_contra hne'
  have l1 := hline
  have l2 := ordinary_landing_PG_line Hb.o hc hph' μ hμ hfirst hcur σ p g' hne'
  apply hg'
  apply Subtype.ext
  have hv1 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp g.2).1).1
  have hv2 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp g'.2).1).1
  have : (0 : ℤ) ≤ L.μ.width := by positivity
  have e1 : ((g.val.toNat : ℕ) : ℤ) = g.val := Int.toNat_of_nonneg (by omega)
  have e2 : ((g'.val.toNat : ℕ) : ℤ) = g'.val := Int.toNat_of_nonneg (by omega)
  omega



theorem second_response_numerator_branchH (hb : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L)
    (hc : L.μ.case = .a) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card) (hsh : OrdinaryShape L s t σ)
    (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width)
    (hb2 : p.val - L.δ < L.μ.period)
    (hline : (p.val.toNat : ℤ) + g.val.toNat = s + L.μ.period.toNat + L.δ + t) :
    coeffZ 2 (kindF true (landingAlphabet L s t) L.μ.period.toNat s L.δ
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t) (landingRows L).card) (p.val.toNat : ℤ))
      = firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g) *
        landingX L (.inr (.inl (⟨L.M - 1, by have := L.span_ge; unfold LandingData.M; omega⟩,
          .inr g))) := by
  classical
  have hph' := hph
  have Hb := emptyBaselineHyp_of_current (originalMark_of_branch hb) hcurE hc hph'
  obtain ⟨μ, hμ, hfirst⟩ := exists_first_grade L
  have hcur := landingWaveCurrents_of_first Hb μ hfirst
  have d := wholeData_ordinary_landing Hb.o hc hph' μ hμ hfirst hcur
  obtain ⟨hA1, -⟩ := ordinary_landing_facts Hb.o hc hph' μ hμ hfirst hcur
  have hm := fineMates_of_hasPhases hc hph'
  have hM3 : 3 ≤ L.M := L.span_ge
  have hw : 0 ≤ L.μ.width := by positivity
  obtain ⟨hs1, -⟩ := ordWordsH L.legal hc hph
  have hp1 : (s : ℤ) + L.μ.period.toNat + L.δ - (p.val.toNat : ℤ) ≠ 0 := by
    obtain ⟨hr1, -⟩ := period_span L.legal
    obtain ⟨hp0, -⟩ := ordinary_active_indexH L p g
    have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
    have hpz : ((p.val.toNat : ℕ) : ℤ) = p.val := Int.toNat_of_nonneg (by omega)
    omega
  have hp2 : (s : ℤ) + 2 * L.μ.period.toNat + L.δ - (p.val.toNat : ℤ) ≠ 0 := by
    obtain ⟨hr1, -⟩ := period_span L.legal
    obtain ⟨hp0, -⟩ := ordinary_active_indexH L p g
    have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
    have hpz : ((p.val.toNat : ℕ) : ℤ) = p.val := Int.toNat_of_nonneg (by omega)
    omega
  have hPPf : ∀ p', fineA t L.μ.period.toNat s L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) (.inl p) (.inl p') = 0 := fun p' => by
    have h := hsh.1 p p'
    rw [firstMatrix_eq_fineMap hw σ d] at h
    exact (fineMap_injective (L := L)) (h.trans (map_zero _).symm)
  have hF2 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s L.δ
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) 2 o) = 0 :=
    fun o j => d.hmid 2 le_rfl (by omega) o j
  have hF3 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s L.δ
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) 3 o) = 0 :=
    fun o j => d.hmid 3 (by omega) hM3 o j
  have hfix : ∀ c ∈ moved L s, partialField c (fineF L t L.μ.period.toNat s L.δ
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) 0 (.inl p)) = 0 := by
    intro c hc'
    unfold moved at hc'
    rcases Finset.mem_insert.mp hc' with rfl | hc''
    · exact partialField_clock_fineF_zero d.lists d.hD d.hin hm d.hs d.h0 p hPPf
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hc''
      exact d.h0 (.inl p) j
  have e2 := fineF_two_inl_eq_zero d.lists d.hD d.hin hm d.hs hF2 hF3 p hp2
  have e1 := partialField_clock_fineF_one_inl d.lists d.hD d.hin hm d.hs hF2 hA1 d.hb p hp1 hPPf
  have h := wave_second_response' d (.inl p) hfix
  rw [e2, e1] at h
  simp only [map_zero, zero_add, mul_zero, add_zero] at h
  have hunique := firstMatrix_unique_branchH hb hcurE hc hph σ p g hline
  have hM2 : 2 ≤ L.M := by omega
  rw [show inPos L (.inl p) = p.val.toNat from rfl] at h
  refine h.trans ?_
  rw [Fintype.sum_sum_type]
  have hsum1 : ∑ x : OutsideP L.μ.E L.μ.width, fineMap L (fineA t L.μ.period.toNat s L.δ
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) (.inl p) (.inl x)) *
        PowerSeries.coeff 1 (waveTail L (.inl x)) = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [hPPf x, map_zero, zero_mul]
  rw [hsum1, zero_add, Finset.sum_eq_single g]
  · rw [coeff_one_waveTail hM2, ← firstMatrix_eq_fineMap hw σ d]
    simp
  · intro g' _ hg'
    rw [← firstMatrix_eq_fineMap hw σ d, hunique g' hg', zero_mul]
  · intro h'; exact absurd (Finset.mem_univ _) h'

end SkewRibbonRecognition
