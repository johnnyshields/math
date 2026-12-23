-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryWaveSecondBranch.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryWaveSecondBranch.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryWaveSecondBranch.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryUniqueBranch
import SkewRibbonRecognition.Comparison.OrdinarySecondFine
import SkewRibbonRecognition.Comparison.LandingWaveConst

/-!
# The second response at an active numerator input, in the coordinate field

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`: at a landing of a
branch with the current equality, the `u²` coefficient of the response of the chart with waves at
an active numerator input `p` is the active entry times the depth-`M - 1` wave coordinate of the
active denominator input `g`:
`[u²] F_{P_p} = A_{pg} · w_{M-1, g}`.

* `second_response_numerator_branch`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

variable {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData} {s t : ℕ}

theorem second_response_numerator_branch (hb : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L)
    (hW : L.μ.W.Nonempty) (hc : L.μ.case = .a) (hph : L.μ.IsPhases (s : ℤ) (t : ℤ))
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
  have hph' : L.μ.HasPhases (s : ℤ) (t : ℤ) := Or.inr ⟨hW, hph⟩
  have Hb := emptyBaselineHyp_of_current (originalMark_of_branch hb) hcurE hc hph'
  obtain ⟨μ, hμ, hfirst⟩ := exists_first_grade L
  have hcur := landingWaveCurrents_of_first Hb μ hfirst
  have d := wholeData_ordinary_landing Hb.o hc hph' μ hμ hfirst hcur
  obtain ⟨hA1, -⟩ := ordinary_landing_facts Hb.o hc hph' μ hμ hfirst hcur
  have hm := fineMates_of_hasPhases hc hph'
  have hM3 : 3 ≤ L.M := L.span_ge
  have hw : 0 ≤ L.μ.width := by positivity
  obtain ⟨hs1, -⟩ := ordWords L.legal hW hc hph
  have hp1 : (s : ℤ) + L.μ.period.toNat + L.δ - (p.val.toNat : ℤ) ≠ 0 := by
    obtain ⟨hr1, -⟩ := period_span L.legal
    obtain ⟨hp0, -⟩ := ordinary_active_index L hW p g
    have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
    have hpz : ((p.val.toNat : ℕ) : ℤ) = p.val := Int.toNat_of_nonneg (by omega)
    omega
  have hp2 : (s : ℤ) + 2 * L.μ.period.toNat + L.δ - (p.val.toNat : ℤ) ≠ 0 := by
    obtain ⟨hr1, -⟩ := period_span L.legal
    obtain ⟨hp0, -⟩ := ordinary_active_index L hW p g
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
  have hunique := firstMatrix_unique_branch hb hcurE hW hc hph σ p g hline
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
