-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/EmptyToepSecond.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/EmptyToepSecond.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/EmptyToepSecond.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryWaveSecondBranch
import SkewRibbonRecognition.Cofaces.OrdinaryPairIndex
import SkewRibbonRecognition.Cofaces.OrdinaryUniqueBranch
import SkewRibbonRecognition.Cofaces.EmptyLandingRows

/-!
# The second response at an empty finer, in the coordinate field

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`, empty finer
(`v = s = t = 0`): `[u²] F_{P_p} = A_{pg} · w_{M-1, g}` at a landing of a branch with the current
equality, and the uniqueness of the active denominator input.

* `empty_active_index`, `empty_unique_branch`, `empty_second_response_numerator_branch`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

variable {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}

theorem empty_active_index (hW : L.μ.W = ∅) (p : OutsideP L.μ.E L.μ.width)
    (g : OutsideG L.μ.E L.μ.width) :
    0 < p.val ∧ (∀ x, (cellProfile L.μ.E).2.xi x ≠ p.val) ∧
      p.val < (cellProfile L.μ.E).2.xi 0 ∧
      ∃ jk : Fin (cellProfile L.μ.E).1,
        properCols (cellProfile L.μ.E).2 jk = g.val ∧ 0 < g.val := by
  obtain ⟨hp, hpX⟩ := Finset.mem_filter.mp p.2
  obtain ⟨hg, hgY⟩ := Finset.mem_filter.mp g.2
  rw [Finset.mem_Ioo] at hp hg
  have hw0 := emptyWidth hW
  have hJ : IsConnectedSkew L.μ.E := L.legal.1.1
  have hN : (span L.μ.E : ℤ) = (cellProfile L.μ.E).2.xi 0 := span_eq_xi_zero hJ
  have hca := (show L.μ.IsLegalEmpty from ⟨L.legal, hW⟩).case_a
  have hsp := emptySpan hca hW
  refine ⟨by omega, fun x hx => hpX ?_, by omega, ?_⟩
  · exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩
  · obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hgY
    have hne : c ≠ Fin.last _ := by
      rintro rfl
      rw [Profile.zeta_last] at hc
      omega
    obtain ⟨jk, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
    exact ⟨jk, hc, by omega⟩

theorem empty_unique_branch {s t : ℕ} (hb : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L)
    (hW : L.μ.W = ∅) (hc : L.μ.case = .a) (hs : s = 0) (ht : t = 0)
    (σ : Fin (landingRows L).card)
    (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width)
    (hline : (p.val.toNat : ℤ) + g.val.toNat = (s : ℤ) + L.μ.period.toNat + L.δ + (t : ℤ)) :
    ∀ g' : OutsideG L.μ.E L.μ.width, g' ≠ g →
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g') = 0 := by
  classical
  subst hs ht
  have hph' := emptyPhases (L := L) hW
  have Hb := emptyBaselineHyp_of_current (originalMark_of_branch hb) hcurE hc hph'
  obtain ⟨μ, hμ, hfirst⟩ := exists_first_grade L
  have hcur := landingWaveCurrents_of_first Hb μ hfirst
  intro g' hg'
  by_contra hne'
  have l1 := hline
  have l2 := ordinary_landing_PG_line Hb.o hc hph' μ hμ hfirst hcur σ p g' hne'
  apply hg'
  apply Subtype.ext
  obtain ⟨-, -, -, -, -, hv1⟩ := empty_active_index hW p g
  obtain ⟨-, -, -, -, -, hv2⟩ := empty_active_index hW p g'
  have e1 : ((g.val.toNat : ℕ) : ℤ) = g.val := Int.toNat_of_nonneg (by omega)
  have e2 : ((g'.val.toNat : ℕ) : ℤ) = g'.val := Int.toNat_of_nonneg (by omega)
  omega


variable {s t : ℕ}

theorem empty_second_response_numerator_branch (hb : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L)
    (hW : L.μ.W = ∅) (hc : L.μ.case = .a) (hs : s = 0) (ht : t = 0)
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
  have hph' : L.μ.HasPhases (s : ℤ) (t : ℤ) := by subst hs ht; exact emptyPhases (L := L) hW
  have Hb := emptyBaselineHyp_of_current (originalMark_of_branch hb) hcurE hc hph'
  obtain ⟨μ, hμ, hfirst⟩ := exists_first_grade L
  have hcur := landingWaveCurrents_of_first Hb μ hfirst
  have d := wholeData_ordinary_landing Hb.o hc hph' μ hμ hfirst hcur
  obtain ⟨hA1, -⟩ := ordinary_landing_facts Hb.o hc hph' μ hμ hfirst hcur
  have hm := fineMates_of_hasPhases hc hph'
  have hM3 : 3 ≤ L.M := L.span_ge
  have hw : 0 ≤ L.μ.width := by positivity
  have hp1 : (s : ℤ) + L.μ.period.toNat + L.δ - (p.val.toNat : ℤ) ≠ 0 := by
    obtain ⟨hr1, -⟩ := period_span L.legal
    obtain ⟨hp0, -⟩ := empty_active_index hW p g
    have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
    have hpz : ((p.val.toNat : ℕ) : ℤ) = p.val := Int.toNat_of_nonneg (by omega)
    omega
  have hp2 : (s : ℤ) + 2 * L.μ.period.toNat + L.δ - (p.val.toNat : ℤ) ≠ 0 := by
    obtain ⟨hr1, -⟩ := period_span L.legal
    obtain ⟨hp0, -⟩ := empty_active_index hW p g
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
  have hunique := empty_unique_branch hb hcurE hW hc hs ht σ p g hline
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
