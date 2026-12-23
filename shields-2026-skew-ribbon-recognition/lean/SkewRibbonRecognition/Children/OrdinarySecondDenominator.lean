/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.OrdinaryClockFreeProof
import SkewRibbonRecognition.Cofaces.OrdinaryWaveSecondBranch
import SkewRibbonRecognition.Comparison.OrdinarySecondFineG

/-!
# The ordinary second response at the denominator input

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`.

The `P`-wave half of `ph:ordinary-two-copy`: the column of the first `PG` block gives the
negative second response at the corresponding denominator input. The private target
excludes both protected returns, independently of the sign of the shift.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

/-- At the active weight line and a private denominator target, the actual second response
is the transposed matrix entry times the numerator wave. -/
theorem second_response_denominator_branch {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    {L : LandingData} {s t : ℕ} (hb : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L)
    (hW : L.μ.W.Nonempty) (hc : L.μ.case = .a) (hph : L.μ.IsPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card) (hsh : OrdinaryShape L s t σ)
    (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width)
    (hg1 : (L.μ.width : ℤ) < g.val - L.δ) (hg2 : g.val - L.δ < L.μ.period)
    (hline : (p.val.toNat : ℤ) + g.val.toNat = s + L.μ.period.toNat + L.δ + t) :
    coeffZ 2 (kindF false (landingAlphabet L s t) L.μ.period.toNat s L.δ
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t) (landingRows L).card) (g.val.toNat : ℤ))
      = -firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g) *
        landingX L (.inr (.inl (⟨L.M - 1,
          Nat.sub_lt (lt_of_lt_of_le (by decide : 0 < 3) L.span_ge) Nat.one_pos⟩, .inl p))) := by
  classical
  have hph' : L.μ.HasPhases (s : ℤ) (t : ℤ) := Or.inr ⟨hW, hph⟩
  have Hb := emptyBaselineHyp_of_current (originalMark_of_branch hb) hcurE hc hph'
  obtain ⟨m, hm, hfirst⟩ := exists_first_grade L
  have hcur := landingWaveCurrents_of_first Hb m hfirst
  have d := wholeData_ordinary_landing Hb.o hc hph' m hm hfirst hcur
  obtain ⟨hA1, -⟩ := ordinary_landing_facts Hb.o hc hph' m hm hfirst hcur
  have hmates := fineMates_of_hasPhases hc hph'
  have hM3 : 3 ≤ L.M := L.span_ge
  have hM2 : 2 ≤ L.M := by omega
  have hw : 0 ≤ L.μ.width := by positivity
  have hrz := L.legal.period_toNat_cast
  have hr0 := L.legal.period_pos
  have hgz : ((g.val.toNat : ℕ) : ℤ) = g.val := Int.toNat_of_nonneg (by
    have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp g.2).1).1
    omega)
  have hp1 : (L.μ.period.toNat : ℤ) + t - (g.val.toNat : ℤ) + L.δ ≠ 0 := by omega
  have hp2 : (2 * L.μ.period.toNat : ℤ) + t - (g.val.toNat : ℤ) + L.δ ≠ 0 := by omega
  have hGGf (g' : OutsideG L.μ.E L.μ.width) :
      fineA t L.μ.period.toNat s L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t) (landingRows L).card) (.inr g) (.inr g') = 0 := by
    have h := hsh.2.1 g g'
    rw [firstMatrix_eq_fineMap hw σ d] at h
    exact (fineMap_injective (L := L)) (h.trans (map_zero _).symm)
  have h0 := fineF_zero_inr_eq_zero_ord hc hph' d g hg1
  have h := wave_second_denominator d hmates hM3 hA1 g hp1 hp2 hGGf h0
  change coeffZ 2 (kindF false (landingAlphabet L s t) L.μ.period.toNat s L.δ
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t) (landingRows L).card) (g.val.toNat : ℤ)) = _ at h
  refine h.trans ?_
  rw [Fintype.sum_sum_type]
  have hz : ∑ g' : OutsideG L.μ.E L.μ.width,
      fineMap L (fineA t L.μ.period.toNat s L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t) (landingRows L).card) (.inr g) (.inr g')) *
        PowerSeries.coeff 1 (waveTail L (.inr g')) = 0 :=
    Finset.sum_eq_zero fun g' _ => by rw [hGGf, map_zero, zero_mul]
  rw [hz, add_zero, Finset.sum_eq_single p]
  · rw [coeff_one_waveTail hM2, ← firstMatrix_eq_fineMap hw σ d, hsh.2.2.1 (.inr g) (.inl p)]
  · intro p' _ hp'
    have hz' : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p') (.inr g) = 0 := by
      by_contra hne
      have hline' := active_line_branchH hb hcurE hc hph' σ p' g hne
      have hpz (q : OutsideP L.μ.E L.μ.width) : (q.val.toNat : ℤ) = q.val :=
        Int.toNat_of_nonneg (by have := availableRows_pos' L.μ q.val q.2; omega)
      apply hp'
      exact Subtype.ext (by rw [hpz] at hline hline'; omega)
    rw [← firstMatrix_eq_fineMap hw σ d, hsh.2.2.1 (.inr g) (.inl p'), hz', neg_zero, zero_mul]
  · exact fun h' => absurd (Finset.mem_univ _) h'

end SkewRibbonRecognition
