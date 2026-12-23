/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.MixedUpperEndpointProof
import SkewRibbonRecognition.Completion.PrincipalStar
import SkewRibbonRecognition.Comparison.RowTerminal
import SkewRibbonRecognition.Comparison.GeneralRowIntercept

/-!
# The complete actual pinched row

Formalizes `ph:row-value` in `ph:gradient`: all coefficients through the
terminal one, with both carry cases at the retained current.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison Endpoints PowerSeries

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) carryAlg {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

private theorem partial_fineGz_off_outside {L : LandingData} (t : ℕ) (z : ℤ)
    (hz : z ≤ L.μ.width ∨ (span L.μ.E : ℤ) ≤ z) (o : OutIn L) :
    partialField (inFine L o) (fineGz L t z) = 0 := by
  rcases o with p | g
  · exact partialField_fineGz_nonG _ (eulerSet_disjoint_gSet t (outPC_mem_eulerSet p)) _
  · change partialField (outGC g : FineCoords L) _ = 0
    rw [partialField_fineGz_outG, ite_eq_right]
    have h := Finset.mem_Ioo.mp (Finset.mem_filter.mp g.2).1
    intro he
    have hc : ((g.val.toNat : ℕ) : ℤ) = g.val := Int.toNat_of_nonneg (by omega)
    omega

private theorem jacobiForm_at_zero {K : Type*} [CommRing K] (A : ℕ → ℕ → K)
    (R : ℤ → K) (M : ℕ) : jacobiForm A R M 0 = 0 := by
  unfold jacobiForm
  refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun k _ => ?_
  have hj' := (Finset.mem_Icc.mp hj).2
  simp [show ¬ (M : ℤ) < j by omega]

private theorem cutoffCoeff_at_zero {K : Type*} [CommRing K] (A : ℕ → ℕ → K)
    (M n : ℕ) : cutoffCoeff M 0 A n = 0 := by
  unfold cutoffCoeff
  refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun k _ => ?_
  have hj' := (Finset.mem_Icc.mp hj).2
  simp [show ¬ M < j by omega]

set_option maxHeartbeats 2600000 in
/-- The complete pinched row identity in the positive principal range, with either carry and with
both genuine denominator returns retained. -/
theorem landingRowValue_of_current_pinched {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    {s t : ℕ} (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L)
    (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) (hp : L.μ.IsPhases (s : ℤ) (t : ℤ))
    (hδ : 0 < L.δ) : landingRowValue L s t := by
  classical
  have hWph : L.μ.HasPhases (s : ℤ) (t : ℤ) := Or.inr ⟨hW,hp⟩
  obtain ⟨hsp, hsv, ht0, htv, _, hvr, hN, _⟩ := ordWords L.legal hW hc hp
  have hwv : L.w < L.μ.width := by unfold LandingData.δ at hδ; omega
  have hwd : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hHT : HalfTurnPair L := by
    rcases principalStar_proved L hW hc hwv (globalScalar_eq_of_currentEq L hcur) with ⟨u,h⟩ | h
    · exact (L.ne u h).elim
    · exact h
  have hmix : ¬ L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  have om := originalMark_of_branch hb
  have hpin := pinches_of_original L hW hp (by change (L.w : ℤ) < L.μ.width; omega) om
  obtain ⟨hr, hrz⟩ := period_toNat_pos L
  have hM : 3 ≤ L.M := L.span_ge
  let B := natRows L
  let C := natCols L t
  let β := baseBeta L s
  let τ := baseTau L s
  have hτdef : τ = if (s : ℤ) < L.δ then 1 else 0 := rfl
  have hτ := baseTau_le_one L s
  have hδr : L.δ < (L.μ.period.toNat : ℤ) := by omega
  obtain ⟨hb0, hbr, hbs⟩ := rowBeta_range (r := L.μ.period.toNat) (s := (s : ℤ))
    (by omega) (by omega) hδ hδr
  have hτz : (τ : ℤ) = if (s : ℤ) < L.δ then 1 else 0 := by
    rw [hτdef]; split_ifs <;> norm_num
  have hβ : (β : ℤ) = (s : ℤ) - L.δ + τ * L.μ.period.toNat := by
    unfold β baseBeta
    rw [← show τ = baseTau L s from rfl, ← hrz]
    apply Int.toNat_of_nonneg
    rwa [hτz]
  rw [← hτz, ← hβ] at hb0 hbr hbs
  obtain ⟨hBe, hCe⟩ := landing_lists_eq hc hWph
  have hBe' : (fun b => (B b : ℤ)) = listOf (landingRows L) (landingRows L).card := hBe
  have hCe' : (fun c => (C c : ℤ)) = listOf (landingColsOrd L t) (landingRows L).card := hCe
  have Hb := baselineHyp_of_current hb hcur hc hWph hδ
  obtain ⟨μ, hμ, hfirst⟩ := exists_first_grade L
  have hcurW := landingWaveCurrents_of_first Hb.toEmpty μ hfirst
  have d := wholeData_ordinary_landing om hc hWph μ hμ hfirst hcurW
  have hk := fineKilling_ordinary_landing om hc hWph μ hμ hfirst hcurW
  have bd := ordinary_landing_bundle om hc hWph μ hμ hfirst hcurW
  obtain ⟨hPP, hGG⟩ := fineA_PPGG_zero_ordinary Hb.toEmpty d hk (landingHNonzero_of_halfTurn hHT s)
  let d₀ := fun o : OutIn L => fineMap L (partialField (inFine L o) (fineGz L t (L.δ + t)))
  let d₁ := fun o : OutIn L => fineMap L (partialField (inFine L o)
    (fineGz L t (L.μ.period.toNat + L.δ + t)))
  have hPG (o : OutIn L) (a : ℕ) :
      PurePGCutoffInput L s t (fun b => (B b : ℤ)) (fun c => (C c : ℤ)) d₀ d₁ a o := by
    rw [hBe', hCe']
    apply purePG_of_constResidue d hPP hGG
    unfold ConstResidue
    refine Finset.sum_eq_zero fun m hm => ?_
    obtain ⟨hm2, hmM⟩ := Finset.mem_Icc.mp hm
    rw [wholeConst_ordinary_all_phases bd (natListFacts hc hWph) hPP hGG (by omega)
      (by omega) (by have := hpin.1; omega) m hm2 hmM o]
    change _ * ((d₀ o * _ + d₁ o * _) - (d₀ o * _ + d₁ o * _)) = 0
    rw [sub_self, mul_zero]
  have hl := bd.lists
  have hD := bd.hD
  rw [← hBe', ← hCe'] at hl hD
  have hRecord0 (o : OutIn L) :
      partialField (inCoord L o) (landingRecord L s t L.μ.period.toNat B C β 0) = 0 := by
    have hlo (i : Fin (landingRows L).card) : (B i : ℤ) ≤ L.μ.width ↔ (C i : ℤ) ≤ L.μ.width := by
      exact_mod_cast (natListFacts hc hWph).hlo i
    have hz := der_coeff_zero_rowRecordAt (h := alphabet (fineH L t)) (v := (L.μ.width : ℤ))
      (s := (s : ℤ)) (B₀ := fun b => (B b : ℤ)) (C₀ := fun c => (C c : ℤ))
      (partialField (inFine L o)) L.μ.period.toNat (fun m hm => alphabet_neg _ hm)
      (by positivity) (partialField_alphabet_outside o) hlo hsv hl.hC hD (β : ℤ)
    rw [landingRecord_eq_twist s t hmix bd.hs hr.ne' B C β hl hD 0,
      Finset.sum_range_one, Nat.sub_zero, der_coeff_wholeTwistMap,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_wholeTwistMap]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hz, map_zero]
  have hCut (o : OutIn L) (a : ℕ) (haM : a ≤ L.M - 1) :
      CutoffEq L s t L.μ.period.toNat B C β τ a o := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · unfold CutoffEq
      have e : ∀ j ∈ Finset.Icc 1 L.M, (∑ k ∈ Finset.range L.M,
        landingArray L s j k * (((if k < 0 then 1 else 0) - (if L.M < j + 0 then 1 else 0)) *
          outResp L s t L.μ.period.toNat B C o ((j : ℤ) + 0 - k))) = 0 := by
        intro j hj
        have hj' := (Finset.mem_Icc.mp hj).2
        simp [not_lt.mpr hj']
      simp only [Nat.cast_zero]
      rw [Finset.sum_eq_zero e]
      simp [hRecord0 o]
    · rcases o with p | g
      · exact landing_cutoff_numerator_halfTurn Hb hHT hτ p a ha (by omega)
      · exact landing_cutoff_denominator_halfTurn Hb hHT hτ g a (by omega)
  have hBase : BaselineJ (landingArray L s) (landingR L)
      (landingRecord L s t L.μ.period.toNat B C β) L.M τ :=
    landing_baseline_J_of_halfTurn Hb hHT hτ
  have hJ0 := jacobiForm_at_zero (landingArray L s)
    (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M
  have hJ1 := landing_jacobi_one (L := L) s
  have hAdj (a : ℕ) (haM : a ≤ L.M - 1) : AdjacentPrefixInput L s a := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · unfold AdjacentPrefixInput
      simp [cutoffCoeff_at_zero, hJ1]
    · exact landing_adjacentPrefix s a ha (by omega)
  obtain ⟨m,hm⟩ := landingFirstSplice_of_halfTurn L hHT
  have hJ2 := landing_J2_ne_zero_of_firstSplice s m hm
  have hpos (j : ℕ) (hj : 2 + τ ≤ j) (o : OutIn L) :
      partialField (inFine L o) (fineGz L t (((j : ℤ) - τ) * L.μ.period.toNat + L.δ + t)) = 0 := by
    apply partial_fineGz_off_outside t _ (Or.inr ?_)
    have e := mul_le_mul_of_nonneg_right (show (2 : ℤ) ≤ (j : ℤ) - τ by omega)
      (show (0 : ℤ) ≤ L.μ.period.toNat by positivity)
    omega
  refine landingRowValue_of_records hmix B C hBe' hCe' β τ hτdef hβ ?_
  rcases (show τ = 0 ∨ τ = 1 by have ht : τ ≤ 1 := hτ; omega) with ht | ht
  · rw [ht] at hCut hBase hβ hpos ⊢
    have hβ' : (β : ℤ) = (s : ℤ) - L.δ := by simpa using hβ
    have hp₀ (j : ℕ) (hj : 2 ≤ j) (_ : j ≤ L.M - 1) (o : OutIn L) :
        partialField (inFine L o) (fineGz L t ((j : ℤ) * L.μ.period.toNat + L.δ + t)) = 0 := by
      simpa using hpos j (by omega) o
    have hE := fineE_zero_range hmix bd.hs bd.mates hr hM B C β hl hD hb0 hbr hbs hβ' hδ rfl hp₀
      (fun o a _ haM => hCut o a haM) (fun o a _ _ => hPG o a)
      (fun a ha haM => hAdj a haM) hJ1 hJ2 hBase
    have hTop : RowTopValue L t s L.δ (fun b => (B b : ℤ)) (fun c => (C c : ℤ)) β := by
      simpa [RowTopValue] using fine_row_top_of_baseline B C (τ := 0) (by omega)
        (by omega : t ≤ L.μ.width) hδ hmix bd.hs hl hD hJ1 hJ2 hBase
        (by simpa only [Nat.add_zero] using hE)
    simpa only [Nat.add_zero] using landingRowValue_zero_full hmix bd.hs hr hM B C β hl hD hE hTop
  · rw [ht] at hCut hBase hβ hpos ⊢
    have hβ' : (β : ℤ) = (s : ℤ) - L.δ + L.μ.period.toNat := by simpa using hβ
    have hp₁ (j : ℕ) (hj : j = 0 ∨ 3 ≤ j) (_ : j ≤ L.M) (o : OutIn L) :
        partialField (inFine L o) (fineGz L t (((j : ℤ) - 1) * L.μ.period.toNat + L.δ + t)) = 0 := by
      rcases hj with rfl | hj
      · apply partial_fineGz_off_outside t _ (Or.inl ?_)
        simp only [Nat.cast_zero, zero_sub, neg_mul, one_mul]
        omega
      · simpa only [Nat.cast_one] using hpos j (by omega) o
    have hw (m : ℕ) (_ : m ≤ L.M - 1) : ((m : ℤ) - 1) * L.μ.period.toNat + L.δ ≠ 0 :=
      rowValue_weight_ne_zero hδ hδr 1 m (by omega)
    have hE := fineE_zero_range_one bd.hs bd.mates hr hM B C β hl hD hb0 hbr hbs hβ' hw hmix hp₁
      hCut (fun o a _ => hPG o a) hAdj hJ0 hJ1 hJ2 hBase
    have hTop : RowTopValueOne L t s L.δ (fun b => (B b : ℤ)) (fun c => (C c : ℤ)) β := by
      simpa [RowTopValueOne, show L.M - 1 + 1 = L.M by omega] using
        fine_row_top_of_baseline B C (τ := 1) (by omega) (by omega : t ≤ L.μ.width) hδ hmix
          bd.hs hl hD hJ1 hJ2 hBase (by simpa [show L.M - 2 + 1 = L.M - 1 by omega] using hE)
    simpa [show L.M - 1 + 1 = L.M by omega] using
      landingRowValue_one_full hmix bd.hs hr B C β hl hD hE hTop

end SkewRibbonRecognition
