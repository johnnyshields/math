-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/OrdinaryOppositeShape.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/OrdinaryOppositeShape.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/OrdinaryOppositeShape.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.OrdinaryWrappedTargets
import SkewRibbonRecognition.Comparison.SplHNonzero
import SkewRibbonRecognition.Completion.RotBaselineProducer
import SkewRibbonRecognition.Completion.HnzBranch
import SkewRibbonRecognition.Cofaces.OrdinaryLowCol
import SkewRibbonRecognition.Cofaces.OrdinaryPrivateColH
import SkewRibbonRecognition.Cofaces.FlagsDetermine

/-!
# The ordinary first-matrix shape from the opposite column reader

Formalizes `ph:gradient`. For a non-half-turn landing, the nonzero cutoff deck
kills the mixed blocks in the whole rotation, and the denominator reader makes
an active numerator input an actual row, a contradiction. The half-turn case
uses its existing cutoff nonvanishing.
-/

namespace SkewRibbonRecognition
open SkewGluing Comparison Endpoints

variable {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData} {s t : ℕ}

private theorem some_cutoff_of_not_allK (hn : ¬ LineTail.LandingAllKZero L s) :
    ∃ a, 1 ≤ a ∧ a ≤ L.M ∧ LineTail.landingK L s a ≠ 0 := by
  classical
  rw [LineTail.landingAllKZero_iff] at hn
  push Not at hn
  obtain ⟨a, ha, hn⟩ := hn
  refine ⟨a, ha, ?_, hn⟩
  by_contra! h
  apply hn
  rw [LineTail.landingK_eq_zero_iff]
  exact Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun k hk => by
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_range] at hk
    rw [ite_eq_right (by omega)]

/-- Off a half-turn pair, every denominator response is outside-constant. -/
private theorem g_constant_nonhalf (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L)
    (hca : L.μ.case = .a) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (hn : ¬ HalfTurnPair L)
    (σ : Fin (landingRows L).card) (g : OutsideG L.μ.E L.μ.width) :
    OutsideConstant L s t σ (.inr g) := by
  classical
  have Hb := emptyBaselineHyp_of_current (originalMark_of_branch hb) hcur hca hph
  obtain ⟨m, hm, hfirst⟩ := exists_first_grade L
  have hw := landingWaveCurrents_of_first Hb m hfirst
  have d := wholeData_ordinary_landing Hb.o hca hph m hm hfirst hw
  have hk := fineKilling_ordinary_landing Hb.o hca hph m hm hfirst hw
  obtain ⟨a, ha, haM, hK⟩ := some_cutoff_of_not_allK (LineTail.not_allKZero_of_nonHalf s hn)
  have nl := natListFacts hca hph
  have hB : (fun i => (natRows L i : ℤ)) = listOf (landingRows L) (landingRows L).card := funext nl.hB
  have hC : (fun i => (natCols L t i : ℤ)) = listOf (landingColsOrd L t) (landingRows L).card := funext nl.hC
  obtain ⟨_, hpg, _⟩ := unfurled_blocks_empty (L := L) Hb rfl a ha haM
    (fun j => denWaveCurrent_of_empty L Hb j a haM)
    (by rw [hB, hC]; exact d) (by rw [hB, hC]; exact hk)
  rw [hB, hC] at hpg
  rintro (p | g')
  · change firstMatrix _ _ _ (.inr g) (.inl p) = 0
    rw [(firstMatrix_killing (Nat.zero_le _) σ d hk).1, neg_eq_zero]
    unfold firstMatrix
    rw [outsideDer_eq, landingF₁_eq_wholeResp d.hmix (Nat.zero_le _) s t σ]
    exact (mul_eq_zero.mp (hpg p g)).resolve_left hK
  · exact landingGG_zero_of_current hb hcur hca hph σ g g'

/-- Any active numerator output reads a genuine first-period row, including below the mark. -/
theorem ordinary_active_P_target {j : OutIn L} (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L)
    (hca : L.μ.case = .a) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card) (p : OutsideP L.μ.E L.μ.width)
    (hne : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) j ≠ 0) :
    p.val - L.δ ∈ betaX L.μ.E ∧ 0 < p.val - L.δ ∧ p.val - L.δ < L.μ.period := by
  classical
  have hp := Finset.mem_Ioo.mp (Finset.mem_filter.mp p.2).1
  have ⟨hr, hN⟩ := period_span L.legal
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hw := L.w_lt
  have hp0 : 0 < p.val - L.δ := by omega
  have hz : (inPos L (.inl p) : ℤ) = p.val := by
    simp only [inPos, Sum.elim_inl, Int.toNat_of_nonneg (by omega : 0 ≤ p.val)]
  have hlt : p.val - L.δ < L.μ.period := by
    by_contra! hge
    have Hb := emptyBaselineHyp_of_current (originalMark_of_branch hb) hcur hca hph
    obtain ⟨m, hm, hf⟩ := exists_first_grade L
    have d := wholeData_ordinary_landing Hb.o hca hph m hm hf (landingWaveCurrents_of_first Hb m hf)
    apply hne
    rw [firstMatrix_eq_fineMap (Nat.zero_le _) σ d,
      ordinary_fine_entry_zero_wrap hca hph d (.inl p) j (by rw [hz]; omega) (by rw [hz]; omega), map_zero]
  refine ⟨?_, hp0, hlt⟩
  by_contra hnot
  have hrz : (L.μ.period.toNat : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hF : landingF₁ L s t σ (.inl p) = 0 := by
    rw [landingF₁_inl_eq hca, coeff_one_lambdaSeries _ _ _ _ _ (by omega), ite_eq_right (by omega), hrz,
      Int.ediv_eq_zero_of_lt hp0.le hlt, ite_eq_left rfl, Int.emod_eq_of_lt hp0.le hlt]
    by_cases e : p.val - L.δ = s
    · rw [e, lambdaBase_of_contact]; simp
    · rw [lambdaBase_of_absent _ _ _ _ _ e]; simp
      intro b eq
      exact hnot (eq ▸ ((landing_listingsH hca hph).2.2.1 _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ b))).1
  exact hne (by unfold firstMatrix; rw [hF]; exact map_zero _)

private theorem opposite_column_reader (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L)
    (hca : L.μ.case = .a) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (hn : ¬ HalfTurnPair L)
    (g : OutsideG L.μ.E L.μ.width) (hd0 : 0 < g.val - L.δ) (hdr : g.val - L.δ < L.μ.period) :
    g.val - L.δ ∈ betaY L.μ.E := by
  classical
  have hg := Finset.mem_Ioo.mp (Finset.mem_filter.mp g.2).1
  have hgY := (Finset.mem_filter.mp g.2).2
  obtain ⟨hr, hN⟩ := period_span L.legal
  obtain ⟨_, _, _, hCC⟩ := landing_listingsH hca hph
  obtain ⟨hs, hsv, ht, htv, _, hvr, _⟩ := ordWordsH L.legal hca hph
  have hσ : Nonempty (Fin (landingRows L).card) := by
    have pick : ∀ c, c ∈ betaY L.μ.E → 0 ≤ c → c < L.μ.period → c ≠ t →
        Nonempty (Fin (landingRows L).card) := fun c hc hc0 hcr hct => by
      obtain ⟨i, _, _⟩ := Finset.mem_image.mp ((hCC c).2 ⟨hc, hc0, hcr, hct⟩)
      exact ⟨i⟩
    by_cases hgr : g.val < L.μ.period
    · exact pick _ hgY (by omega) hgr (by omega)
    · rcases hph with ⟨he, _, _⟩ | ⟨hw, hf⟩
      · have hv := emptyWidth he
        omega
      · obtain ⟨c, _, hc, hct, hc0, hcv⟩ := ordinary_Y_high L.legal hw hca hf hgY (by omega)
        exact pick _ hc hc0 (by omega) hct
  let σ := Classical.choice hσ
  have h := g_constant_nonhalf hb hcur hca hph hn σ g
  by_cases hpriv : (L.μ.width : ℤ) < g.val - L.δ
  · exact ordinary_private_col_present_provedH hca hph σ g hpriv hdr (by simpa using h)
  · rcases hph with ⟨he, _, _⟩ | ⟨hw, hf⟩
    · have hv := emptyWidth he
      omega
    · exact ordinary_low_col_present_proved hca hw hf σ g hd0 (by omega) (by simpa using h)

/-- The denominator reader on the whole rotation excludes every numerator-numerator entry. -/
theorem landingBranchIInput_of_opposite_columns : LandingBranchIInput := by
  classical
  intro n F H χ ψ L hb hcur s t hca hph σ
  by_cases hh : HalfTurnPair L
  · exact landingBranchI_of_branch_H hb hcur hca hph σ (landingHNonzero_of_halfTurn hh s)
  intro _
  refine ⟨?_, landingGG_zero_of_current hb hcur hca hph σ⟩
  intro p p'
  by_contra hne
  obtain ⟨hx, hx0, hxr⟩ := ordinary_active_P_target hb hcur hca hph σ p hne
  let N : ℤ := span L.μ.E
  have hN : N = L.μ.period + L.μ.width := (period_span L.legal).2
  have hw : L.rotate.μ.width = L.μ.width := MarkedInner.width_rotate _
  have hr : L.rotate.μ.period = L.μ.period := MarkedInner.period_rotate _
  have hδ : L.rotate.δ = L.δ := by unfold LandingData.δ; rw [hw]; rfl
  have hspan : (span L.rotate.μ.E : ℤ) = N := by change (span (SkewGluing.rotate L.μ.E) : ℤ) = _; rw [span_rotate]
  have hY : betaY L.rotate.μ.E = (betaX L.μ.E).image (fun x => N - x) := betaY_rotate L.legal.1.1
  let y := N - (p.val - L.δ)
  have hy : y ∈ betaY L.rotate.μ.E := by rw [hY]; exact Finset.mem_image_of_mem _ hx
  let g : OutsideG L.rotate.μ.E L.rotate.μ.width := ⟨y, Finset.mem_filter.mpr
    ⟨Finset.mem_Ioo.mpr ⟨by dsimp [y]; rw [hw]; omega, by dsimp [y]; rw [hspan]; omega⟩, hy⟩⟩
  have hp := Finset.mem_Ioo.mp (Finset.mem_filter.mp p.2).1
  have hd : g.val - L.rotate.δ = N - p.val := by change N - (p.val - L.δ) - L.rotate.δ = _; rw [hδ]; ring
  have hcr : L.rotate.μ.case = .a := by change L.μ.case.rotate = .a; rw [hca]; rfl
  have hpr : ∃ s' t' : ℕ, L.rotate.μ.HasPhases (s' : ℤ) (t' : ℤ) := by
    rcases hph with ⟨he, _, _⟩ | ⟨hw, hf⟩
    · refine ⟨0, 0, Or.inl ⟨?_, rfl, rfl⟩⟩
      change SkewGluing.rotate (SkewGluing.translate L.μ.v L.μ.W) = ∅
      simp [he, SkewGluing.rotate, SkewGluing.translate]
    · exact ⟨_, _, (emptyBaselineHyp_rotate_of_current hb hcur hca hf hw).hph⟩
  obtain ⟨s', t', hph'⟩ := hpr
  have hnr : ¬ HalfTurnPair L.rotate := by
    rintro ⟨u, hu⟩
    change SkewGluing.rotate L.V' = translate u (SkewGluing.rotate (SkewGluing.rotate L.V)) at hu
    apply hh
    refine ⟨-u, ?_⟩
    simpa only [SkewGluing.rotate_rotate, rotate_translate_eq] using congrArg SkewGluing.rotate hu
  have hbad := opposite_column_reader (branchCtx_rotate hb) ((currentEq_rotate L).mpr hcur) hcr hph' hnr g
    (by rw [hd]; change 0 < (span L.μ.E : ℤ) - p.val; omega) (by rw [hd, hr]; omega)
  rw [hd, hY] at hbad
  obtain ⟨x, hx', heq⟩ := Finset.mem_image.mp hbad
  apply (Finset.mem_filter.mp p.2).2
  exact (show x = p.val by omega) ▸ hx'

end SkewRibbonRecognition
