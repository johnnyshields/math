/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.OrdinarySecondDenominator
import SkewRibbonRecognition.Cofaces.OrdinarySecondPointH

/-!
# Evaluation of the denominator response on the actual two-copy chart.

Formalizes `ph:ordinary-two-copy` in `shields-2026-skew-ribbon-recognition.tex`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison Polynomial

/-- Ordinary denominator waves in the genuine case-(a) chart, including empty width. -/
theorem second_response_denominator_branchH {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    {L : LandingData} {s t : ℕ} (hb : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L)
    (hc : L.μ.case = .a) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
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
  have hph' := hph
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

variable {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData} {s t : ℕ}

/-- Specialize the second denominator response at the full two-copy alphabet. -/
theorem second_response_denominator_point (hb : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L)
    (hc : L.μ.case = .a) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card) (hsh : OrdinaryShape L s t σ)
    (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width)
    (hg1 : (L.μ.width : ℤ) < g.val - L.δ) (hg2 : g.val - L.δ < L.μ.period)
    (hline : (p.val.toNat : ℤ) + g.val.toNat = s + L.μ.period.toNat + L.δ + t)
    (a : ℚ) (hA : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g)
      = (a : CoordField (LandingCoords L)))
    (c0 : AmpCoords L.μ 2 → FractionRing Lambda)
    (hG0 : (ampGc L.μ 2 c0 s t).coeff 0 ≠ 0)
    (hlet : ∀ m : ℕ, (m : ℤ) ≤ 2 * L.μ.period + L.μ.width →
      PowerSeries.coeff m ((ampPc L.μ 2 c0 s : PowerSeries (FractionRing Lambda)) *
        (ampGc L.μ 2 c0 s t : PowerSeries (FractionRing Lambda))⁻¹) = hΛ m) :
    coeffZ 2 (kindF false (pointAlphabetW L (ampEmbed L (by have := L.span_ge; unfold LandingData.M; omega) c0) s t)
        L.μ.period.toNat s L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t) (landingRows L).card) (g.val.toNat : ℤ))
      = -(a : FractionRing Lambda) * c0 (.inr (.inl (⟨1, by omega⟩, .inl p))) := by
  classical
  have hM2 : 2 ≤ L.M := by have := L.span_ge; unfold LandingData.M; omega
  have hmix : ¬ L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  obtain ⟨hr1, hspan⟩ := period_span L.legal
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWordsH L.legal hc hph
  have hgen := second_response_denominator_branchH hb hcurE hc hph σ hsh p g hg1 hg2 hline
  rw [hA] at hgen
  set cZ := ampEmbed L hM2 c0 with hcZ
  set ev : CoordPoly L →+* FractionRing Lambda := (MvPolynomial.aeval cZ).toRingHom with hev
  have hevX : (fun i => ev (MvPolynomial.X i)) = cZ := by
    funext i; simp [hev]
  have hG : (chartG L (fun i => ev (MvPolynomial.X i)) s t).coeff 0 ≠ 0 := by
    rw [hevX, hcZ, chartG_ampEmbed hmix hM2]; exact hG0
  obtain ⟨R, _, f, φ, ι, hR, hinj, hfι, hφι, hfα, hφα, hunit, -⟩ :=
    chart_localization_waves (L := L) s t ev hG
  rw [hevX] at hφα
  -- agreement of the point alphabet with the letters of Λ
  have hagree : ∀ m : ℤ, m ≤ 2 * L.μ.period + L.μ.width → pointAlphabetW L cZ s t m = hΛ m := by
    intro m hm
    rw [hcZ, pointAlphabetW_ampEmbed_eq hmix hM2]
    by_cases hm0 : m < 0
    · rw [ite_eq_left hm0]; simp [hΛ, hh_of_neg hm0]
    · rw [ite_eq_right hm0]
      obtain ⟨m', rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hm0)
      simpa using hlet m' hm
  -- the unit
  have hBC : ∀ b c, (listOf (landingRows L) (landingRows L).card) b -
      (listOf (landingColsOrd L t) (landingRows L).card) c < L.μ.period.toNat := by
    intro b c
    obtain ⟨-, -, hB, hC⟩ := landing_list_flagsH hc hph
    simp only [Int.toNat_natCast] at hB hC
    obtain ⟨-, h1a, h1b⟩ := ((hB _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
    obtain ⟨-, h2a, h2b, -⟩ := ((hC _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ c)))
    have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
    omega
  have hsC : ∀ c, (s : ℤ) - (listOf (landingColsOrd L t) (landingRows L).card) c <
      L.μ.period.toNat := by
    intro c
    obtain ⟨-, -, hB, hC⟩ := landing_list_flagsH hc hph
    simp only [Int.toNat_natCast] at hB hC
    obtain ⟨-, h2a, h2b, -⟩ := ((hC _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ c)))
    have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
    omega
  have hdet : (Matrix.of fun b c : Fin (landingRows L).card =>
      φ (hR ((listOf (landingRows L) (landingRows L).card) b -
        (listOf (landingColsOrd L t) (landingRows L).card) c))).det ≠ 0 := by
    have := blockZero_hΛ_det_ne_zeroH hc hph
    simp only [Int.toNat_natCast] at this
    convert this using 2
    ext b c
    simp only [Matrix.of_apply, blockZero]
    rw [hφα, hagree]
    have := hBC b c
    have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
    omega
  have hD := isUnit_fixedBlock_det_of_spec φ hunit hR L.μ.period.toNat
    (listOf (landingRows L) (landingRows L).card)
    (listOf (landingColsOrd L t) (landingRows L).card) hdet
  have hfα' : (fun m => f (hR m)) = landingAlphabet L s t := funext hfα
  have hφα' : (fun m => φ (hR m)) = pointAlphabetW L cZ s t := funext hφα
  have hrz := L.legal.period_toNat_cast
  have hgv := (Finset.mem_Ioo.mp (Finset.mem_filter.mp g.2).1).1
  have hgz : (g.val.toNat : ℤ) = g.val := Int.toNat_of_nonneg (by omega)
  have hinput : false = false →
      (s : ℤ) - ((g.val.toNat : ℤ) - L.δ) < L.μ.period.toNat ∧
        ∀ b, (listOf (landingRows L) (landingRows L).card) b -
          ((g.val.toNat : ℤ) - L.δ) < L.μ.period.toNat := by
    intro _
    rw [hgz, hrz]
    refine ⟨by omega, fun b => ?_⟩
    obtain ⟨-, -, hB, -⟩ := landing_list_flagsH hc hph
    have hb := (hB _).mp (Finset.mem_image_of_mem _ (Finset.mem_univ b))
    omega
  have e1 := coeffZ_kindF_map f hR L.μ.period.toNat (s : ℤ) L.δ _ _ hBC hsC hD false
    (g.val.toNat : ℤ) hinput 2
  have e2 := coeffZ_kindF_map φ hR L.μ.period.toNat (s : ℤ) L.δ _ _ hBC hsC hD false
    (g.val.toNat : ℤ) hinput 2
  rw [hfα'] at e1
  rw [show ((2 : ℕ) : ℤ) = 2 from rfl] at e1 e2
  rw [hφα'] at e2
  rw [e1] at hgen
  set X0 := coeffZ 2 (kindF false hR L.μ.period.toNat (s : ℤ) L.δ
    (listOf (landingRows L) (landingRows L).card)
    (listOf (landingColsOrd L t) (landingRows L).card) (g.val.toNat : ℤ)) with hX0
  set wcoord : LandingCoords L := .inr (.inl (⟨L.M - 1, by omega⟩, .inl p)) with hw
  have hcQ : f (ι (algebraMap ℚ (CoordPoly L) (-a))) = ((-a : ℚ) : CoordField (LandingCoords L)) := by
    have : f (ι (algebraMap ℚ (CoordPoly L) (-a))) =
        algebraMap (CoordPoly L) (CoordField (LandingCoords L)) (algebraMap ℚ (CoordPoly L) (-a)) := by
      rw [← hfι]; rfl
    rw [this]
    exact eq_ratCast ((algebraMap (CoordPoly L) (CoordField (LandingCoords L))).comp
      (algebraMap ℚ (CoordPoly L))) (-a)
  have hxw : f (ι (MvPolynomial.X wcoord)) = landingX L wcoord := by
    have : f (ι (MvPolynomial.X wcoord)) =
        algebraMap (CoordPoly L) (CoordField (LandingCoords L)) (MvPolynomial.X wcoord) := by
      rw [← hfι]; rfl
    rw [this]; rfl
  have hY : X0 = ι (algebraMap ℚ (CoordPoly L) (-a)) * ι (MvPolynomial.X wcoord) := by
    apply hinj
    rw [map_mul, hcQ, hxw]
    simpa only [Rat.cast_neg] using hgen
  have e3 : φ X0 = ((-a : ℚ) : FractionRing Lambda) * cZ wcoord := by
    have h1 : ∀ x, φ (ι x) = ev x := fun x => RingHom.congr_fun hφι x
    rw [hY, map_mul, h1, h1]
    have : ev (algebraMap ℚ (CoordPoly L) (-a)) = ((-a : ℚ) : FractionRing Lambda) :=
      eq_ratCast (ev.comp (algebraMap ℚ (CoordPoly L))) (-a)
    rw [this]
    simp [hev]
  rw [e2, e3]
  have hMM : L.M - 1 + 1 = L.M := by omega
  simp [hcZ, hw, ampEmbed, hMM, Rat.cast_neg]

end SkewRibbonRecognition
