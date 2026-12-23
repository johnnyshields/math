/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.OrdinaryRightReadout
import SkewRibbonRecognition.Cofaces.OrdinaryMarkedResidual
import SkewRibbonRecognition.Cofaces.OrdinaryEmptyResidual
import SkewRibbonRecognition.Children.OrdinaryDenominatorPoint
import SkewRibbonRecognition.Cofaces.OrdinaryAmpFullWaves
import SkewRibbonRecognition.Children.TwoCopyPairMarked
import SkewRibbonRecognition.Children.TwoCopyPairEmptyProof
import SkewRibbonRecognition.Cofaces.FlagsDetermine

/-!
# Both amplified coface equations use the same active scalar and their own two normalizers.

Formalizes `ph:ordinary-two-copy` in `shields-2026-skew-ribbon-recognition.tex`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison SkewCoframeRigidity.Coframe

private theorem mixedG_eq_gfull_pos {D : Diagram} {a : ℤ} (ha : a ≠ 0) :
    mixedG D a = gfullK hΛ (cellProfile D).2 a := by
  classical
  unfold mixedG gfullK
  rw [ite_eq_right ha]
  by_cases he : ∃ j, properCols (cellProfile D).2 j = a
  · have he' : ∃ j : Fin (cellProfile D).1, (cellProfile D).2.zeta j.castSucc = a := he
    rw [dite_eq_left he, dite_eq_left he', cofaceGK_hΛ_eq]
    exact congrArg (cofaceG (cellProfile D).2)
      ((properCols_strictAnti _).injective (he.choose_spec.trans he'.choose_spec.symm))
  · have he' : ¬ ∃ j : Fin (cellProfile D).1, (cellProfile D).2.zeta j.castSucc = a := he
    rw [dite_eq_right he, dite_eq_right he']

private theorem mixedGt_eq_mixedG_of_column {D : Diagram} {a : ℤ}
    (ha : a ≠ 0) (hY : a ∈ betaY D) : mixedGt D a = mixedG D a := by
  classical
  obtain ⟨j, hj⟩ := (properCols_ex_iff (cellProfile D).2 a).mpr ⟨Endpoints.mem_betaY_iff.mp hY, ha⟩
  have h : ∃ j, properCols (cellProfile D).2 j = a := ⟨j, hj⟩
  unfold mixedGt mixedG
  rw [dite_eq_left h, dite_eq_left h]

private theorem mixedGt_at_zero (D : Diagram) : mixedGt D 0 = 1 := by
  classical
  unfold mixedGt
  rw [dite_eq_right]
  rintro ⟨j, h⟩
  exact (properCols_pos _ j).ne' h

set_option maxHeartbeats 1200000 in
/-- On the actual horizontal two-copy diagram, the two responses read the complete coframes with
one common signed first-matrix scalar. Both arbitrary signed shifts and the empty chart are allowed. -/
theorem ordinary_twoCopy_physical_a {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    {s t : ℕ} (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L) (hc : L.μ.case = .a)
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hshape : OrdinaryShape L s t σ) (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width)
    (hpr : p.val < L.μ.period) (hgr : g.val < L.μ.period)
    (hpd : (L.μ.width : ℤ) < p.val - L.δ) (hpdr : p.val - L.δ < L.μ.period)
    (hgd : (L.μ.width : ℤ) < g.val - L.δ) (hgdr : g.val - L.δ < L.μ.period)
    (hX : p.val - L.δ ∈ betaX L.μ.E)
    (hline : p.val + g.val = L.μ.period + s + t + L.δ) (q : ℚ)
    (hq : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g) =
      (q : CoordField (LandingCoords L))) :
    let Z := twoCopy L.μ
    let eps := (L.μ.width : ℤ) - s - t
    let gt := mixedGt Z t
    let gt' := mixedGt (SkewGluing.rotate Z) (L.μ.widthZ - s)
    gt ≠ 0 ∧ gt' ≠ 0 ∧
    mixedG (SkewGluing.rotate Z) (L.μ.period + g.val + eps) / gt' =
      -(q : FractionRing Lambda) * (mixedG Z (L.μ.period + g.val) / gt) ∧
    mixedQ Z (L.μ.period + p.val + eps) / gt' =
      -(q : FractionRing Lambda) * (cofaceP (cellProfile Z).2 (L.μ.period + p.val) / gt) := by
  classical
  dsimp only
  have hl := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  have hZ := isConnectedSkew_twoCopy hl
  have hrz := hl.period_toNat_cast
  have hr0 := hl.period_pos
  have hM2 : 2 ≤ L.M := le_trans (by decide) L.span_ge
  have hpv := (Finset.mem_Ioo.mp (Finset.mem_filter.mp p.2).1).1
  have hgv := (Finset.mem_Ioo.mp (Finset.mem_filter.mp g.2).1).1
  have hw0 : 0 ≤ (L.μ.width : ℤ) := by positivity
  have hpz : (p.val.toNat : ℤ) = p.val := Int.toNat_of_nonneg (by omega)
  have hgz : (g.val.toNat : ℤ) = g.val := Int.toNat_of_nonneg (by omega)
  have hlin : (p.val.toNat : ℤ) + g.val.toNat = (s : ℤ) + L.μ.period.toNat + L.δ + t := by omega
  have hY := (Finset.mem_filter.mp g.2).2
  have hpO : p.val - L.δ ∈ ordBm L.μ := by
    rw [mem_ordBm]
    exact ⟨⟨hpd, hpdr⟩, ((mem_betaX_iff_Xw hJ _).mp hX).2.2⟩
  have hgO : g.val ∈ ordCm L.μ := by
    rw [mem_ordCm]
    exact ⟨⟨hgv, hgr⟩, ((mem_betaY_iff_Yw hJ _).mp hY).2.2⟩
  have hdet : ∀ {k : ℕ} {ξ ζ : Fin k → ℤ}, StrictAnti ξ → StrictAnti ζ → (∀ i, ζ i ≤ ξ i) →
      (jtK hΛ ξ ζ).det ≠ 0 := fun {k} {ξ ζ} hξ hζ hle => by
    rw [jtK_hΛ_eq_jtF]; exact det_jtF_ne_zero hξ hζ hle
  obtain ⟨a, c, hgsupp, hgeq, -, hG0, hlet, hwg, hwp⟩ :=
    lambda_point_amp2_full_waves hΛ (fun m hm => hΛ_of_neg hm) hdet hl hc hph
  simp only [Int.toNat_natCast] at hG0 hlet
  let h := pointAlphabetW L (ampEmbed L hM2 c) s t
  have hmix : ¬ L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  have hag : ∀ m ≤ 2 * L.μ.period + L.μ.width, h m = hΛ m := by
    intro m hm
    change pointAlphabetW L (ampEmbed L hM2 c) s t m = _
    rw [pointAlphabetW_ampEmbed_eq hmix hM2]
    split_ifs with hm0
    · exact (hΛ_of_neg hm0).symm
    · rw [hlet m.toNat (by omega), Int.toNat_of_nonneg (by omega)]
  let B := listOf (landingRows L) (landingRows L).card
  let C := listOf (landingColsOrd L t) (landingRows L).card
  have ep : toepEllH h L.μ s B C (p.val - L.δ) 2 =
      (q : FractionRing Lambda) * a (L.μ.period + g.val) := by
    have he := second_response_pointH hb hcur hc hph σ hshape p g hpdr hlin q hq c hG0 hlet
    rw [hpz, hwg g, hrz] at he
    exact (coeffZ_kindF_ordinary h L.μ.period.toNat (s : ℤ) L.δ B C p.val (by omega)
      (by omega) (by obtain ⟨hs, hsv, -, -, -, -, -⟩ := ordWordsH hl hc hph; omega) 2).symm.trans he
  have eg : PowerSeries.coeff 2 (thetaSeries h L.μ.period.toNat s B C (g.val - L.δ)) =
      -(q : FractionRing Lambda) *
        (hΛ (L.μ.period + p.val - t) + ∑ y ∈ ampCols L.μ t t, a y * hΛ (L.μ.period + p.val - y)) := by
    have he := second_response_denominator_point hb hcur hc hph σ hshape p g hgd hgdr hlin q hq c hG0 hlet
    rw [hgz, hwp p] at he
    exact he
  have hgt : a t = 0 := hgsupp t fun hy => ((ampCols_eq_betaY_twoCopyH hl hc hph _).mp hy).2 rfl
  have hspZ := span_twoCopy hl
  have hPin : 2 * L.μ.period + L.μ.width - (p.val - L.δ) =
      L.μ.period + g.val + ((L.μ.width : ℤ) - s - t) := by omega
  have hGin : 2 * L.μ.period + L.μ.width - (g.val - L.δ) =
      L.μ.period + p.val + ((L.μ.width : ℤ) - s - t) := by omega
  have hOpp {b : ℤ} (hb0 : 0 < b) (hbN : b < 2 * L.μ.period + L.μ.width)
      (hx : b ∈ betaX (twoCopy L.μ)) :
      2 * L.μ.period + L.μ.width - b ∈ betaY (SkewGluing.rotate (twoCopy L.μ)) := by
    rw [betaY_rotate hZ, Finset.mem_image]
    exact ⟨b, hx, by rw [hspZ]⟩
  obtain ⟨hBi, -, hB, hC⟩ := landing_list_flagsH hc hph
  simp only [Int.toNat_natCast] at hBi hB hC
  rcases hph with ⟨hW, hs0, ht0⟩ | ⟨hW, hp⟩
  · have hs : s = 0 := by omega
    have ht : t = 0 := by omega
    subst s; subst t
    have hv := MarkedInner.width_eq_zero_of_eq_empty hW
    have hvz : L.μ.widthZ = 0 := by change (L.μ.width : ℤ) = 0; rw [hv]; rfl
    have hph : L.μ.HasPhases 0 0 := Or.inl ⟨hW, rfl, rfl⟩
    obtain ⟨hBr, hCr⟩ := empty_image_flags hl hW B C hB (by simpa using hC)
    have haf : ∀ m, m < 2 * L.μ.period → h m = hΛ m := fun m hm => hag _ (by omega)
    have hright := ordinary_empty_gfull hl hW a hgsupp hgeq
    have hPn := ordinary_numerator_of_gfull hl hc hph (a := L.μ.period + p.val) (by omega)
      a hgt (N := 1) (fun y hy _ => by rw [mul_one]; exact hright y hy) (zero_mem_betaY _)
    have hQ := ordinary_empty_theta_two hl hW h haf B C hBi hBr hCr (d := g.val - L.δ) (by omega)
    have hCeq := empty_toep_left_coframe hl hW h haf B C hBi hBr hCr hpO
    have hx := (empty_betaX_twoCopy hl hW _).mpr (Or.inl hpO)
    have hy := hOpp (by omega) (by omega) hx
    simp only [hv, Nat.cast_zero, add_zero] at hy
    rw [mixedGt_eq_mixedG_of_column (by omega) hy] at hCeq
    have hYz : L.μ.period + g.val ∈ betaY (twoCopy L.μ) := by
      apply (empty_betaY_twoCopy hl hW _).mpr
      refine Or.inr (Or.inr ?_)
      simpa only [add_sub_cancel_left] using hgO
    have hG := hright _ hYz
    rw [← mixedG_eq_gfull_pos (by omega), ite_eq_right (show L.μ.period + g.val ≠ 0 by omega), add_zero] at hG
    simp only [Nat.cast_zero] at ep eg
    rw [ep] at hCeq
    rw [hQ, ← mul_one (hΛ (L.μ.period + p.val - (0 : ℤ)) + _), ← hPn] at eg
    have hPin0 : 2 * L.μ.period - (p.val - L.δ) = L.μ.period + g.val := by omega
    have hGin0 : 2 * L.μ.period - (g.val - L.δ) = L.μ.period + p.val := by omega
    rw [hPin0, ← hG, ← neg_mul] at hCeq
    rw [hGin0] at eg
    simpa only [hv, hvz, Nat.cast_zero, sub_zero, add_zero, mixedGt_at_zero, div_one] using
      (show (1 : FractionRing Lambda) ≠ 0 ∧ (1 : FractionRing Lambda) ≠ 0 ∧ _ from
        ⟨one_ne_zero, one_ne_zero, hCeq, eg⟩)
  · obtain ⟨hs, hsv, ht, htv, hv1, hvr, -⟩ := ordWords hl hW hc hp
    have hBr : Finset.univ.image B = ordBp L.μ ∪ ordBm L.μ :=
      Finset.ext fun x => (hB x).trans (ordBpm_mem_iff hl hW hc hp x).symm
    have hCr : Finset.univ.image C = ordCp L.μ t ∪ ordCm L.μ :=
      Finset.ext fun y => (hC y).trans (ordCpm_mem_iff hl hW hc hp y).symm
    have hleftA : ∀ m ≤ 2 * L.μ.period + L.μ.width, h m = letterOf Endpoints.fracLetters m :=
      fun m hm => (hag m hm).trans (hΛ_eq_letterOf m)
    obtain ⟨hN0, hN1, hbm⟩ := toep_left_coframe_h hl hW hc hp h hleftA B C hBi hBr hCr
    have hU := ordinary_mark_solve_star_Z hl hc hp hW
    have hCeq := hbm _ hpO
    rw [ep] at hCeq
    have hx := (mem_betaX_twoCopy hl hW hc hp _).mpr (Or.inr (Or.inl hpO))
    have hy := hOpp (by omega) (by omega) hx
    rw [mixedGt_eq_mixedG_of_column (by omega) hy] at hCeq
    have hright := ordinary_marked_gfull_below hl hW hc hp a hgsupp
      (fun x hx => by simpa [← hΛ_eq_letterOf] using hgeq x hx)
    have htZ := (mem_betaY_twoCopy hl hW hc hp _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    have hPn := ordinary_numerator_of_gfull hl hc (Or.inr ⟨hW, hp⟩)
      (a := L.μ.period + p.val) (by omega) a hgt hright htZ
    have hQ := ordinary_marked_theta_two hl hW hc hp hgd h hag B C hBi hBr hCr
    have hYz : L.μ.period + g.val ∈ betaY (twoCopy L.μ) := by
      apply (mem_betaY_twoCopy hl hW hc hp _).mpr
      exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa only [add_sub_cancel_left] using hgO))))
    have hG := hright _ hYz (by omega)
    rw [← mixedG_eq_gfull_pos (by omega), ite_eq_right (show L.μ.period + g.val ≠ (t : ℤ) by omega),
      add_zero] at hG
    have hgtn : mixedGt (twoCopy L.μ) t ≠ 0 := by
      have e := hright 0 (zero_mem_betaY _) (by omega)
      rw [gfullK_zero] at e
      exact right_ne_zero_of_mul (e.symm ▸ one_ne_zero)
    have hgt'n : mixedGt (SkewGluing.rotate (twoCopy L.μ)) (L.μ.widthZ - s) ≠ 0 :=
      right_ne_zero_of_mul (hN1 ▸ one_ne_zero)
    refine ⟨hgtn, hgt'n, ?_, ?_⟩
    · rw [← hPin, hCeq, hG, mul_div_cancel_right₀ _ hgtn, div_div]
      rw [hN1, div_one]
      ring
    · rw [← hGin, hU, ← hQ, eg, hPn, mul_div_cancel_right₀ _ hgtn]

end SkewRibbonRecognition
