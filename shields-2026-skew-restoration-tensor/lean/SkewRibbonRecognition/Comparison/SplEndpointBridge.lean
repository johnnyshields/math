-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplEndpointBridge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplEndpointBridge.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplEndpointBridge.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplEndpointZero
import SkewRibbonRecognition.Comparison.SplCofaceTransfer
import SkewRibbonRecognition.Comparison.SplFinePointGp
import SkewRibbonRecognition.Cofaces.ChartLocalizationW
import SkewRibbonRecognition.Cofaces.RowRecordCofaceF
import SkewRibbonRecognition.Cofaces.ChartBaseOrdLt

/-!
# The chart row value as a coframe relation

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`: at the contact phases
`(s, t) = (v, 0)` and a native row `w` with `0 < w < v`, the `n = 0` row value of the wave-free chart
`[u⁰] L_w = -G'_δ` reads, through `chartBase_leftRecord_zero` and `cfK_{r+v} = 1`, as
`cf_{r+w} = G'_δ` in the chart alphabet (`chart_cfK_eq_coeff`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Endpoints

section Chart

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty)
  (hph : L.μ.IsPhases (L.μ.width : ℤ) 0)
include hc hW hph

/-- **The chart row value as a coframe relation.** -/
theorem chart_cfK_eq_coeff {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀)
    (hCi : Function.Injective C₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX L.μ.E ∧ 0 < x ∧ x < L.μ.period)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔
      y ∈ betaY L.μ.E ∧ 0 ≤ y ∧ y < L.μ.period ∧ y ≠ 0)
    {w : ℤ} (hw0 : 0 < w) (hwv : w < L.μ.width) (b : Fin k) (hb : B₀ b = w)
    (hrow : PowerSeries.coeff 0 (rowRecordAt (landingBaseAlphabet L (L.μ.width : ℤ).toNat
        (0 : ℤ).toNat) L.μ.period.toNat (L.μ.width : ℤ) B₀ C₀ w) =
      -(landingBaseG L (L.μ.width : ℤ).toNat (0 : ℤ).toNat).coeff ((L.μ.width : ℤ) - w).toNat) :
    cfK (landingBaseAlphabet L (L.μ.width : ℤ).toNat (0 : ℤ).toNat) (cellProfile L.μ.E).2
        (L.μ.period + w)
      = (landingBaseG L (L.μ.width : ℤ).toNat (0 : ℤ).toNat).coeff ((L.μ.width : ℤ) - w).toNat := by
  classical
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hl hW hc hph
  have hN : (cellProfile L.μ.E).2.xi 0 = (L.μ.period : ℤ) + L.μ.width := by
    have := span_eq_xi_zero hl.1.1
    rw [← this]; exact hsp
  have hex : ∃ b, B₀ b = w := ⟨b, hb⟩
  unfold rowRecordAt at hrow
  rw [dite_eq_left hex] at hrow
  rw [chartBase_leftRecord_zero hc hW hph B₀ C₀ hBi hCi hB hC, hex.choose_spec,
    if_pos (by omega)] at hrow
  have hone : cfK (landingBaseAlphabet L (L.μ.width : ℤ).toNat (0 : ℤ).toNat)
      (cellProfile L.μ.E).2 (L.μ.period + (L.μ.width : ℤ)) = 1 := by
    rw [← hN]; exact cfK_xi_zero _ _
  rw [hone, div_one, neg_inj] at hrow
  exact hrow


end Chart

section Col

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) {s t : ℤ}
  (hph : L.μ.IsPhases s t)
include hc hW hph

/-- The base denominator coefficient at a column `y ≤ v` of `J` other than `t` is the low coordinate. -/
theorem coeff_landingBaseG_col (y : ℕ) (hy : (y : ℤ) ∈ betaY L.μ.E)
    (hyv : (y : ℤ) ≤ L.μ.width) (hyt : (y : ℤ) ≠ t) :
    (landingBaseG L s.toNat t.toNat).coeff y = landingX L (.inr (.inr (.inl (.inr y)))) := by
  classical
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords L.legal hW hc hph
  have htz : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht0
  unfold landingBaseG
  rw [if_neg (not_isMixed_of_a hc), sub_zero, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_X_pow]
  have e1 : (if y = t.toNat then (1 : CoordField (LandingCoords L)) else 0) = 0 := by
    rw [if_neg]; rintro rfl; exact hyt htz
  have e2 : (∑ k ∈ lowGPositions L t.toNat,
      Polynomial.C (landingX L (.inr (.inr (.inl (.inr k))))) * Polynomial.X ^ k).coeff y =
      landingX L (.inr (.inr (.inl (.inr y)))) := by
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    rw [if_pos]
    simp only [lowGPositions, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, fun h => hyt (by rw [h, htz]), hy⟩
  have e3 : (∑ g : OutsideG L.μ.E L.μ.width,
      Polynomial.C (landingX L (landingGC L g)) * Polynomial.X ^ g.val.toNat).coeff y = 0 := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    intro hyg
    have hg := g.2
    simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo] at hg
    have hpos : 0 < g.val := by
      have := hg.1.1
      have : (0 : ℤ) ≤ L.μ.width := by positivity
      omega
    have : (y : ℤ) = g.val := by rw [hyg]; exact Int.toNat_of_nonneg hpos.le
    omega
  rw [e1, e2, e3, zero_add, add_zero]


end Col

section Actual

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty)
  (hph : L.μ.IsPhases (L.μ.width : ℤ) 0)
include hc hW hph

/-- **The chart coframe relation at the actual letters.**  If the chart row value holds at a native
row `w` (`cf_{r+w} = G'_δ` in the chart alphabet), then at the actual letters
`cf_{r+w} = G_{J,δ}`, the right coframe coordinate of `J` at the column `δ = v - w`. -/
theorem actual_cfK_eq_gfullK (j : Fin (cellProfile L.μ.E).1)
    {w : ℤ} (hwj : (cellProfile L.μ.E).2.xi j.succ = L.μ.period + w)
    (hδY : ((L.μ.width : ℤ) - w) ∈ betaY L.μ.E) (hδv : (L.μ.width : ℤ) - w ≤ L.μ.width)
    (hδ0 : (L.μ.width : ℤ) - w ≠ 0)
    (hchart : cfK (landingBaseAlphabet L (L.μ.width : ℤ).toNat (0 : ℤ).toNat)
        (cellProfile L.μ.E).2 (L.μ.period + w)
      = (landingBaseG L (L.μ.width : ℤ).toNat (0 : ℤ).toNat).coeff
        ((L.μ.width : ℤ) - w).toNat) :
    cfK hΛK (cellProfile L.μ.E).2 (L.μ.period + w)
      = gfullK hΛK (cellProfile L.μ.E).2 ((L.μ.width : ℤ) - w) := by
  classical
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨Gp, hGp, hGt, hG0, hagree⟩ := fine_point_ordinary_Gp (L := L)
    (s := (L.μ.width : ℤ)) (t := 0) hc hW hph
  set P := (cellProfile L.μ.E).2 with hP
  set c := finePoint L hΛ Gp with hcdef
  set ev : MvPolynomial (LandingCoords L) ℚ →+* FractionRing Lambda :=
    (MvPolynomial.aeval c).toRingHom with hev
  have hevX : ∀ i, ev (MvPolynomial.X i) = c i := fun i => MvPolynomial.aeval_X c i
  have hcfun : (fun i => ev (MvPolynomial.X i)) = c := funext hevX
  have hwP : chartWavesP L c = 0 := by simp [chartWavesP, hcdef, finePoint]
  have hwG : chartWavesG L c = 0 := by simp [chartWavesG, hcdef, finePoint]
  have hGc : (chartG L (fun i => ev (MvPolynomial.X i)) (L.μ.width : ℤ).toNat
      (0 : ℤ).toNat).coeff 0 ≠ 0 := by
    rw [hcfun, chartG_eq_base_add, hwG, add_zero]; exact hG0
  obtain ⟨R, _, f, φ, ι, hR, hf, hfι, hφι, hfR, hφR, hunit, -⟩ :=
    chart_localization_waves (L := L) (L.μ.width : ℤ).toNat (0 : ℤ).toNat ev hGc
  have hspan : span L.μ.E = P.xi 0 := span_eq_xi_zero hl.1.1
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hl hW hc hph
  have hN : P.xi 0 = (L.μ.period : ℤ) + L.μ.width := by rw [← hspan]; exact hsp
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  set Q := P.rotate with hQ
  have hQ0 : Q.xi 0 = P.xi 0 := by rw [hQ, Profile.xi_rotate]; simp [Profile.zeta_last]
  -- the letters
  have hfletter : ∀ m : ℤ, m < Q.xi 0 → f (hR m) = landingBaseAlphabet L (L.μ.width : ℤ).toNat
      (0 : ℤ).toNat m := fun m hm => by
    rw [hfR m]
    exact landingAlphabet_eq_base_low L _ _ m (by rw [hrz]; omega)
  have hφletter : ∀ m : ℤ, m < Q.xi 0 → φ (hR m) = hΛK m := fun m hm => by
    rw [hφR m, hcfun]
    by_cases h0 : m < 0
    · simp only [pointAlphabetW, if_pos h0]; exact (hΛK_neg h0).symm
    · have : pointAlphabetW L c (L.μ.width : ℤ).toNat (0 : ℤ).toNat m
          = pointAlphabet c (L.μ.width : ℤ).toNat (0 : ℤ).toNat m := by
        unfold pointAlphabetW pointAlphabet
        rw [chartP_eq_base_add, hwP, add_zero, chartG_eq_base_add, hwG, add_zero]
      rw [this]
      exact hagree m (by omega) (by rw [hspan, ← hQ0]; exact hm)
  -- the determinant
  set D := (jtR hR (properRows Q) (properCols Q)).det with hD
  have hDφ : φ D ≠ 0 := by
    have e : (jtR hR (properRows Q) (properCols Q)).map φ = jtK hΛK (properRows Q) (properCols Q) := by
      ext a b
      simp only [Matrix.map_apply, jtR, jtK, Matrix.of_apply]
      refine hφletter _ ?_
      have h1 : properRows Q a < Q.xi 0 := Q.xi_strictAnti (Fin.succ_pos a)
      have h2 : 0 ≤ properCols Q b := by
        simp only [properCols]
        have := Q.zeta_strictAnti.antitone (Fin.le_last b.castSucc)
        rw [Profile.zeta_last] at this; exact this
      omega
    rw [hD, ← det_map_eq, e]
    exact hΛK_detK (properRows_strictAnti _) (properCols_strictAnti _)
      (fun i => Q.zeta_le_xi_succ i)
  have hDf : f D ≠ 0 := by
    have := hunit D hDφ
    exact (this.map f).ne_zero
  -- the relation
  have hcf := hchart
  rw [← hwj, cfK_xi_succ] at hcf
  have hδz : (((L.μ.width : ℤ) - w).toNat : ℤ) = (L.μ.width : ℤ) - w :=
    Int.toNat_of_nonneg (by have := (mem_betaY_iff_Yw hl.1.1 _).mp hδY; omega)
  have hcol := coeff_landingBaseG_col hc hW hph ((L.μ.width : ℤ) - w).toNat
    (by rw [hδz]; exact hδY) (by rw [hδz]; exact hδv) (by rw [hδz]; exact hδ0)
  have hγ : f (ι (MvPolynomial.X (.inr (.inr (.inl (.inr ((L.μ.width : ℤ) - w).toNat)))))) =
      landingX L (.inr (.inr (.inl (.inr ((L.μ.width : ℤ) - w).toNat)))) := by
    exact RingHom.congr_fun hfι _
  have hrel : cofaceGK (fun m => f (hR m)) Q j.rev =
      f (ι (MvPolynomial.X (.inr (.inr (.inl (.inr ((L.μ.width : ℤ) - w).toNat)))))) := by
    rw [hγ, ← hcol, ← hcf]
    exact cofaceGK_congr_lt _ _ Q (fun m hm => hfletter m hm) j.rev
  have htr := cofaceGK_const_transfer f hf φ hR Q hDf hDφ j.rev _ hrel
  -- evaluate
  have hφγ : φ (ι (MvPolynomial.X (.inr (.inr (.inl (.inr ((L.μ.width : ℤ) - w).toNat)))))) =
      gfullK hΛK P ((L.μ.width : ℤ) - w) := by
    have h1 : φ (ι (MvPolynomial.X (.inr (.inr (.inl (.inr ((L.μ.width : ℤ) - w).toNat)))))) =
        c (.inr (.inr (.inl (.inr ((L.μ.width : ℤ) - w).toNat)))) := by
      have := congrArg (fun g => g (MvPolynomial.X (.inr (.inr (.inl (.inr ((L.μ.width : ℤ) - w).toNat))))))
        hφι
      simpa [hevX] using this
    rw [h1, hcdef]
    simp only [finePoint]
    rw [hGp, hδz]
    show gfullK hΛ P _ / gfullK hΛ P 0 = gfullK hΛK P _
    rw [gfullK_zero, div_one]
    rfl
  rw [hφγ] at htr
  rw [← hwj, cfK_xi_succ, ← htr]
  exact cofaceGK_congr_lt _ _ Q (fun m hm => (hφletter m hm).symm) j.rev

end Actual

end SkewRibbonRecognition
