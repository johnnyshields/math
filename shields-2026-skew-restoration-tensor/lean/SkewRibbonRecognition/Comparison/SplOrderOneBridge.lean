-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplOrderOneBridge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplOrderOneBridge.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplOrderOneBridge.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplOrderOne
import SkewRibbonRecognition.Comparison.SplEndpointBridge
import SkewRibbonRecognition.Cofaces.ChartBaseOrd

/-!
# The order-one native-row value at the actual letters

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`, `ph:P-borders`: the
`n = 1` row value of the chart, `[u¹] L_w = -G'_{r+δ}`, reads as `cf_w = G'_{r+δ}` in the chart
alphabet (`chartBase_leftRecord_one`), and at the actual letters as `cf_w = G_{J, r+δ}`
(`actual_cfK_eq_point`): the left coframe of `J` at the native row `w`, equivalently `(C_J)_{r+δ}`,
equals the right coframe at the outside column `r + δ`.  This is the starred border
`G^{*'}_{r+δ} = G'_{r+δ}` used in the tail identity.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Endpoints

section Base

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) {s t : ℤ}
  (hph : L.μ.IsPhases s t)
include hc hW hph

set_option maxHeartbeats 800000 in
/-- **The first-order left record of the wave-free ordinary chart at every native row, `t = 0`.** -/
theorem chartBase_leftRecord_one (ht : t = 0) {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀)
    (hCi : Function.Injective C₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX L.μ.E ∧ 0 < x ∧ x < L.μ.period)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔
      y ∈ betaY L.μ.E ∧ 0 ≤ y ∧ y < L.μ.period ∧ y ≠ t)
    (b : Fin k) :
    PowerSeries.coeff 1 (leftRecord (landingBaseAlphabet L s.toNat t.toNat) L.μ.period.toNat s
        B₀ C₀ b) =
      -cfK (landingBaseAlphabet L s.toNat t.toNat) (cellProfile L.μ.E).2 (B₀ b) /
        cfK (landingBaseAlphabet L s.toNat t.toNat) (cellProfile L.μ.E).2 (L.μ.period + s) := by
  classical
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hl hW hc hph
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  set P := (cellProfile L.μ.E).2 with hPdef
  have hN : P.xi 0 = (L.μ.period : ℤ) + L.μ.width := by
    have := span_eq_xi_zero hl.1.1
    rw [← this]; exact hsp
  have hag : ∀ m ≤ P.xi 0, landingAlphabet L s.toNat t.toNat m =
      landingBaseAlphabet L s.toNat t.toNat m := fun m hm =>
    landingAlphabet_eq_base_low L _ _ m (by rw [hrz]; omega)
  have hneg : ∀ m < 0, landingBaseAlphabet L s.toNat t.toNat m = 0 := fun m hm => by
    unfold landingBaseAlphabet chartAlphabet; simp [hm]
  obtain ⟨h0f, hdetTf, hcf0f⟩ := chart_local_hyps hc hW hph B₀ C₀ hBi hCi hB hC
  have hcf := cfK_congr (landingAlphabet L s.toNat t.toNat)
    (landingBaseAlphabet L s.toNat t.toNat) P hag
  have hbr : ∀ i : Fin k, B₀ i < L.μ.period := fun i =>
    ((hB (B₀ i)).1 (Finset.mem_image_of_mem _ (Finset.mem_univ i))).2.2
  have hcn : ∀ j : Fin k, 0 ≤ C₀ j := fun j =>
    ((hC (C₀ j)).1 (Finset.mem_image_of_mem _ (Finset.mem_univ j))).2.1
  have e0 : blockZero (landingBaseAlphabet L s.toNat t.toNat) B₀ C₀ =
      blockZero (landingAlphabet L s.toNat t.toNat) B₀ C₀ := by
    ext i j; simp only [blockZero, Matrix.of_apply]
    exact (hag _ (by have := hbr i; have := hcn j; omega)).symm
  have hQ0 : P.rotate.xi 0 = P.xi 0 := by
    rw [Profile.xi_rotate]; simp [Profile.zeta_last]
  have hrow : ∀ i : Fin (cellProfile L.μ.E).1, properRows P.rotate i ≤ P.xi 0 := fun i => by
    have := P.rotate.xi_strictAnti.antitone (Fin.zero_le i.succ)
    simp only [properRows]; omega
  have hcol : ∀ j : Fin (cellProfile L.μ.E).1, 0 ≤ properCols P.rotate j := fun j => by
    simp only [properCols]
    have := P.rotate.zeta_strictAnti.antitone (Fin.le_last j.castSucc)
    rw [Profile.zeta_last] at this; exact this
  have eT : jtK (landingBaseAlphabet L s.toNat t.toNat) (properRows P.rotate)
      (properCols P.rotate) =
      jtK (landingAlphabet L s.toNat t.toNat) (properRows P.rotate) (properCols P.rotate) := by
    ext i j; simp only [jtK, Matrix.of_apply]
    exact (hag _ (by have := hrow i; have := hcol j; omega)).symm
  have hcf0 : cfK (landingBaseAlphabet L s.toNat t.toNat) P ((L.μ.period : ℤ) + s) ≠ 0 := by
    rw [← hcf]; exact hcf0f
  exact leftRecord_order_one_ordinary_det _ hneg hl hW hc hph ht B₀ C₀ hBi hCi hB hC
    (by rw [e0]; exact h0f) (by rw [eT]; exact hdetTf) hcf0 b


end Base

section Out

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty)
  (hph : L.μ.IsPhases (L.μ.width : ℤ) 0)
include hc hW hph

/-- **The base denominator above the width is the sum of the outside coordinates.** -/
theorem coeff_landingBaseG_high (n : ℕ) (hn : L.μ.width < n) :
    (landingBaseG L (L.μ.width : ℤ).toNat (0 : ℤ).toNat).coeff n =
      ∑ g : OutsideG L.μ.E L.μ.width,
        if n = g.val.toNat then landingX L (landingGC L g) else 0 := by
  classical
  unfold landingBaseG
  rw [if_neg (not_isMixed_of_a hc), sub_zero, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_X_pow]
  have e1 : (if n = (0 : ℤ).toNat then (1 : CoordField (LandingCoords L)) else 0) = 0 := by
    rw [if_neg]; intro h; simp at h; omega
  have e2 : (∑ k ∈ lowGPositions L (0 : ℤ).toNat,
      Polynomial.C (landingX L (.inr (.inr (.inl (.inr k))))) * Polynomial.X ^ k).coeff n = 0 := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    intro hnk
    simp only [lowGPositions, Finset.mem_filter, Finset.mem_range] at hk
    omega
  have e3 : (∑ g : OutsideG L.μ.E L.μ.width,
      Polynomial.C (landingX L (landingGC L g)) * Polynomial.X ^ g.val.toNat).coeff n =
      ∑ g : OutsideG L.μ.E L.μ.width,
        if n = g.val.toNat then landingX L (landingGC L g) else 0 := by
    rw [Polynomial.finsetSum_coeff]
    exact Finset.sum_congr rfl fun g _ => Polynomial.coeff_C_mul_X_pow _ _ _
  rw [e1, e2, e3, zero_add, zero_add]

end Out

section Actual

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty)
  (hph : L.μ.IsPhases (L.μ.width : ℤ) 0)
include hc hW hph

/-- **A chart coframe value equal to a polynomial in the chart coordinates specializes to the
actual letters at the fine point.** -/
theorem actual_cfK_eq_poly (j : Fin (cellProfile L.μ.E).1) {x : ℤ}
    (hxj : (cellProfile L.μ.E).2.xi j.succ = x)
    (q : MvPolynomial (LandingCoords L) ℚ)
    (hchart : cfK (landingBaseAlphabet L (L.μ.width : ℤ).toNat (0 : ℤ).toNat)
        (cellProfile L.μ.E).2 x = algebraMap _ (CoordField (LandingCoords L)) q) :
    ∃ Gp : ℤ → FractionRing Lambda,
      (∀ y, Gp y = gfullK hΛ (cellProfile L.μ.E).2 y / gfullK hΛ (cellProfile L.μ.E).2 0) ∧
      cfK hΛK (cellProfile L.μ.E).2 x = MvPolynomial.aeval (finePoint L hΛ Gp) q := by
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
  rw [← hxj, cfK_xi_succ] at hcf
  have hγ : f (ι q) = algebraMap _ (CoordField (LandingCoords L)) q := RingHom.congr_fun hfι q
  have hrel : cofaceGK (fun m => f (hR m)) Q j.rev = f (ι q) := by
    rw [hγ, ← hcf]
    exact cofaceGK_congr_lt _ _ Q (fun m hm => hfletter m hm) j.rev
  have htr := cofaceGK_const_transfer f hf φ hR Q hDf hDφ j.rev _ hrel
  have hφγ : φ (ι q) = MvPolynomial.aeval c q := RingHom.congr_fun hφι q
  rw [hφγ] at htr
  refine ⟨Gp, hGp, ?_⟩
  rw [← hxj, cfK_xi_succ, ← htr]
  exact cofaceGK_congr_lt _ _ Q (fun m hm => (hφletter m hm).symm) j.rev


/-- **The order-one native-row value at the actual letters**: if the chart's `n = 1` row value holds
at the native row `w`, then `cf_w = G_{J, r+v-w}` for the actual letters. -/
theorem actual_cfK_one_eq_gfullK {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀)
    (hCi : Function.Injective C₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX L.μ.E ∧ 0 < x ∧ x < L.μ.period)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔
      y ∈ betaY L.μ.E ∧ 0 ≤ y ∧ y < L.μ.period ∧ y ≠ 0)
    {w : ℤ} (hw0 : 0 < w) (hwr : w < L.μ.period) (b : Fin k) (hb : B₀ b = w)
    (j : Fin (cellProfile L.μ.E).1) (hwj : (cellProfile L.μ.E).2.xi j.succ = w)
    (hrow : PowerSeries.coeff 1 (rowRecordAt (landingBaseAlphabet L (L.μ.width : ℤ).toNat
        (0 : ℤ).toNat) L.μ.period.toNat (L.μ.width : ℤ) B₀ C₀ w) =
      -(landingBaseG L (L.μ.width : ℤ).toNat (0 : ℤ).toNat).coeff
        ((L.μ.period + L.μ.width : ℤ) - w).toNat) :
    cfK hΛK (cellProfile L.μ.E).2 w
      = gfullK hΛK (cellProfile L.μ.E).2 ((L.μ.period + L.μ.width : ℤ) - w) := by
  classical
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hl hW hc hph
  have hN : (cellProfile L.μ.E).2.xi 0 = (L.μ.period : ℤ) + L.μ.width := by
    have := span_eq_xi_zero hl.1.1
    rw [← this]; exact hsp
  have hex : ∃ b, B₀ b = w := ⟨b, hb⟩
  have hnz : (((L.μ.period + L.μ.width : ℤ) - w).toNat : ℤ) = (L.μ.period + L.μ.width : ℤ) - w :=
    Int.toNat_of_nonneg (by omega)
  set n : ℕ := ((L.μ.period + L.μ.width : ℤ) - w).toNat with hn
  -- the chart side
  have hch : cfK (landingBaseAlphabet L (L.μ.width : ℤ).toNat (0 : ℤ).toNat)
      (cellProfile L.μ.E).2 w
      = (landingBaseG L (L.μ.width : ℤ).toNat (0 : ℤ).toNat).coeff n := by
    unfold rowRecordAt at hrow
    rw [dite_eq_left hex] at hrow
    rw [chartBase_leftRecord_one hc hW hph rfl B₀ C₀ hBi hCi hB hC, hex.choose_spec] at hrow
    have hone : cfK (landingBaseAlphabet L (L.μ.width : ℤ).toNat (0 : ℤ).toNat)
        (cellProfile L.μ.E).2 (L.μ.period + (L.μ.width : ℤ)) = 1 := by
      rw [← hN]; exact cfK_xi_zero _ _
    rw [hone, div_one, neg_inj] at hrow
    exact hrow
  have hnv : L.μ.width < n := by omega
  rw [coeff_landingBaseG_high hc hW hph n hnv] at hch
  set q : MvPolynomial (LandingCoords L) ℚ := ∑ g : OutsideG L.μ.E L.μ.width,
    if n = g.val.toNat then MvPolynomial.X (landingGC L g) else 0 with hq
  have hchq : cfK (landingBaseAlphabet L (L.μ.width : ℤ).toNat (0 : ℤ).toNat)
      (cellProfile L.μ.E).2 w = algebraMap _ (CoordField (LandingCoords L)) q := by
    rw [hch, hq, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    split_ifs
    · rfl
    · rw [map_zero]
  obtain ⟨Gp, hGp, hcfq⟩ := actual_cfK_eq_poly hc hW hph j hwj q hchq
  rw [hcfq, hq, map_sum]
  by_cases hg : ∃ g : OutsideG L.μ.E L.μ.width, g.val.toNat = n
  · obtain ⟨g0, hg0⟩ := hg
    have hv0 : (g0.val : ℤ) = (L.μ.period + L.μ.width : ℤ) - w := by
      have hpos : 0 < g0.val := by
        have := g0.2
        simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo] at this
        have : (0 : ℤ) ≤ L.μ.width := by positivity
        omega
      have : ((g0.val.toNat : ℕ) : ℤ) = g0.val := Int.toNat_of_nonneg hpos.le
      omega
    rw [Finset.sum_eq_single g0]
    · rw [if_pos hg0.symm, MvPolynomial.aeval_X]
      simp only [landingGC, finePoint]
      rw [hGp, hv0]
      show gfullK hΛ _ _ / gfullK hΛ _ 0 = gfullK hΛK _ _
      rw [gfullK_zero, div_one]
      rfl
    · intro g _ hgne
      rw [if_neg (fun h => hgne (Subtype.ext (by
        have hp : 0 < g.val := by
          have := g.2
          simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo] at this
          have : (0 : ℤ) ≤ L.μ.width := by positivity
          omega
        have hp0 : 0 < g0.val := by
          have := g0.2
          simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo] at this
          have : (0 : ℤ) ≤ L.μ.width := by positivity
          omega
        have e1 : ((g.val.toNat : ℕ) : ℤ) = g.val := Int.toNat_of_nonneg hp.le
        have e2 : ((g0.val.toNat : ℕ) : ℤ) = g0.val := Int.toNat_of_nonneg hp0.le
        omega))), map_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · push Not at hg
    rw [Finset.sum_eq_zero fun g _ => by rw [if_neg (fun h => hg g h.symm), map_zero]]
    symm
    refine gfullK_eq_zero hΛK _ _ fun i hi => ?_
    have hY : ((L.μ.period + L.μ.width : ℤ) - w) ∈ betaY L.μ.E :=
      Endpoints.mem_betaY_iff.mpr ⟨i, hi⟩
    have hmem : ((L.μ.period + L.μ.width : ℤ) - w) ∈ availableCols L.μ.E L.μ.width := by
      simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo]
      exact ⟨⟨by omega, by rw [show ((span L.μ.E : ℕ) : ℤ) = L.μ.period + L.μ.width from hsp]; omega⟩,
        hY⟩
    exact hg ⟨_, hmem⟩ (by simp [hn])

end Actual

end SkewRibbonRecognition
