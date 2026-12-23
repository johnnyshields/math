/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.TwoCopyPairMarked
import SkewRibbonRecognition.Cofaces.TransposeCofaceFlags
import SkewRibbonRecognition.Completion.CaseBSlots
import SkewRibbonRecognition.Endpoints.ScalarOfS6

/-!
# Physical cofaces under ordinary type-(b) transport

Formalizes the own-field transport in `ph:active-dichotomy` and `ph:transpose`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison Endpoints SkewCoframeRigidity.Coframe

/-- The physical right coframe coefficient on a whole diagram. -/
noncomputable def physicalG (J : Diagram) (x : ℤ) : FractionRing Lambda :=
  (rightCoframe fracLetters (cellProfile J).2).coeff x.toNat

/-- The physical numerator coefficient on a whole diagram. -/
noncomputable def physicalP (J : Diagram) (x : ℤ) : FractionRing Lambda :=
  (numeratorOfProfile fracLetters (cellProfile J).2).coeff x.toNat

private theorem physicalG_eq_coface {J : Diagram} (j : Fin (cellProfile J).1) :
    physicalG J (properCols (cellProfile J).2 j) = cofaceG (cellProfile J).2 j :=
  coeff_rightCoframe_properCol _ j

private theorem physicalP_eq_coface {J : Diagram} (hJ : IsConnectedSkew J) {a : ℤ}
    (ha : 0 ≤ a) (haN : a < span J) : physicalP J a = cofaceP (cellProfile J).2 a := by
  unfold physicalP
  rw [coeff_numerator_cofaceP _ _ (by rwa [← span_eq_xi_zero hJ, Int.toNat_of_nonneg ha]),
    Int.toNat_of_nonneg ha]

private theorem physicalG_eq_return {J : Diagram} {a : ℤ} (ha : a ∈ betaY J) :
    physicalG J a = mixedGt J a := by
  obtain ⟨i, hi⟩ := mem_betaY_iff.mp ha
  by_cases h : i = Fin.last _
  · have ha0 : a = 0 := by rw [← hi, h, Profile.zeta_last]
    rw [ha0, mixedGt_eq_P]
    unfold mixedGtP
    rw [dite_eq_right (fun ⟨j, hj⟩ => (properCols_pos _ j).ne' hj)]
    change (rightCoframe fracLetters (cellProfile J).2).coeff 0 = 1
    exact coeff_zero_rightCoframe _
  · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr h
    rw [← hi]
    change physicalG J (properCols (cellProfile J).2 j) = mixedGt J (properCols (cellProfile J).2 j)
    rw [physicalG_eq_coface, mixedGt_eq_P, mixedGtP_castSucc]

private theorem physicalG_anti {J : Diagram} (hJ : IsConnectedSkew J) (a : ℤ) :
    physicalG (antitranspose J) a = (-1) ^ a.toNat * lambdaInvol (physicalP J a) :=
  (transpose_coeff hJ).1 a.toNat

private theorem physicalP_anti {J : Diagram} (hJ : IsConnectedSkew J) {a : ℤ}
    (haN : a < span J) : physicalP (antitranspose J) a = (-1) ^ a.toNat * lambdaInvol (physicalG J a) :=
  (transpose_coeff hJ).2 a.toNat (by have := SkewGluing.span_pos hJ; omega)

private theorem physical_div_anti {p g : FractionRing Lambda} (a u : ℤ) :
    ((-1) ^ a.toNat * lambdaInvol p) / ((-1) ^ u.toNat * lambdaInvol g) =
      (-1) ^ (a.toNat + u.toNat) * lambdaInvol (p / g) := by
  rw [mul_div_mul_comm, ← map_div₀, div_eq_mul_inv ((-1 : FractionRing Lambda) ^ a.toNat),
    ← inv_pow, inv_neg, inv_one, pow_add]

private theorem physical_div_pair_anti {p p' g g' : FractionRing Lambda}
    {a a' u u' : ℤ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hu : 0 ≤ u) (hu' : 0 ≤ u')
    (hshift : a' - a = u' - u) {σ : ℚ}
    (h : p' / g' = (σ : FractionRing Lambda) * (p / g)) :
    ((-1) ^ a'.toNat * lambdaInvol p') / ((-1) ^ u'.toNat * lambdaInvol g') =
      (σ : FractionRing Lambda) *
        (((-1) ^ a.toNat * lambdaInvol p) / ((-1) ^ u.toNat * lambdaInvol g)) := by
  have hpow : (-1 : FractionRing Lambda) ^ (a'.toNat + u'.toNat) =
      (-1) ^ (a.toNat + u.toNat) := by
    rcases le_total u u' with h | h
    · rw [show a'.toNat + u'.toNat = a.toNat + u.toNat + 2 * (u'.toNat - u.toNat) by omega,
        pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    · symm
      rw [show a.toNat + u.toNat = a'.toNat + u'.toNat + 2 * (u.toNat - u'.toNat) by omega,
        pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [physical_div_anti, physical_div_anti, hpow, h, map_mul, map_ratCast]
  ring

/-- In the original type-(b) field normalize by the two actual returned numerator coefficients,
 i.e. by the product of each field's denominator normalization and its own returned clock. -/
structure OrdinaryPairPhysicalB (μ : MarkedInner) (s t δ i j : ℤ) : Prop where
  pLo : (μ.width : ℤ) < i
  pHi : i < span μ.E
  gLo : (μ.width : ℤ) < j
  gHi : j < span μ.E
  pStarLo : (μ.width : ℤ) < i + ((μ.width : ℤ) - s - t)
  pStarHi : i + ((μ.width : ℤ) - s - t) < span μ.rotate.E
  gStarLo : (μ.width : ℤ) < j + ((μ.width : ℤ) - s - t)
  gStarHi : j + ((μ.width : ℤ) - s - t) < span μ.rotate.E
  pGap : i ∉ betaX μ.E
  pStarGap : i + ((μ.width : ℤ) - s - t) ∉ betaX μ.rotate.E
  gCol : j ∈ betaY μ.E
  gStarCol : j + ((μ.width : ℤ) - s - t) ∈ betaY μ.rotate.E
  line : i + j = (μ.period + μ.width) + δ - ((μ.width : ℤ) - s - t)
  norm : physicalP μ.E t ≠ 0
  normStar : physicalP μ.rotate.E ((μ.width : ℤ) - s) ≠ 0
  eqs : ∃ σ : ℚ,
    physicalP μ.rotate.E (i + ((μ.width : ℤ) - s - t)) /
      physicalP μ.rotate.E ((μ.width : ℤ) - s) =
        (σ : FractionRing Lambda) * (physicalP μ.E i / physicalP μ.E t) ∧
    physicalG μ.rotate.E (j + ((μ.width : ℤ) - s - t)) /
      physicalP μ.rotate.E ((μ.width : ℤ) - s) =
        (σ : FractionRing Lambda) * (physicalG μ.E j / physicalP μ.E t)

/-- The two normalizers come from different end solves, even at unequal returned cofactors. -/
private theorem physicalG_normalizers {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a)
    (hW : μ.W.Nonempty) {s t : ℤ} (hph : μ.IsPhases s t) :
    physicalG μ.E t = lowerNormalizer μ.W s t ∧
      physicalG μ.rotate.E ((μ.width : ℤ) - s) = upperNormalizer μ.W s t μ.width := by
  have hcol {ν : MarkedInner} (hl : ν.IsLegal) (hc : ν.case = .a)
      (hW : ν.W.Nonempty) {a b : ℤ} (hph : ν.IsPhases a b) : b ∈ betaY ν.E := by
    obtain ⟨ha, hav, hb, hbv⟩ := ordinary_phases hl hc hph hW
    have hspan := (period_span hl).2
    have hr := hl.period_pos
    exact (mem_betaY_iff_Yw hl.1.1 _).2 ⟨hb, by omega, (ordinary_slots hl hc hph hW).2.1⟩
  have hcr : μ.rotate.case = .a := by rw [MarkedInner.rotate_case, hc]; rfl
  have hlr := MarkedInner.isLegal_rotate hl
  have hWr := MarkedInner.rotate_W_nonempty hW
  have hphr := (show μ.IsLegalNonempty from ⟨hl, hW⟩).isPhases_rotate hph
  exact ⟨(physicalG_eq_return (hcol hl hc hW hph)).trans (ordinary_mark_solve hl hc hph hW).2.1,
    (physicalG_eq_return (hcol hlr hcr hWr hphr)).trans (ordinary_mark_solve_star hl hc hph hW).2⟩

set_option maxHeartbeats 2000000 in
/-- The original case-(b) cofaces transport to the two complete marked cofaces of case (a).
 The input `i` becomes a genuine column, and the old column at `j` becomes a genuine missing row.
 Normalizing each identity by its own return preserves the same multiplier in both identities. -/
theorem ordinary_pair_marked_of_physical_b {μ : MarkedInner} (hl : μ.IsLegal)
    (hc : μ.case = .b) (hW : μ.W.Nonempty) {s t δ i j : ℤ} (hph : μ.IsPhases s t)
    (h : OrdinaryPairPhysicalB μ s t δ i j) :
    ∃ (k : Fin (cellProfile μ.anti.E).1) (k' : Fin (cellProfile μ.anti.rotate.E).1),
      properCols (cellProfile μ.anti.E).2 k = i ∧ OrdinaryPairMarked μ.anti s t δ k k' j := by
  obtain ⟨hlK, hcK, hphK, hWK, hE, hr, hv⟩ := caseB_anti_data hl hc hph hW
  have hJ := hl.1.1
  have hJs := (MarkedInner.isLegal_rotate hl).1.1
  have hK := hlK.1.1
  have hKs := (MarkedInner.isLegal_rotate hlK).1.1
  have hEs : μ.anti.rotate.E = antitranspose μ.rotate.E := by
    rw [MarkedInner.rotate_E, hE, rotate_antitranspose, ← MarkedInner.rotate_E]
  let ε : ℤ := (μ.width : ℤ) - s - t
  have hav : (0 : ℤ) ≤ μ.width := by positivity
  obtain ⟨hs, hsv, ht, htv⟩ := ordinaryB_phases hl hc hph hW
  have hi : 0 < i := lt_of_le_of_lt hav h.pLo
  have hj : 0 < j := lt_of_le_of_lt hav h.gLo
  have his : 0 < i + ε := lt_of_le_of_lt hav h.pStarLo
  have hjs : 0 < j + ε := lt_of_le_of_lt hav h.gStarLo
  have hY : i ∈ betaY μ.anti.E := by
    rw [hE]
    exact (betaY_antitranspose_iff hJ (by omega) h.pHi).2 h.pGap
  have hYs : i + ε ∈ betaY μ.anti.rotate.E := by
    rw [hEs]
    exact (betaY_antitranspose_iff hJs (by omega) h.pStarHi).2 h.pStarGap
  obtain ⟨k, hk⟩ := (properCols_ex_iff _ i).2 ⟨mem_betaY_iff.1 hY, hi.ne'⟩
  obtain ⟨k', hk'⟩ := (properCols_ex_iff _ (i + ε)).2 ⟨mem_betaY_iff.1 hYs, his.ne'⟩
  have hX : j ∉ betaX μ.anti.E := by
    rw [hE, betaX_antitranspose_iff hJ (by omega) h.gHi]
    exact not_not_intro h.gCol
  have hXs : j + ε ∉ betaX μ.anti.rotate.E := by
    rw [hEs, betaX_antitranspose_iff hJs (by omega) h.gStarHi]
    exact not_not_intro h.gStarCol
  have hKN : (cellProfile μ.anti.E).2.xi 0 = span μ.E := by
    rw [← span_eq_xi_zero hK, hE, span_antitranspose]
  have hKsN : (cellProfile μ.anti.rotate.E).2.xi 0 = span μ.rotate.E := by
    rw [← span_eq_xi_zero hKs, hEs, span_antitranspose]
  obtain ⟨σ, hp, hg⟩ := h.eqs
  have hgd : physicalG μ.anti.rotate.E (i + ε) / physicalG μ.anti.rotate.E ((μ.width : ℤ) - s) =
      (σ : FractionRing Lambda) * (physicalG μ.anti.E i / physicalG μ.anti.E t) := by
    rw [hEs, hE, physicalG_anti hJs, physicalG_anti hJs, physicalG_anti hJ, physicalG_anti hJ]
    exact physical_div_pair_anti hi.le his.le ht (by omega) (by dsimp [ε]; ring) hp
  have hpd : physicalP μ.anti.rotate.E (j + ε) / physicalG μ.anti.rotate.E ((μ.width : ℤ) - s) =
      (σ : FractionRing Lambda) * (physicalP μ.anti.E j / physicalG μ.anti.E t) := by
    rw [hEs, hE, physicalP_anti hJs h.gStarHi, physicalP_anti hJ h.gHi,
      physicalG_anti hJs, physicalG_anti hJ]
    exact physical_div_pair_anti hj.le hjs.le ht (by omega) (by dsimp [ε]; ring) hg
  have g0 : physicalG μ.anti.E t ≠ 0 := by
    rw [hE, physicalG_anti hJ]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) ((map_ne_zero_iff _ lambdaInvol.injective).2 h.norm)
  have gS0 : physicalG μ.anti.rotate.E ((μ.width : ℤ) - s) ≠ 0 := by
    rw [hEs, physicalG_anti hJs]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) ((map_ne_zero_iff _ lambdaInvol.injective).2 h.normStar)
  obtain ⟨g, gS⟩ := physicalG_normalizers hlK hcK hWK hphK
  rw [hv] at gS
  obtain ⟨hm₁, hm₂, -, -⟩ := markCofactor_data hlK hcK hphK hWK
  have ratio :
      physicalG μ.anti.rotate.E ((μ.width : ℤ) - s) / physicalG μ.anti.E t =
      algebraMap Lambda (FractionRing Lambda) (markCofactor μ.anti.W s 0) /
        algebraMap Lambda (FractionRing Lambda) (markCofactor μ.anti.W μ.anti.width t) := by
    rw [g, gS, ← hv]
    unfold lowerNormalizer upperNormalizer
    have h₁ := (map_ne_zero_iff _ (IsFractionRing.injective Lambda (FractionRing Lambda))).2 hm₁
    have h₂ := (map_ne_zero_iff _ (IsFractionRing.injective Lambda (FractionRing Lambda))).2 hm₂
    have hΓ : algebraMap Lambda (FractionRing Lambda) (markGamma μ.anti.W s t) ≠ 0 := by
      intro hz
      apply g0
      rw [g, lowerNormalizer, hz, zero_div]
    field_simp
  have unscale {x y : FractionRing Lambda}
      (heq : x / physicalG μ.anti.rotate.E ((μ.width : ℤ) - s) =
        (σ : FractionRing Lambda) * (y / physicalG μ.anti.E t)) :
      x = (σ : FractionRing Lambda) *
        (algebraMap Lambda (FractionRing Lambda) (markCofactor μ.anti.W s 0) /
          algebraMap Lambda (FractionRing Lambda) (markCofactor μ.anti.W μ.anti.width t)) * y := by
    rw [← ratio]
    apply (div_left_inj' gS0).1
    rw [heq]
    field_simp
  have hgE := unscale hgd
  have hpE := unscale hpd
  rw [← hk', ← hk, physicalG_eq_coface, physicalG_eq_coface] at hgE
  rw [physicalP_eq_coface hKs hjs.le (by rw [hEs, span_antitranspose]; exact h.gStarHi),
    physicalP_eq_coface hK hj.le (by rw [hE, span_antitranspose]; exact h.gHi)] at hpE
  refine ⟨k, k', hk, ?_⟩
  unfold OrdinaryPairMarked OrdinaryPairMarkedQ
  refine ⟨by rw [hk', hk, hv], hj, fun x hx => hX (mem_betaX_iff.2 ⟨x, hx⟩),
    by rw [hKN]; exact h.gHi, ?_, ?_, ⟨σ, hgE, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hv]
    exact fun x hx => hXs (mem_betaX_iff.2 ⟨x, hx⟩)
  · rw [hKsN, hv]
    exact h.gStarHi
  · simpa only [ε, hv] using hpE
  · rw [hv]
    exact h.gStarLo
  · rw [hk, hv]
    exact h.pStarLo
  · rw [hv]
    exact h.gLo
  · rw [hk, hv]
    exact h.pLo
  · rw [hk, hv, hr, add_comm]
    exact h.line

/-- Remove the common nonzero returned clock from the type-(b) coface equations. The two
denominator normalizers remain those of their respective whole diagrams. -/
theorem ordinary_b_pairs_div_clock {μ : MarkedInner} {s t i j : ℤ}
    {σ : ℚ} {R : FractionRing Lambda} (hR : R ≠ 0)
    (hg : physicalG μ.E s ≠ 0)
    (hgS : physicalG μ.rotate.E ((μ.width : ℤ) - t) ≠ 0)
    (hclock : physicalP μ.E t = physicalG μ.E s * R)
    (hclockS : physicalP μ.rotate.E ((μ.width : ℤ) - s) =
      physicalG μ.rotate.E ((μ.width : ℤ) - t) * R)
    (hP : physicalP μ.rotate.E (i + ((μ.width : ℤ) - s - t)) /
        physicalG μ.rotate.E ((μ.width : ℤ) - t) =
      (σ : FractionRing Lambda) * (physicalP μ.E i / physicalG μ.E s))
    (hG : physicalG μ.rotate.E (j + ((μ.width : ℤ) - s - t)) /
        physicalG μ.rotate.E ((μ.width : ℤ) - t) =
      (σ : FractionRing Lambda) * (physicalG μ.E j / physicalG μ.E s)) :
    physicalP μ.E t ≠ 0 ∧ physicalP μ.rotate.E ((μ.width : ℤ) - s) ≠ 0 ∧
      (physicalP μ.rotate.E (i + ((μ.width : ℤ) - s - t)) /
        physicalP μ.rotate.E ((μ.width : ℤ) - s) =
        (σ : FractionRing Lambda) * (physicalP μ.E i / physicalP μ.E t)) ∧
      (physicalG μ.rotate.E (j + ((μ.width : ℤ) - s - t)) /
        physicalP μ.rotate.E ((μ.width : ℤ) - s) =
        (σ : FractionRing Lambda) * (physicalG μ.E j / physicalP μ.E t)) := by
  rw [hclock, hclockS]
  refine ⟨mul_ne_zero hg hR, mul_ne_zero hgS hR, ?_, ?_⟩
  · rw [← div_div, ← div_div, hP, mul_div_assoc]
  · rw [← div_div, ← div_div, hG, mul_div_assoc]

end SkewRibbonRecognition
