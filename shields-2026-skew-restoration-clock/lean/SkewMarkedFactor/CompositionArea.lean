-- TODO-COPIED: skew-area-induction/lean/SkewMarkedFactor/CompositionArea.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-marked-factor/lean/SkewMarkedFactor/CompositionArea.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
import SkewMarkedFactor.MixedProbe
import SkewMarkedFactor.DiscreteMarkGeometry

/-!
# Area of a legal composition

«Discrete interiors at a common period» (`sec:discrete`, `lem:area-law`, `eq:area-law`)
of `shields-2026-skew-marked-factor.tex`.
-/

namespace SkewMarkedFactor
open SkewGluing SkewGluing.Plan MvPolynomial

variable {η : MarkedInner}

private noncomputable def markArea (η : MarkedInner) : ℕ :=
  η.W.card + (hatMarkFin η).card + (hatMiddleFin η).card

private theorem normalizer_homogeneous (h : η.IsLegal) :
    IsWeightedHomogeneous degWeight (normalizerRow η) η.W.card ∧
    IsWeightedHomogeneous degWeight (normalizerColumn η) (hatMarkFin η).card ∧
    IsWeightedHomogeneous degWeight (normalizerDiagonal η) (hatMiddleFin η).card :=
  ⟨isWeightedHomogeneous_cellSchur h.isSkew_W, isWeightedHomogeneous_cellSchur h.isSkew_hatMarkFin,
    isWeightedHomogeneous_cellSchur h.isSkew_hatMiddleFin⟩

private theorem xi_has_mark_weight (h : η.IsLegal) (ho : η.IsOrdinary) :
    IsWeightedHomogeneous degWeight (xi η) (markArea η) := by
  obtain ⟨hA, hB, hC⟩ := normalizer_homogeneous h
  rw [xi_factor_normalizers h.readoutLegal ho]
  have hS : IsWeightedHomogeneous degWeight ((edgeSign η 1 : ℤ) : Lambda) 0 := by
    rw [← map_intCast (C : ℚ →+* Lambda)]
    exact isWeightedHomogeneous_C _ _
  simpa only [markArea, zero_add] using ((hS.mul hA).mul hB).mul hC

private theorem mixedChi_homogeneous (h : η.IsLegal) :
    IsWeightedHomogeneous degWeight (mixedChi η) (markArea η) := by
  obtain ⟨hA, hB, hC⟩ := normalizer_homogeneous h
  have hS : IsWeightedHomogeneous degWeight (-1 : Lambda) 0 :=
    (isWeightedHomogeneous_one ℚ degWeight).neg
  exact (by simpa only [mixedChi, markArea, nsmul_zero, zero_add] using
    (hS.pow (-η.v.1).toNat).mul ((hA.mul hB).mul hC))

/-- **Differs from the paper's route.** The degree of the actual period derivative gives the area
of the three mark pieces without counting the complement of the key ribbon. -/
private theorem legal_inner_area (h : η.IsLegal) : η.E.card = η.period.toNat + markArea η := by
  have hp : 0 < η.period.toNat := by have := h.period_pos; omega
  have hE := isWeightedHomogeneous_cellSchur h.1.1.1
  by_cases hm : η.case.IsMixed
  · obtain ⟨s, t, hph, -⟩ := mixed_rho_exists h hm
    have hρ : (0 : ℚ) < ((s - t : ℤ) : ℚ) := by
      exact_mod_cast (mixed_phase_bounds h hm hph).1
    have he := (mixed_covariance_full h hm hph).2.2
    have hne : wDeriv η.period.toNat (cellSchur η.E) ≠ 0 := by
      rw [he]
      exact mul_ne_zero (C_ne_zero.mpr hρ.ne') (mixedChi_ne_zero h)
    have hdeg := (wDeriv_homogeneous (k := η.period.toNat) hE).1
    have hlow : η.period.toNat ≤ η.E.card := le_of_not_gt fun hl =>
      hne ((wDeriv_homogeneous hE).2 hl)
    rw [he] at hdeg hne
    have e := IsWeightedHomogeneous.inj_right hne hdeg
      ((mixedChi_homogeneous h).C_mul ((s - t : ℤ) : ℚ))
    omega
  · have ho : η.IsOrdinary := hm
    have hne := xi_ne_zero h.readoutLegal ho
    have hlow : η.period.toNat ≤ η.E.card := le_of_not_gt fun hl =>
      hne (pDeriv_eq_zero_of_weight_lt hE hl)
    have e := IsWeightedHomogeneous.inj_right hne (homogeneous_pDeriv hE hp)
      (xi_has_mark_weight h ho)
    omega

private theorem row_generator_degree (h : η.IsLegal) (n : ℕ) :
    ∃ b, IsWeightedHomogeneous degWeight (compositionMap η (hPos n)) b := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, by rw [compositionMap_hPos_zero]; exact isWeightedHomogeneous_one ℚ degWeight⟩
  have hD := isConnectedSkew_rowCells (s := 0) (e := (n : ℤ)) (by exact_mod_cast hn)
  rw [compositionMap_hPos η hn]
  exact ⟨_, ((normalizer_homogeneous h).1.pow _).mul
    (isWeightedHomogeneous_cellSchur (h.isConnectedSkew_compose hD).1)⟩

private theorem row_generator_ne_zero (h : η.IsLegal) (n : ℕ) :
    compositionMap η (hPos n) ≠ 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [compositionMap_hPos_zero]; exact one_ne_zero
  have hD := isConnectedSkew_rowCells (s := 0) (e := (n : ℤ)) (by exact_mod_cast hn)
  rw [compositionMap_hPos η hn]
  exact mul_ne_zero (pow_ne_zero _ (normalizers_ne_zero h.readoutLegal).1)
    (cellSchur_ne_zero_of_connected (h.isConnectedSkew_compose hD))

/-- **Differs from the paper's route.** Mode-one covariance computes the weight of each generator
image by induction, instead of counting cells and overlaps of copies in a row composition. -/
private theorem compositionMap_hPos_homogeneous (h : η.IsLegal) (n : ℕ) :
    IsWeightedHomogeneous degWeight (compositionMap η (hPos n)) (n * η.E.card) := by
  induction n with
  | zero =>
    rw [compositionMap_hPos_zero, zero_mul]
    exact isWeightedHomogeneous_one ℚ degWeight
  | succ n ih =>
    obtain ⟨b, hb⟩ := row_generator_degree h (n + 1)
    have hgen := row_generator_ne_zero h n
    have hp : 0 < η.period.toNat := by have := h.period_pos; omega
    have harea := legal_inner_area h
    have htarget : b = (n + 1) * η.E.card := by
      by_cases hm : η.case.IsMixed
      · obtain ⟨s, t, hph, -⟩ := mixed_rho_exists h hm
        have hρ : (0 : ℚ) < ((s - t : ℤ) : ℚ) := by
          exact_mod_cast (mixed_phase_bounds h hm hph).1
        have hpq : (0 : ℚ) < (η.period : ℚ) := by exact_mod_cast h.period_pos
        let c : ℚ := (η.period : ℚ) * n + ((s - t : ℤ) : ℚ)
        have hc : 0 < c := add_pos_of_nonneg_of_pos (mul_nonneg hpq.le (Nat.cast_nonneg _)) hρ
        have hstep := (mixed_covariance_full h hm hph).2.1 1 (by decide) (hPos (n + 1))
        rw [one_mul, pow_one, mixedOp_hPos _ _ Nat.one_pos, ite_eq_left (by omega),
          Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hstep
        change _ = mixedChi η * compositionMap η (C c * hPos n) at hstep
        rw [compositionMap_C_mul, ← mul_assoc] at hstep
        have hne : mixedChi η * C c * compositionMap η (hPos n) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mixedChi_ne_zero h) (C_ne_zero.mpr hc.ne')) hgen
        have hlow : η.period.toNat ≤ b := le_of_not_gt fun hl =>
          hne (hstep ▸ (wDeriv_homogeneous hb).2 hl)
        have hdeg := (wDeriv_homogeneous (k := η.period.toNat) hb).1
        rw [hstep, mul_assoc] at hdeg
        rw [mul_assoc] at hne
        have e := IsWeightedHomogeneous.inj_right hne hdeg
          ((mixedChi_homogeneous h).mul (ih.C_mul c))
        rw [Nat.succ_mul]
        omega
      · have ho : η.IsOrdinary := hm
        have hstep := pDeriv_compositionMap_hPos h ho (j := n + 1) (k := 1) (by omega) (by decide)
        simp only [one_mul, show 1 ≤ n + 1 by omega, ↓reduceIte, pow_one, Nat.add_sub_cancel,
          ordinarySign, Nat.sub_self, pow_zero, ite_self] at hstep
        have hne := mul_ne_zero (xi_ne_zero h.readoutLegal ho) hgen
        have hlow : η.period.toNat ≤ b := le_of_not_gt fun hl =>
          hne (hstep ▸ pDeriv_eq_zero_of_weight_lt hb hl)
        have hdeg := homogeneous_pDeriv hb hp
        rw [hstep] at hdeg
        have e := IsWeightedHomogeneous.inj_right hne hdeg ((xi_has_mark_weight h ho).mul ih)
        rw [Nat.succ_mul]
        omega
    exact htarget ▸ hb

private theorem compositionMap_homogeneous (h : η.IsLegal) {a : ℕ} {f : Lambda}
    (hf : IsWeightedHomogeneous degWeight f a) :
    IsWeightedHomogeneous degWeight (compositionMap η f) (a * η.E.card) := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  rw [MvPolynomial.monomial_eq, compositionMap_C_mul, map_finsuppProd]
  refine IsWeightedHomogeneous.C_mul ?_ _
  have h1 := hf (mem_support_iff.mp hd)
  have ht : ∑ j ∈ d.support, d j * ((j : ℕ) * η.E.card) = a * η.E.card := by
    simpa only [Finsupp.weight_apply, Finsupp.sum, degWeight, smul_eq_mul, mul_assoc,
      Finset.sum_mul] using congrArg (· * η.E.card) h1
  rw [← ht]
  exact IsWeightedHomogeneous.prod _ _ _ fun j _ => by
    change IsWeightedHomogeneous degWeight (compositionMap η (X j ^ d j)) _
    rw [map_pow, ← hPos_pnat j]
    exact (compositionMap_hPos_homogeneous h (j : ℕ)).pow (d j)

private theorem legal_compose_area (h : η.IsLegal) {D : Diagram} (hD : IsConnectedSkew D) :
    (η.compose D).card = η.period.toNat * D.card + η.W.card * numRows D +
      (hatMarkFin η).card * numCols D + (hatMiddleFin η).card * span D := by
  obtain ⟨hA, hB, hC⟩ := normalizer_homogeneous h
  have hF := (isWeightedHomogeneous_cellSchur (h.isConnectedSkew_compose hD).1)
  have hs : IsWeightedHomogeneous degWeight (-1 : Lambda) 0 :=
    (isWeightedHomogeneous_one ℚ degWeight).neg
  have hleft := compositionMap_homogeneous h (isWeightedHomogeneous_cellSchur hD.1)
  rw [compositionMap_cellSchur h hD] at hleft
  have hright := ((hs.pow (signExponent η D)).mul
    (((hA.pow (D.card - numRows D)).mul (hB.pow (D.card - numCols D))).mul
      (hC.pow (D.card - span D)))).mul hF
  simp only [smul_eq_mul, mul_zero, zero_add] at hright
  have hdeg := IsWeightedHomogeneous.inj_right
    (mul_ne_zero (fullNormalizer_ne_zero h D)
      (cellSchur_ne_zero_of_connected (h.isConnectedSkew_compose hD))) hleft hright
  have harea := legal_inner_area h
  have hr : numRows D ≤ D.card := Finset.card_image_le
  have hc : numCols D ≤ D.card := by
    rw [numCols_eq_card_image_snd]
    exact Finset.card_image_le
  have hd : span D ≤ D.card := Finset.card_image_le
  unfold markArea at harea
  rw [harea, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.sub_mul, Nat.sub_mul, Nat.sub_mul] at hdeg
  rw [mul_comm η.period.toNat, mul_comm η.W.card, mul_comm (hatMarkFin η).card,
    mul_comm (hatMiddleFin η).card]
  have hr' := Nat.mul_le_mul_right η.W.card hr
  have hc' := Nat.mul_le_mul_right (hatMarkFin η).card hc
  have hd' := Nat.mul_le_mul_right (hatMiddleFin η).card hd
  omega

private theorem empty_edges_hatMiddle_eq (E : Diagram) :
    hatMiddleFin (emptyMarkV E) = hatMiddleFin (emptyMarkH E) := by
  unfold hatMiddleFin
  rw [EsDiff.middle_empty (ω := emptyMarkV E) rfl, EsDiff.middle_empty (ω := emptyMarkH E) rfl]
  rfl

/-- The area of the inner is a period plus the sizes of the three normalizer diagrams. -/
theorem readout_inner_area (h : η.IsReadoutLegal) :
    η.E.card = η.period.toNat + η.W.card + (hatMarkFin η).card + (hatMiddleFin η).card := by
  rcases h with h | ⟨hE, he⟩
  · simpa only [markArea, Nat.add_assoc] using legal_inner_area h
  · have heH := legal_inner_area (emptyMarkH_isLegal hE)
    change η.E.card = (emptyMarkH η.E).period.toNat + markArea (emptyMarkH η.E) at heH
    rw [he]
    rw [MarkAtlas.empty_period_eq, empty_edges_hatMiddle_eq,
      EsDiff.hatMarkFin_empty (ω := emptyMarkV η.E) rfl]
    rw [markArea, EsDiff.hatMarkFin_empty (ω := emptyMarkH η.E) rfl] at heH
    simpa [emptyMarkH, emptyMarkV] using heH

/-- The area law for any connected outer and readout-legal inner, including the two empty edges. -/
theorem readout_compose_area (h : η.IsReadoutLegal) {D : Diagram} (hD : IsConnectedSkew D) :
    (η.compose D).card = η.period.toNat * D.card + η.W.card * numRows D +
      (hatMarkFin η).card * numCols D + (hatMiddleFin η).card * span D := by
  rcases h with h | ⟨hE, he⟩
  · exact legal_compose_area h hD
  · have hg := ordinary_mark_gauge (MarkedInner.emptyMarkH_readoutLegal hE)
      (MarkedInner.emptyMarkV_readoutLegal hE) rfl (MarkAtlas.empty_period_eq η.E)
      rfl rfl (isConnectedSkew_antitranspose hD).2.1
    rw [antitranspose_antitranspose] at hg
    have hc := legal_compose_area (emptyMarkH_isLegal hE) (isConnectedSkew_antitranspose hD)
    rw [hg, card_antitranspose, span_antitranspose,
      EsDiff.hatMarkFin_empty (ω := emptyMarkH η.E) rfl] at hc
    rw [he, MarkAtlas.empty_period_eq, empty_edges_hatMiddle_eq,
      EsDiff.hatMarkFin_empty (ω := emptyMarkV η.E) rfl]
    simpa [emptyMarkH, emptyMarkV] using hc

end SkewMarkedFactor
