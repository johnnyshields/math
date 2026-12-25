/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/DiscreteSelectors.lean (cited tensor)
import SkewRestorationTensor.InnerRecovery
import SkewRestorationTensor.WeightedActivity
import SkewMarkedFactor.DiscreteTransport
import SkewGluing.CommonFactorGraph

/-!
# Mixed selectors for discrete outers

The active mixed row-domino selector produces equal actual probe functions,
including for an empty discrete interior.
-/

namespace SkewRestorationTensor

open SkewGluing SkewGluing.Plan SkewMarkedFactor MvPolynomial

/-- The actual inner functions and the normalized row selector agree for a
discrete mixed source. -/
theorem mixed_discrete_inner_and_normalized_row {χ θ : Chart}
    (hχ : χ.IsProperReadoutLegal) (hθ : θ.IsProperReadoutLegal)
    (hm : χ.ω.case.IsMixed) (hI : DiscreteInterior χ.D)
    (hP : cellSchur θ.parent = cellSchur χ.parent) (hp : θ.period = χ.period) :
    cellSchur χ.ω.E = cellSchur θ.ω.E ∧
      normalizerRow χ.ω * cellSchur (χ.ω.compose probeRow) =
        normalizerRow θ.ω * cellSchur (θ.ω.compose probeRow) := by
  have hm' := (equal_parent_mixed_iff hχ hθ hP hp).mp hm
  have hχl := readoutLegal_isLegal_of_mixed hχ.2.2.2 hm
  have hθl := readoutLegal_isLegal_of_mixed hθ.2.2.2 hm'
  obtain ⟨s, t, hph, -⟩ := mixed_rho_exists hχl hm
  obtain ⟨s', t', hph', -⟩ := mixed_rho_exists hθl hm'
  obtain ⟨hρ, hρp⟩ := mixed_phase_bounds hχl hm hph
  have hp0 : 0 < (χ.ω.period : ℚ) := by exact_mod_cast hχl.period_pos
  have hρ0 : 0 < ((s - t : ℤ) : ℚ) := by exact_mod_cast hρ
  have hρlt : ((s - t : ℤ) : ℚ) < (χ.ω.period : ℚ) := by exact_mod_cast hρp
  obtain ⟨hκ, α, β, hα, htwo⟩ :=
    discrete_weighted_selector_activity hχ.1 hI hχ.2.1 hp0 hρ0 hρlt
  have hn := mixed_probe_eq_of_nonzero_specialization hχl hθl hm hm' hχ.1 hθ.1 hχ.2.1
    hph hph' hκ hp.symm hP.symm hα htwo
  have hE := (mixed_factor_eq_of_nonzero_specialization hχl hθl hm hm' hχ.1 hθ.1
    hph hph' hκ hp.symm hP.symm).2.1
  exact ⟨hE, hn⟩

/-- Equal mixed readout parents with a discrete source outer have Schur-equal
actual row-domino probes, including when the source interior is empty. -/
theorem mixed_discrete_row_probe_eq {χ θ : Chart}
    (hχ : χ.IsProperReadoutLegal) (hθ : θ.IsProperReadoutLegal)
    (hm : χ.ω.case.IsMixed) (hI : DiscreteInterior χ.D)
    (hP : cellSchur θ.parent = cellSchur χ.parent) (hp : θ.period = χ.period) :
    cellSchur (χ.ω.compose probeRow) = cellSchur (θ.ω.compose probeRow) ∧
      (χ.ω.compose probeRow).card = (θ.ω.compose probeRow).card := by
  have hn := (mixed_discrete_inner_and_normalized_row hχ hθ hm hI hP hp).2
  have hlow := (readout_probe_factors_low hθ.2.2.2).1
  have hpt := congrArg Int.toNat hp
  change θ.ω.period.toNat = χ.ω.period.toNat at hpt
  rw [hpt] at hlow
  exact probe_schur_eq_of_normalized hχ.2.2.2 hθ.2.2.2 probeRow_connected probeRow_connected
    hlow (normalizers_ne_zero hθ.2.2.2).1 hn

/-- The vertical domino's Schur function is the second elementary function. -/
theorem probeColumn_schur :
    cellSchur probeColumn = hPos 1 ^ 2 - hPos 2 := by
  rw [probeColumn, probeRow, cellSchur_antitranspose]
  change schurInvolution (cellSchur (rowCells 0 ((2 : ℕ) : ℤ))) = _
  rw [cellSchur_rowCells, hh_natCast, schurInvolution_hPos, elem_two, hPos_one, hPos_two]

/-- The complementary selector is the actual normalized column-domino
composition, with its mixed sign retained in the full normalizer. -/
theorem compositionMap_column_selector {η : MarkedInner} (hη : η.IsLegal) :
    fullNormalizer η probeColumn * cellSchur (η.compose probeColumn) =
      cellSchur η.E ^ 2 - normalizerRow η * cellSchur (η.compose probeRow) := by
  have he := compositionMap_cellSchur hη probeColumn_connected
  rw [probeColumn_schur, map_sub, map_pow, compositionMap_h_one,
    compositionMap_hPos η (by norm_num : 1 ≤ 2)] at he
  simpa [probeRow] using he.symm

/-- The full normalizer of the column probe is its column normalizer up to
the explicit sign of the marked composition. -/
theorem column_probe_fullNormalizer (η : MarkedInner) :
    fullNormalizer η probeColumn = (-1 : Lambda) ^ signExponent η probeColumn *
      normalizerColumn η := by
  obtain ⟨hc, hr, hcol, hs⟩ := probeColumn_dimensions
  simp [fullNormalizer, normalizationFactor, hc, hr, hcol, hs]

/-- The actual normalized column selector is forced by the common inner and
normalized row selectors. -/
theorem mixed_discrete_normalized_column {χ θ : Chart}
    (hχ : χ.IsProperReadoutLegal) (hθ : θ.IsProperReadoutLegal)
    (hm : χ.ω.case.IsMixed) (hI : DiscreteInterior χ.D)
    (hP : cellSchur θ.parent = cellSchur χ.parent) (hp : θ.period = χ.period) :
    fullNormalizer χ.ω probeColumn * cellSchur (χ.ω.compose probeColumn) =
      fullNormalizer θ.ω probeColumn * cellSchur (θ.ω.compose probeColumn) := by
  have hm' := (equal_parent_mixed_iff hχ hθ hP hp).mp hm
  have hχl := readoutLegal_isLegal_of_mixed hχ.2.2.2 hm
  have hθl := readoutLegal_isLegal_of_mixed hθ.2.2.2 hm'
  obtain ⟨hE, hrow⟩ := mixed_discrete_inner_and_normalized_row hχ hθ hm hI hP hp
  rw [compositionMap_column_selector hχl, compositionMap_column_selector hθl, hE, hrow]

/-- Equal mixed readout parents with a discrete source have Schur-equal actual
column-domino probes, with no nonempty-interior hypothesis. -/
theorem mixed_discrete_column_probe_eq {χ θ : Chart}
    (hχ : χ.IsProperReadoutLegal) (hθ : θ.IsProperReadoutLegal)
    (hm : χ.ω.case.IsMixed) (hI : DiscreteInterior χ.D)
    (hP : cellSchur θ.parent = cellSchur χ.parent) (hp : θ.period = χ.period) :
    cellSchur (χ.ω.compose probeColumn) = cellSchur (θ.ω.compose probeColumn) ∧
      (χ.ω.compose probeColumn).card = (θ.ω.compose probeColumn).card := by
  have hm' := (equal_parent_mixed_iff hχ hθ hP hp).mp hm
  have hθl := readoutLegal_isLegal_of_mixed hθ.2.2.2 hm'
  have hn := mixed_discrete_normalized_column hχ hθ hm hI hP hp
  have hlow := (readout_probe_factors_low hθ.2.2.2).2
  have hpt := congrArg Int.toNat hp
  change θ.ω.period.toNat = χ.ω.period.toNat at hpt
  rw [hpt] at hlow
  have hN : fullNormalizer θ.ω probeColumn ∈
      supported ℚ {k : ℕ+ | (k : ℕ) < χ.ω.period.toNat} := by
    rw [column_probe_fullNormalizer]
    exact Subalgebra.mul_mem _
      (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _) hlow
  exact probe_schur_eq_of_normalized hχ.2.2.2 hθ.2.2.2 probeColumn_connected probeColumn_connected
    hN (fullNormalizer_ne_zero hθl probeColumn) hn

/-- If a connected probe has at least one fewer cell and no more rows,
columns, or content span than the source outer, its composite saves a pitch. -/
theorem probe_area_bound_of_dimensions {η : MarkedInner} (hη : η.IsReadoutLegal)
    {D X : Diagram} (hD : IsConnectedSkew D) (hX : IsConnectedSkew X)
    (hcard : X.card + 1 ≤ D.card) (hrows : numRows X ≤ numRows D)
    (hcols : numCols X ≤ numCols D) (hspan : span X ≤ span D) :
    (η.compose X).card + η.period.toNat ≤ (η.compose D).card := by
  rw [readout_compose_area hη hD, readout_compose_area hη hX]
  have h1 := Nat.mul_le_mul_left η.period.toNat hcard
  rw [Nat.mul_add, mul_one] at h1
  have h2 := Nat.mul_le_mul_left η.W.card hrows
  have h3 := Nat.mul_le_mul_left (hatMarkFin η).card hcols
  have h4 := Nat.mul_le_mul_left (hatMiddleFin η).card hspan
  omega

/-- A connected outer of at least three cells admits one of the two domino
probes with no larger row count, column count, or span. -/
theorem exists_smaller_domino_dimensions {D : Diagram}
    (hD : IsConnectedSkew D) (harea : 2 < D.card) :
    (probeRow.card + 1 ≤ D.card ∧ numRows probeRow ≤ numRows D ∧
      numCols probeRow ≤ numCols D ∧ span probeRow ≤ span D) ∨
    (probeColumn.card + 1 ≤ D.card ∧ numRows probeColumn ≤ numRows D ∧
      numCols probeColumn ≤ numCols D ∧ span probeColumn ≤ span D) := by
  have hr : 0 < numRows D := by
    have h := (cellProfile_spec hD).1
    omega
  have hc : 0 < numCols D := by
    have h := (cellProfile_spec (isConnectedSkew_transpose hD)).1
    change (cellProfile (transpose D)).1 + 1 = numCols D at h
    omega
  have hs : 2 ≤ span D := SkewGluing.two_le_span_of_two_le_card hD (by omega)
  have hdim := span_add_one_eq_numRows_add_numCols hD
  obtain ⟨hrowcard, hrowr, hrowc, hrows⟩ := probeRow_dimensions
  obtain ⟨hcolcard, hcolr, hcolc, hcols⟩ := probeColumn_dimensions
  by_cases hcolsD : 2 ≤ numCols D
  · left
    rw [hrowcard, hrowr, hrowc, hrows]
    omega
  · right
    rw [hcolcard, hcolr, hcolc, hcols]
    omega

/-- A discrete mixed source outer with more than two cells has a pair of
Schur-equal proper domino probes saving at least one pitch of area. -/
theorem mixed_discrete_domino_probe_pair {χ θ : Chart}
    (hχ : χ.IsProperReadoutLegal) (hθ : θ.IsProperReadoutLegal)
    (hm : χ.ω.case.IsMixed) (hI : DiscreteInterior χ.D) (harea : 2 < χ.D.card)
    (hP : cellSchur θ.parent = cellSchur χ.parent) (hp : θ.period = χ.period) :
    ProbePair χ θ probeRow probeRow ∨ ProbePair χ θ probeColumn probeColumn := by
  rcases exists_smaller_domino_dimensions hχ.1 harea with hr | hc
  · left
    obtain ⟨heq, hcard⟩ := mixed_discrete_row_probe_eq hχ hθ hm hI hP hp
    refine ⟨proper_probe hχ.2.2.2 hχ.2.2.1 probeRow_connected (by
      rw [probeRow_dimensions.1]), proper_probe hθ.2.2.2 hθ.2.2.1 probeRow_connected (by
      rw [probeRow_dimensions.1]), heq, hcard, ?_⟩
    exact probe_area_bound_of_dimensions hχ.2.2.2 hχ.1 probeRow_connected hr.1 hr.2.1
      hr.2.2.1 hr.2.2.2
  · right
    obtain ⟨heq, hcard⟩ := mixed_discrete_column_probe_eq hχ hθ hm hI hP hp
    refine ⟨proper_probe hχ.2.2.2 hχ.2.2.1 probeColumn_connected (by
      rw [probeColumn_dimensions.1]), proper_probe hθ.2.2.2 hθ.2.2.1 probeColumn_connected (by
      rw [probeColumn_dimensions.1]), heq, hcard, ?_⟩
    exact probe_area_bound_of_dimensions hχ.2.2.2 hχ.1 probeColumn_connected hc.1 hc.2.1
      hc.2.2.1 hc.2.2.2

/-- The orientation selected by an ordinary mark is always a connected domino. -/
theorem ordinaryProbeTwo_connected_card (η : MarkedInner) :
    IsConnectedSkew (ordinaryProbeTwo η) ∧ (ordinaryProbeTwo η).card = 2 := by
  unfold ordinaryProbeTwo
  split_ifs
  · exact ⟨probeColumn_connected, probeColumn_dimensions.1⟩
  · exact ⟨probeRow_connected, probeRow_dimensions.1⟩

/-- In the Hall-mode-two-active ordinary case, the orientation-adjusted
actual domino probes have equal Schur functions and areas.  No condition on
the interior of the source outer is needed. -/
theorem ordinary_active_domino_probe_eq {χ θ : Chart}
    (hχ : χ.IsProperOrdinary) (hθ : θ.IsProperReadoutLegal)
    (hP : cellSchur θ.parent = cellSchur χ.parent) (hp : θ.period = χ.period)
    (hactive : pDeriv (2 : ℕ+) (cellSchur χ.D) ≠ 0) :
    cellSchur (χ.ω.compose (ordinaryProbeTwo χ.ω)) =
        cellSchur (θ.ω.compose (ordinaryProbeTwo θ.ω)) ∧
      (χ.ω.compose (ordinaryProbeTwo χ.ω)).card =
        (θ.ω.compose (ordinaryProbeTwo θ.ω)).card := by
  have hθo := ordinary_of_equal_parent_at_period hχ hθ hP hp
  have hmode : ModeTwoActive χ :=
    (probe_mode_active_iff hχ (k := 2) (by change 2 ≤ _; exact hχ.1.2.1)).mpr hactive
  obtain ⟨d, hw, hq⟩ := hmode
  have hd : Finsupp.weight degWeight (Finsupp.single (2 : ℕ+) 1 + d) = χ.D.card := by
    rw [probe_weight_single_add, probe_pnat_val_two]
    omega
  have hpt := congrArg Int.toNat hp
  obtain ⟨hd', hq'⟩ := probe_q_share hχ hθo hP.symm hpt.symm hd
  rw [probe_weight_single_add, probe_pnat_val_two] at hd'
  have h1 := ordinary_probe_two hχ hw hq
  have h2 := ordinary_probe_two hθo (d := d) (by omega) (hq' ▸ hq)
  rw [hP, hpt] at h2
  have he := IsFractionRing.injective Lambda ReadoutField (h1.symm.trans h2)
  have hχX := ordinaryProbeTwo_connected_card χ.ω
  have hθX := ordinaryProbeTwo_connected_card θ.ω
  have hlow := readout_probe_factors_low hθ.2.2.2
  have hn := normalizers_ne_zero hθ.2.2.2
  change θ.ω.period.toNat = χ.ω.period.toNat at hpt
  rw [hpt] at hlow
  apply probe_schur_eq_of_normalized hχ.1.2.2.2 hθ.2.2.2 hχX.1 hθX.1
    (L := ordinaryProbeTwoFactor χ.ω) (L' := ordinaryProbeTwoFactor θ.ω)
  · unfold ordinaryProbeTwoFactor
    split_ifs
    · exact hlow.2
    · exact hlow.1
  · unfold ordinaryProbeTwoFactor
    split_ifs
    · exact hn.2.1
    · exact hn.1
  · exact he

/-- The complementary domino in the ordinary readout convention. -/
def ordinaryProbeOther (η : MarkedInner) : Diagram :=
  if η.case = .b then probeRow else probeColumn

/-- The actual normalizer of the complementary ordinary selector. -/
noncomputable def ordinaryProbeOtherFactor (η : MarkedInner) : Lambda :=
  if η.case = .b then normalizerRow η else fullNormalizer η probeColumn

/-- The complementary ordinary selector is the appropriate actual domino
composition, including the interchange of the two orientations. -/
theorem ordinary_other_selector {η : MarkedInner} (hη : η.IsLegal) (ho : η.IsOrdinary) :
    readoutMap η (hPos 1 ^ 2 - hPos 2) =
      ordinaryProbeOtherFactor η * cellSchur (η.compose (ordinaryProbeOther η)) := by
  by_cases hb : η.case = .b
  · rw [map_sub, map_pow, probe_readoutMap_hPos_one, probe_readoutMap_hPos_two_b hη hb]
    simp only [ordinaryProbeOtherFactor, ordinaryProbeOther, hb, ite_true]
    change cellSchur η.E ^ 2 - fullNormalizer η probeColumn * cellSchur (η.compose probeColumn) =
      normalizerRow η * cellSchur (η.compose probeRow)
    rw [compositionMap_column_selector hη]
    ring
  · have ha : η.case = .a := by
      unfold MarkedInner.IsOrdinary at ho
      cases hc : η.case <;> simp_all [AttachCase.IsMixed]
    rw [map_sub, map_pow, probe_readoutMap_hPos_one, probe_readoutMap_hPos_two_a ha]
    simp only [ordinaryProbeOtherFactor, ordinaryProbeOther, hb, ite_false]
    exact (compositionMap_column_selector hη).symm

/-- The complementary ordinary probe is a connected domino. -/
theorem ordinaryProbeOther_connected_card (η : MarkedInner) :
    IsConnectedSkew (ordinaryProbeOther η) ∧ (ordinaryProbeOther η).card = 2 := by
  unfold ordinaryProbeOther
  split_ifs
  · exact ⟨probeRow_connected, probeRow_dimensions.1⟩
  · exact ⟨probeColumn_connected, probeColumn_dimensions.1⟩

private theorem ordinary_other_domino_eq_of_readout_two {χ θ : Chart}
    (hχ : χ.IsProperOrdinary) (hθ : θ.IsProperReadoutLegal)
    (hχl : χ.ω.IsLegal) (hθl : θ.ω.IsLegal)
    (hP : cellSchur θ.parent = cellSchur χ.parent) (hp : θ.period = χ.period)
    (h2 : readoutMap χ.ω (hPos 2) = readoutMap θ.ω (hPos 2)) :
    cellSchur (χ.ω.compose (ordinaryProbeOther χ.ω)) =
        cellSchur (θ.ω.compose (ordinaryProbeOther θ.ω)) ∧
      (χ.ω.compose (ordinaryProbeOther χ.ω)).card =
        (θ.ω.compose (ordinaryProbeOther θ.ω)).card := by
  have hθo := ordinary_of_equal_parent_at_period hχ hθ hP hp
  have hpt := congrArg Int.toNat hp
  have hE := (ordinary_inner_eq_at_period hχ hθ hP hp).symm
  have hother : readoutMap χ.ω (hPos 1 ^ 2 - hPos 2) =
      readoutMap θ.ω (hPos 1 ^ 2 - hPos 2) := by
    simp only [map_sub, map_pow, probe_readoutMap_hPos_one, hE, h2]
  rw [ordinary_other_selector hχl hχ.2, ordinary_other_selector hθl hθo.2] at hother
  have hχX := ordinaryProbeOther_connected_card χ.ω
  have hθX := ordinaryProbeOther_connected_card θ.ω
  have hlow := readout_probe_factors_low hθ.2.2.2
  have hn := normalizers_ne_zero hθ.2.2.2
  change θ.ω.period.toNat = χ.ω.period.toNat at hpt
  rw [hpt] at hlow
  have hfac : ordinaryProbeOtherFactor θ.ω ∈
      supported ℚ {k : ℕ+ | (k : ℕ) < χ.ω.period.toNat} := by
    unfold ordinaryProbeOtherFactor
    split_ifs
    · exact hlow.1
    · rw [column_probe_fullNormalizer]
      exact Subalgebra.mul_mem _
        (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _) hlow.2
  have hfacne : ordinaryProbeOtherFactor θ.ω ≠ 0 := by
    unfold ordinaryProbeOtherFactor
    split_ifs
    · exact hn.1
    · exact fullNormalizer_ne_zero hθl probeColumn
  exact probe_schur_eq_of_normalized hχ.1.2.2.2 hθ.2.2.2 hχX.1 hθX.1 hfac hfacne hother

/-- If Hall mode two is active, the complementary ordinary domino probes have equal functions
and areas, without a discreteness assumption. -/
theorem ordinary_active_other_domino_probe_eq {χ θ : Chart}
    (hχ : χ.IsProperOrdinary) (hθ : θ.IsProperReadoutLegal)
    (hχl : χ.ω.IsLegal) (hθl : θ.ω.IsLegal)
    (hP : cellSchur θ.parent = cellSchur χ.parent) (hp : θ.period = χ.period)
    (hactive : pDeriv (2 : ℕ+) (cellSchur χ.D) ≠ 0) :
    cellSchur (χ.ω.compose (ordinaryProbeOther χ.ω)) =
        cellSchur (θ.ω.compose (ordinaryProbeOther θ.ω)) ∧
      (χ.ω.compose (ordinaryProbeOther χ.ω)).card =
        (θ.ω.compose (ordinaryProbeOther θ.ω)).card := by
  have hθo := ordinary_of_equal_parent_at_period hχ hθ hP hp
  have hmode : ModeTwoActive χ :=
    (probe_mode_active_iff hχ (k := 2) (by change 2 ≤ _; exact hχ.1.2.1)).mpr hactive
  obtain ⟨d, hw, hq⟩ := hmode
  exact ordinary_other_domino_eq_of_readout_two hχ hθ hχl hθl hP hp
    (probe_J2_share hχ hθo hχl hθl hP.symm (congrArg Int.toNat hp.symm) hw hq)

private theorem ordinary_domino_probe_pair_of_eq {χ θ : Chart}
    (hχ : χ.IsProperOrdinary) (hθ : θ.IsProperReadoutLegal) (harea : 2 < χ.D.card)
    (hmain : cellSchur (χ.ω.compose (ordinaryProbeTwo χ.ω)) =
        cellSchur (θ.ω.compose (ordinaryProbeTwo θ.ω)) ∧
      (χ.ω.compose (ordinaryProbeTwo χ.ω)).card =
        (θ.ω.compose (ordinaryProbeTwo θ.ω)).card)
    (hother : cellSchur (χ.ω.compose (ordinaryProbeOther χ.ω)) =
        cellSchur (θ.ω.compose (ordinaryProbeOther θ.ω)) ∧
      (χ.ω.compose (ordinaryProbeOther χ.ω)).card =
        (θ.ω.compose (ordinaryProbeOther θ.ω)).card) :
    ProbePair χ θ (ordinaryProbeTwo χ.ω) (ordinaryProbeTwo θ.ω) ∨
      ProbePair χ θ (ordinaryProbeOther χ.ω) (ordinaryProbeOther θ.ω) := by
  have hχmain := ordinaryProbeTwo_connected_card χ.ω
  have hθmain := ordinaryProbeTwo_connected_card θ.ω
  have hχother := ordinaryProbeOther_connected_card χ.ω
  have hθother := ordinaryProbeOther_connected_card θ.ω
  have mkMain
      (hd : (ordinaryProbeTwo χ.ω).card + 1 ≤ χ.D.card ∧
        numRows (ordinaryProbeTwo χ.ω) ≤ numRows χ.D ∧
        numCols (ordinaryProbeTwo χ.ω) ≤ numCols χ.D ∧
        span (ordinaryProbeTwo χ.ω) ≤ span χ.D) :
      ProbePair χ θ (ordinaryProbeTwo χ.ω) (ordinaryProbeTwo θ.ω) := by
    refine ⟨proper_probe hχ.1.2.2.2 hχ.1.2.2.1 hχmain.1 (by rw [hχmain.2]),
      proper_probe hθ.2.2.2 hθ.2.2.1 hθmain.1 (by rw [hθmain.2]), hmain.1, hmain.2, ?_⟩
    exact probe_area_bound_of_dimensions hχ.1.2.2.2 hχ.1.1 hχmain.1 hd.1 hd.2.1
      hd.2.2.1 hd.2.2.2
  have mkOther
      (hd : (ordinaryProbeOther χ.ω).card + 1 ≤ χ.D.card ∧
        numRows (ordinaryProbeOther χ.ω) ≤ numRows χ.D ∧
        numCols (ordinaryProbeOther χ.ω) ≤ numCols χ.D ∧
        span (ordinaryProbeOther χ.ω) ≤ span χ.D) :
      ProbePair χ θ (ordinaryProbeOther χ.ω) (ordinaryProbeOther θ.ω) := by
    refine ⟨proper_probe hχ.1.2.2.2 hχ.1.2.2.1 hχother.1 (by rw [hχother.2]),
      proper_probe hθ.2.2.2 hθ.2.2.1 hθother.1 (by rw [hθother.2]), hother.1, hother.2, ?_⟩
    exact probe_area_bound_of_dimensions hχ.1.2.2.2 hχ.1.1 hχother.1 hd.1 hd.2.1
      hd.2.2.1 hd.2.2.2
  rcases exists_smaller_domino_dimensions hχ.1.1 harea with hrow | hcol
  · by_cases hb : χ.ω.case = .b
    · right
      apply mkOther
      simpa [ordinaryProbeOther, hb] using hrow
    · left
      apply mkMain
      simpa [ordinaryProbeTwo, hb] using hrow
  · by_cases hb : χ.ω.case = .b
    · left
      apply mkMain
      simpa [ordinaryProbeTwo, hb] using hcol
    · right
      apply mkOther
      simpa [ordinaryProbeOther, hb] using hcol

/-- In the Hall-mode-two-active case with legal ordinary marks, one of the two
orientation-adjusted domino pairs saves at least one pitch. -/
theorem ordinary_active_domino_probe_pair {χ θ : Chart}
    (hχ : χ.IsProperOrdinary) (hθ : θ.IsProperReadoutLegal)
    (hχl : χ.ω.IsLegal) (hθl : θ.ω.IsLegal)
    (hP : cellSchur θ.parent = cellSchur χ.parent) (hp : θ.period = χ.period)
    (hactive : pDeriv (2 : ℕ+) (cellSchur χ.D) ≠ 0) (harea : 2 < χ.D.card) :
    ProbePair χ θ (ordinaryProbeTwo χ.ω) (ordinaryProbeTwo θ.ω) ∨
      ProbePair χ θ (ordinaryProbeOther χ.ω) (ordinaryProbeOther θ.ω) :=
  ordinary_domino_probe_pair_of_eq hχ hθ harea (ordinary_active_domino_probe_eq hχ hθ hP hp hactive)
    (ordinary_active_other_domino_probe_eq hχ hθ hχl hθl hP hp hactive)

/-- The adjusted ordinary outer has both weighted activity signals, including
when the actual discrete interior is empty. -/
theorem ordinary_discrete_adjusted_activity {χ : Chart}
    (hχ : χ.IsProperOrdinary) (hχl : χ.ω.IsLegal) (hI : DiscreteInterior χ.D) :
    powerSumSpecialize (1 / (χ.ω.period : ℚ)) (adjustedOuter χ) ≠ 0 ∧
      ∃ u v : ℚ, u ≠ 0 ∧
        (mixedOp (χ.ω.period : ℚ) 1 1)^[χ.D.card - 2] (adjustedOuter χ) =
          C u * hPos 2 + C v * hPos 1 ^ 2 := by
  have hspan := SkewGluing.two_le_span_of_two_le_card hχl.1.1 hχ.1.2.2.1
  have hw := hχl.2.2.1.2
  have he := hχl.1.span_eq
  have hpZ : (2 : ℤ) ≤ χ.ω.period := by omega
  have hp : (0 : ℚ) < (χ.ω.period : ℚ) := by exact_mod_cast (show 0 < χ.ω.period by omega)
  have hp1 : (1 : ℚ) < (χ.ω.period : ℚ) := by exact_mod_cast (show (1 : ℤ) < χ.ω.period by omega)
  by_cases hb : χ.ω.case = .b
  · have hD := isConnectedSkew_transpose hχ.1.1
    have hIt := (discreteInterior_transpose χ.D).mpr hI
    have hcard : (transpose χ.D).card = χ.D.card := Finset.card_image_of_injective _
      (fun _ _ hh => by simpa only [Prod.swap_swap] using congrArg Prod.swap hh)
    have hact := discrete_weighted_selector_activity hD hIt (hcard.symm ▸ hχ.1.2.1)
      hp (by norm_num : (0 : ℚ) < 1) hp1
    have hQ : adjustedOuter χ = cellSchur (transpose χ.D) := by
      simp only [adjustedOuter, hb, ite_true, cellSchur_transpose]
    rw [hQ]
    simpa only [hcard] using hact
  · have hact := discrete_weighted_selector_activity hχ.1.1 hI hχ.1.2.1
      hp (by norm_num : (0 : ℚ) < 1) hp1
    simpa only [adjustedOuter, hb, ite_false] using hact

/-- Equal ordinary parents at the same period have the same adjusted outer,
inner multiplier, and ordinary weighted offset. -/
theorem ordinary_common_weighted_data {χ θ : Chart}
    (hχ : χ.IsProperOrdinary) (hθ : θ.IsProperReadoutLegal)
    (hχl : χ.ω.IsLegal) (hθl : θ.ω.IsLegal)
    (hP : cellSchur θ.parent = cellSchur χ.parent) (hp : θ.period = χ.period) :
    adjustedOuter χ = adjustedOuter θ ∧ xi χ.ω = xi θ.ω ∧
      readoutOffset χ.ω = readoutOffset θ.ω := by
  have hθo := ordinary_of_equal_parent_at_period hχ hθ hP hp
  have hpt := congrArg Int.toNat hp
  have hQ : adjustedOuter χ = adjustedOuter θ := by
    rw [← factor_recovery_outer_primitive hχ, ← factor_recovery_outer_primitive hθo, hP, hpt]
  have hE : cellSchur θ.ω.E = cellSchur χ.ω.E := ordinary_inner_eq_at_period hχ hθ hP hp
  have hxi : xi χ.ω = xi θ.ω := by
    unfold xi
    change θ.ω.period.toNat = χ.ω.period.toNat at hpt
    rw [hpt, hE]
  have hχw := (wDeriv_period_inner_ordinary hχl hχ.2).1
  have hθw := (wDeriv_period_inner_ordinary hθl hθo.2).1
  change θ.ω.period.toNat = χ.ω.period.toNat at hpt
  rw [hpt, hE, ← hxi] at hθw
  have hC : (C ((readoutOffset χ.ω : ℤ) : ℚ) : Lambda) =
      C ((readoutOffset θ.ω : ℤ) : ℚ) :=
    mul_right_cancel₀ (xi_ne_zero hχ.1.2.2.2 hχ.2) (hχw.symm.trans hθw)
  have hR : ((readoutOffset χ.ω : ℤ) : ℚ) = ((readoutOffset θ.ω : ℤ) : ℚ) :=
    (MvPolynomial.C_injective ℕ+ ℚ) hC
  exact ⟨hQ, hxi, by exact_mod_cast hR⟩

/-- Adding the compensating Hall direction gives ordinary covariance with
unit offset on the readout outer. -/
theorem ordinary_unit_offset_covariance {η : MarkedInner}
    (hη : η.IsLegal) (ho : η.IsOrdinary) {k : ℕ} (hk : 1 ≤ k) (f : Lambda) :
    mixedOp 1 (1 - ((readoutOffset η : ℤ) : ℚ)) (k * η.period.toNat) (readoutMap η f) =
      xi η ^ k * readoutMap η (mixedOp (η.period : ℚ) 1 k f) := by
  rw [mixedOp_apply, mixedOp_apply, readout_weighted_covariance hη ho hk,
    readout_hall_covariance hη ho hk, map_add, map_mul, map_mul]
  rw [probe_readoutMap_C, probe_readoutMap_C]
  simp only [map_one, one_mul, map_sub]
  rw [mixedOp_apply, map_add, map_mul, map_mul, probe_readoutMap_C, probe_readoutMap_C]
  ring

/-- The ordinary multiplier is killed by every positive weighted derivative at
the period. -/
theorem ordinary_xi_vKilled {η : MarkedInner} (hη : η.IsLegal) (ho : η.IsOrdinary) :
    VKilled η.period.toNat (xi η) := by
  obtain ⟨hA, hB, hC⟩ := vKilled_normalizers hη
  have hs : VKilled η.period.toNat ((edgeSign η 1 : ℤ) : Lambda) := by
    intro a ha
    simp
  rw [xi_factor_normalizers hη.readoutLegal ho]
  exact ((hs.mul hA).mul hB).mul hC

/-- The compensated ordinary direction kills the actual low multiplier and
the full normalization factor. -/
theorem ordinary_unit_offset_kills {η : MarkedInner} (hη : η.IsLegal) (ho : η.IsOrdinary)
    (D : Diagram) :
    let T := mixedOp 1 (1 - ((readoutOffset η : ℤ) : ℚ)) η.period.toNat
    T (xi η) = 0 ∧ T (fullNormalizer η D) = 0 := by
  have hVxi := ordinary_xi_vKilled hη ho 1 (by decide)
  have hHxi := xi_killed hη.readoutLegal ho (m := 1) (by decide)
  have hVN := vKilled_fullNormalizer hη D 1 (by decide)
  have hHN : pDeriv η.period.toNat (fullNormalizer η D) = 0 := by
    have hk : pDeriv η.period.toNat (normalizationFactor η D) = 0 := by
      simpa using normalization_killed hη.readoutLegal D (m := 1) (by decide)
    unfold fullNormalizer
    rw [Derivation.leibniz, hk]
    simp
  simp only [one_mul] at hVxi hHxi hVN hHN
  constructor <;> rw [mixedOp_apply]
  · rw [hVxi, hHxi]
    simp
  · rw [hVN, hHN]
    simp

/-- Iterating the compensated derivation retains the actual low normalization and powers of
the inner multiplier. -/
theorem ordinary_unit_offset_iterate {χ : Chart} (hχ : χ.IsProperOrdinary) (hl : χ.ω.IsLegal)
    (n : ℕ) :
    let η := χ.ω
    let T := mixedOp 1 (1 - ((readoutOffset η : ℤ) : ℚ)) η.period.toNat
    fullNormalizer η χ.D * T^[n] (cellSchur χ.parent) =
      xi η ^ n * readoutMap η ((mixedOp (η.period : ℚ) 1 1)^[n] (adjustedOuter χ)) := by
  let η := χ.ω
  let T := mixedOp 1 (1 - ((readoutOffset η : ℤ) : ℚ)) η.period.toNat
  let B := mixedOp (η.period : ℚ) 1 1
  obtain ⟨hξ, hN⟩ := ordinary_unit_offset_kills hl hχ.2 χ.D
  change T (xi η) = 0 at hξ
  change T (fullNormalizer η χ.D) = 0 at hN
  have hp (j : ℕ) : T (xi η ^ j) = 0 := by
    rw [Derivation.leibniz_pow, hξ, smul_zero, nsmul_zero]
  change fullNormalizer η χ.D * T^[n] (cellSchur χ.parent) =
    xi η ^ n * readoutMap η (B^[n] (adjustedOuter χ))
  induction n with
  | zero =>
    have hs : signExponent η χ.D = 0 := signExponent_ordinary hχ.2 χ.D
    simpa only [Function.iterate_zero_apply, pow_zero, one_mul, fullNormalizer, hs] using
      (probe_readout_parent hχ hl).symm
  | succ n ih =>
    have he := congrArg T ih
    simp only [Derivation.leibniz, hN, hp n, smul_eq_mul, mul_zero, add_zero] at he
    have hc (Q : Lambda) : T (readoutMap η Q) = xi η * readoutMap η (B Q) := by
      simpa only [one_mul, pow_one] using
        ordinary_unit_offset_covariance hl hχ.2 (k := 1) (by decide) Q
    rw [hc, ← mul_assoc, ← pow_succ] at he
    simpa only [Function.iterate_succ_apply'] using he

/-- The two legal ordinary charts have the same normalized weight-two selector.
Ordinary weighted activity suffices even when the Hall mode-two derivative vanishes. -/
theorem ordinary_discrete_readout_two {χ θ : Chart}
    (hχ : χ.IsProperOrdinary) (hθ : θ.IsProperReadoutLegal)
    (hχl : χ.ω.IsLegal) (hθl : θ.ω.IsLegal) (hI : DiscreteInterior χ.D)
    (hP : cellSchur θ.parent = cellSchur χ.parent) (hp : θ.period = χ.period) :
    readoutMap χ.ω (hPos 2) = readoutMap θ.ω (hPos 2) := by
  let q := (χ.ω.period : ℚ)
  let d := χ.D.card
  let T := mixedOp 1 (1 - ((readoutOffset χ.ω : ℤ) : ℚ)) χ.ω.period.toNat
  let Q := adjustedOuter χ
  let P := cellSchur χ.parent
  let A := xi χ.ω
  let S := q ^ d * (d.factorial : ℚ) * powerSumSpecialize (1 / q) Q
  have hθo := ordinary_of_equal_parent_at_period hχ hθ hP hp
  obtain ⟨hQ, hξ, hρ⟩ := ordinary_common_weighted_data hχ hθ hχl hθl hP hp
  have hp' : θ.ω.period = χ.ω.period := hp
  obtain ⟨hact, u, v, hu, htwo⟩ := ordinary_discrete_adjusted_activity hχ hχl hI
  have hq : q ≠ 0 := by
    dsimp only [q]
    exact_mod_cast hχl.period_pos.ne'
  have hA : A ≠ 0 := xi_ne_zero hχ.1.2.2.2 hχ.2
  have hS : S ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq)
    (by exact_mod_cast Nat.factorial_ne_zero d)) hact
  have ht : (mixedOp q 1 1)^[d] Q = C S := by
    rw [mixedOp_iterate_terminal hq (adjustedOuter_homogeneous hχ)]
    congr 1
    dsimp only [S]
    ring
  have leq (n : ℕ) : fullNormalizer χ.ω χ.D * T^[n] P =
      A ^ n * readoutMap χ.ω ((mixedOp q 1 1)^[n] Q) := ordinary_unit_offset_iterate hχ hχl n
  have req (n : ℕ) : fullNormalizer θ.ω θ.D * T^[n] P =
      A ^ n * readoutMap θ.ω ((mixedOp q 1 1)^[n] Q) := by
    have h := ordinary_unit_offset_iterate hθo hθl n
    dsimp only [] at h
    rw [hp', ← hQ, ← hξ, ← hρ, hP] at h
    exact h
  have heL := leq d
  have heR := req d
  rw [ht, probe_readoutMap_C] at heL heR
  have hT : T^[d] P ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at heL
    exact (mul_ne_zero (pow_ne_zero _ hA) (C_ne_zero.mpr hS)) heL.symm
  have hN := mul_right_cancel₀ hT (heL.trans heR.symm)
  have he := (leq (d - 2)).symm.trans ((congrArg (· * T^[d - 2] P) hN).trans (req (d - 2)))
  have hm := mul_left_cancel₀ (pow_ne_zero (d - 2) hA) he
  have hE := (ordinary_inner_eq_at_period hχ hθ hP hp).symm
  change (mixedOp q 1 1)^[d - 2] Q = _ at htwo
  rw [htwo] at hm
  simp only [map_add, map_mul, map_pow, probe_readoutMap_C, probe_readoutMap_hPos_one, hE] at hm
  exact mul_left_cancel₀ (C_ne_zero.mpr hu) (add_right_cancel hm)

private theorem ordinary_main_selector {η : MarkedInner} (hη : η.IsLegal) (ho : η.IsOrdinary) :
    readoutMap η (hPos 2) =
      ordinaryProbeTwoFactor η * cellSchur (η.compose (ordinaryProbeTwo η)) := by
  by_cases hb : η.case = .b
  · rw [probe_readoutMap_hPos_two_b hη hb]
    simp only [ordinaryProbeTwoFactor, ordinaryProbeTwo, hb, ite_true]
    change fullNormalizer η probeColumn * cellSchur (η.compose probeColumn) = _
    rw [column_probe_fullNormalizer, signExponent_ordinary ho, pow_zero, one_mul]
  · have ha : η.case = .a := by
      unfold MarkedInner.IsOrdinary at ho
      cases hc : η.case <;> simp_all [AttachCase.IsMixed]
    rw [probe_readoutMap_hPos_two_a ha]
    simp only [ordinaryProbeTwoFactor, ordinaryProbeTwo, hb, ite_false]
    rfl

private theorem ordinary_main_domino_eq_of_readout_two {χ θ : Chart}
    (hχ : χ.IsProperOrdinary) (hθ : θ.IsProperOrdinary)
    (hχl : χ.ω.IsLegal) (hθl : θ.ω.IsLegal) (hp : θ.period = χ.period)
    (h2 : readoutMap χ.ω (hPos 2) = readoutMap θ.ω (hPos 2)) :
    cellSchur (χ.ω.compose (ordinaryProbeTwo χ.ω)) =
        cellSchur (θ.ω.compose (ordinaryProbeTwo θ.ω)) ∧
      (χ.ω.compose (ordinaryProbeTwo χ.ω)).card =
        (θ.ω.compose (ordinaryProbeTwo θ.ω)).card := by
  rw [ordinary_main_selector hχl hχ.2, ordinary_main_selector hθl hθ.2] at h2
  have hp' : θ.ω.period.toNat = χ.ω.period.toNat := congrArg Int.toNat hp
  have hlow := readout_probe_factors_low hθ.1.2.2.2
  have hn := normalizers_ne_zero hθ.1.2.2.2
  rw [hp'] at hlow
  refine probe_schur_eq_of_normalized hχ.1.2.2.2 hθ.1.2.2.2
    (ordinaryProbeTwo_connected_card χ.ω).1 (ordinaryProbeTwo_connected_card θ.ω).1 ?_ ?_ h2
  · unfold ordinaryProbeTwoFactor
    split_ifs <;> first | exact hlow.2 | exact hlow.1
  · unfold ordinaryProbeTwoFactor
    split_ifs <;> first | exact hn.2.1 | exact hn.1

/-- In the ordinary discrete case, the selected legal domino probes save one pitch.
The read-outer conventions allow different orientations; Hall mode two need not be active. -/
theorem ordinary_discrete_domino_probe_pair {χ θ : Chart}
    (hχ : χ.IsProperOrdinary) (hθ : θ.IsProperReadoutLegal)
    (hχl : χ.ω.IsLegal) (hθl : θ.ω.IsLegal) (hI : DiscreteInterior χ.D)
    (hP : cellSchur θ.parent = cellSchur χ.parent) (hp : θ.period = χ.period)
    (harea : 2 < χ.D.card) :
    ProbePair χ θ (ordinaryProbeTwo χ.ω) (ordinaryProbeTwo θ.ω) ∨
      ProbePair χ θ (ordinaryProbeOther χ.ω) (ordinaryProbeOther θ.ω) := by
  have hθo := ordinary_of_equal_parent_at_period hχ hθ hP hp
  have h2 := ordinary_discrete_readout_two hχ hθ hχl hθl hI hP hp
  exact ordinary_domino_probe_pair_of_eq hχ hθ harea
    (ordinary_main_domino_eq_of_readout_two hχ hθo hχl hθl hp h2)
    (ordinary_other_domino_eq_of_readout_two hχ hθ hχl hθl hP hp h2)

/-- Equal charts with discrete source outer have the same inner function, mark type, and
mixed phase difference. At source area above two, proper domino probes with the same respective
marks have equal functions and save at least one pitch (`lem:selectors`). -/
theorem discrete_chart_selectors {χ θ : Chart} (hχ : χ.IsProperLegal) (hθ : θ.IsProperLegal)
    (hI : DiscreteInterior χ.D) (hp : χ.period = θ.period)
    (hP : cellSchur χ.parent = cellSchur θ.parent) :
    cellSchur χ.ω.E = cellSchur θ.ω.E ∧ (χ.ω.case.IsMixed ↔ θ.ω.case.IsMixed) ∧
      (χ.ω.case.IsMixed → ∀ ⦃s t s' t' : ℤ⦄,
        χ.ω.dForm.IsPhases s t → θ.ω.dForm.IsPhases s' t' → s - t = s' - t') ∧
      (2 < χ.D.card → ∃ X Y : Diagram, X.card = 2 ∧ Y.card = 2 ∧
        (⟨X, χ.ω⟩ : Chart).IsProperLegal ∧ (⟨Y, θ.ω⟩ : Chart).IsProperLegal ∧
        cellSchur (χ.ω.compose X) = cellSchur (θ.ω.compose Y) ∧
        (χ.ω.compose X).card = (θ.ω.compose Y).card ∧
        (χ.ω.compose X).card + χ.period.toNat ≤ χ.parent.card) := by
  have hχr : χ.IsProperReadoutLegal := ⟨hχ.1, hχ.2.1, hχ.2.2.1, hχ.2.2.2.readoutLegal⟩
  have hθr : θ.IsProperReadoutLegal := ⟨hθ.1, hθ.2.1, hθ.2.2.1, hθ.2.2.2.readoutLegal⟩
  obtain ⟨he, hm, hphase⟩ := discrete_chart_inner_recovery hχ hθ
    ⟨0, translate_zero.symm⟩ ⟨0, translate_zero.symm⟩ hp hP hI
  refine ⟨he, hm, hphase, fun harea => ?_⟩
  have lift {X Y : Diagram} (hx : X.card = 2) (hy : Y.card = 2) (h : ProbePair χ θ X Y) :
      ∃ X Y : Diagram, X.card = 2 ∧ Y.card = 2 ∧
        (⟨X, χ.ω⟩ : Chart).IsProperLegal ∧ (⟨Y, θ.ω⟩ : Chart).IsProperLegal ∧
        cellSchur (χ.ω.compose X) = cellSchur (θ.ω.compose Y) ∧
        (χ.ω.compose X).card = (θ.ω.compose Y).card ∧
        (χ.ω.compose X).card + χ.period.toNat ≤ χ.parent.card :=
    ⟨X, Y, hx, hy,
      ⟨h.properLeft.1, h.properLeft.2.1, h.properLeft.2.2.1, hχ.2.2.2⟩,
      ⟨h.properRight.1, h.properRight.2.1, h.properRight.2.2.1, hθ.2.2.2⟩,
      h.schurEq, h.cardEq, h.smaller⟩
  by_cases hM : χ.ω.case.IsMixed
  · rcases mixed_discrete_domino_probe_pair hχr hθr hM hI harea hP.symm hp.symm with h | h
    · exact lift probeRow_dimensions.1 probeRow_dimensions.1 h
    · exact lift probeColumn_dimensions.1 probeColumn_dimensions.1 h
  · rcases ordinary_discrete_domino_probe_pair ⟨hχr, hM⟩ hθr hχ.2.2.2 hθ.2.2.2 hI
      hP.symm hp.symm harea with h | h
    · exact lift (ordinaryProbeTwo_connected_card χ.ω).2 (ordinaryProbeTwo_connected_card θ.ω).2 h
    · exact lift (ordinaryProbeOther_connected_card χ.ω).2
        (ordinaryProbeOther_connected_card θ.ω).2 h

end SkewRestorationTensor
