-- TODO-COPIED: skew-area-induction/lean/SkewMarkedFactor/DiscreteTransport.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-marked-factor/lean/SkewMarkedFactor/DiscreteTransport.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
import SkewMarkedFactor.CompositionArea
import SkewMarkedFactor.HighFactor
import SkewMarkedFactor.DiscreteProfile
import SkewMarkedFactor.CommonPeriodTransport
import SkewMarkedFactor.OrdinaryProbeGeometry

/-!
# Probe comparison at a common period

«Discrete interiors at a common period» (`sec:discrete`, `thm:discrete-transport`,
`cor:discrete-rigid`) of `shields-2026-skew-marked-factor.tex`.
-/

namespace SkewMarkedFactor
open SkewGluing SkewGluing.Plan MvPolynomial
/-- Equal parents at the same period have marks in the same ordinary/mixed class. -/
theorem equal_parent_mixed_iff {χ θ : Chart}
    (hχ : χ.IsProperReadoutLegal) (hθ : θ.IsProperReadoutLegal)
    (hP : cellSchur θ.parent = cellSchur χ.parent) (hp : θ.period = χ.period) :
    χ.ω.case.IsMixed ↔ θ.ω.case.IsMixed := by
  constructor
  · intro hm
    by_contra hn
    exact (ordinary_of_equal_parent_at_period ⟨hθ, hn⟩ hχ hP.symm hp.symm).2 hm
  · intro hm
    by_contra hn
    exact (ordinary_of_equal_parent_at_period ⟨hχ, hn⟩ hθ hP hp).2 hm

/-- An ordinary branch of the comparison already has equality of the inner functions. -/
theorem ordinary_inner_eq_at_period {χ θ : Chart}
    (hχ : χ.IsProperOrdinary) (hθ : θ.IsProperReadoutLegal)
    (hP : cellSchur θ.parent = cellSchur χ.parent) (hp : θ.period = χ.period) :
    cellSchur θ.ω.E = cellSchur χ.ω.E := by
  have hoθ := ordinary_of_equal_parent_at_period hχ hθ hP hp
  rw [← factor_recovery_inner hoθ, ← factor_recovery_inner hχ, hP, hp]


/-- Any of the small probe outers removes at least a period of area from the parent. -/
theorem probe_area_bound {η : MarkedInner} (hη : η.IsReadoutLegal) {D X : Diagram}
    (hD : IsConnectedSkew D) (hX : IsConnectedSkew X) (hI : (southeastInterior D).Nonempty)
    (hcard : X.card ≤ 3) (hr : numRows X ≤ 2) (hc : numCols X ≤ 2) (hs : span X ≤ 3) :
    (η.compose X).card + η.period.toNat ≤ (η.compose D).card := by
  rw [readout_compose_area hη hD, readout_compose_area hη hX]
  have h1 := Nat.mul_le_mul_left η.period.toNat
    (show X.card + 1 ≤ D.card by have := four_le_card_of_interior hD.1 hI; omega)
  rw [Nat.mul_add, mul_one] at h1
  have h2 := Nat.mul_le_mul_left η.W.card (hr.trans (two_le_numRows_of_interior hD.1 hI))
  have h3 := Nat.mul_le_mul_left (hatMarkFin η).card
    (hc.trans (two_le_numCols_of_interior hD.1 hI))
  have h4 := Nat.mul_le_mul_left (hatMiddleFin η).card
    (hs.trans (three_le_span_of_interior hD.1 hI))
  omega

/-- A connected probe outer of at least two cells makes a proper chart, at the same period. -/
theorem proper_probe {η : MarkedInner} (hη : η.IsReadoutLegal) (hE : 2 ≤ η.E.card)
    {X : Diagram} (hX : IsConnectedSkew X) (hsize : 2 ≤ X.card) :
    (⟨X, η⟩ : Chart).IsProperReadoutLegal :=
  ⟨hX, hsize, hE, hη⟩

/-- Probe compositions have sufficient span for the high-factor lemma. -/
theorem period_le_probe_span {η : MarkedInner} (hη : η.IsReadoutLegal) {X : Diagram}
    (hX : IsConnectedSkew X) : η.period.toNat ≤ span (η.compose X) := by
  have hp := readout_period_pos hη
  have hcast : (η.period.toNat : ℤ) = η.period := by omega
  have hspan := readout_span_compose hη hX
  have hn : 1 ≤ span X := Finset.card_pos.mpr (hX.2.1.image content)
  have hm := Nat.mul_le_mul_right η.period.toNat hn
  rw [one_mul] at hm
  have hw : (span (η.compose X) : ℤ) = ((span X * η.period.toNat : ℕ) : ℤ) + η.width := by
    simpa only [Nat.cast_mul, hcast] using hspan
  omega

/-- Equal normalized probe functions give equal actual Schur functions and equal areas. -/
theorem probe_schur_eq_of_normalized {η θ : MarkedInner} (hη : η.IsReadoutLegal)
    (hθ : θ.IsReadoutLegal) {X X' : Diagram} (hX : IsConnectedSkew X)
    (hX' : IsConnectedSkew X') {L L' : Lambda}
    (hL : L' ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η.period.toNat}) (hL'0 : L' ≠ 0)
    (he : L * cellSchur (η.compose X) = L' * cellSchur (θ.compose X')) :
    cellSchur (η.compose X) = cellSchur (θ.compose X') ∧
      (η.compose X).card = (θ.compose X').card := by
  have hc := readout_isConnectedSkew_compose hη hX
  have hc' := readout_isConnectedSkew_compose hθ hX'
  have h := high_factor_eq hc hc' (period_le_probe_span hη hX) hL hL'0 he
  exact ⟨h, card_eq_of_cellSchur_eq hc hc' h⟩

/-- Once the factor functions agree, the mixed atlas gives a single marked fiber under a
literal translation or rotation of the inner, without an extra rigidity assumption. -/
theorem mixed_fiber_eq {η θ : MarkedInner} (hη : η.IsReadoutLegal) (hθ : θ.IsReadoutLegal)
    (hm : η.case.IsMixed) (hp : θ.period = η.period)
    (hinner : (∃ t, θ.E = translate t η.E) ∨ ∃ t, θ.E = translate t (rotate η.E))
    {Q R : Lambda} (ho : R = Q) :
    fiberClass cellSchur θ R = fiberClass cellSchur η Q := by
  subst R
  rcases hinner with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hm' : (η.translate t).case.IsMixed := by simpa only [MarkedInner.translate_case] using hm
    have he := mixed_mark_unique (hη.translate t) hθ hm' ht hp
    rw [he, fiberClass_cellSchur_translate_inner]
  · have hm' : (η.rotate.translate t).case.IsMixed := by
      rcases hm with hc | hd
      · simp [MarkedInner.translate_case, MarkedInner.rotate, AttachCase.rotate, AttachCase.IsMixed,
          hc]
      · simp [MarkedInner.translate_case, MarkedInner.rotate, AttachCase.rotate, AttachCase.IsMixed,
          hd]
    have he := mixed_mark_unique (hη.rotate.translate t) hθ hm' ht hp
    rw [he, fiberClass_cellSchur_translate_inner, fiberClass_rotate]

/-- The proper-chart, Schur-equality and size conclusions for the two actual probes. -/
structure ProbePair (χ θ : Chart) (X X' : Diagram) : Prop where
  properLeft : (⟨X, χ.ω⟩ : Chart).IsProperReadoutLegal
  properRight : (⟨X', θ.ω⟩ : Chart).IsProperReadoutLegal
  schurEq : cellSchur (χ.ω.compose X) = cellSchur (θ.ω.compose X')
  cardEq : (χ.ω.compose X).card = (θ.ω.compose X').card
  smaller : (χ.ω.compose X).card + χ.period.toNat ≤ χ.parent.card

private theorem probe_pair_of_normalized {χ θ : Chart}
    (hχ : χ.IsProperReadoutLegal) (hθ : θ.IsProperReadoutLegal)
    (hI : (southeastInterior χ.D).Nonempty) {X X' : Diagram}
    (hX : IsConnectedSkew X) (hX' : IsConnectedSkew X')
    (ha : 2 ≤ X.card) (ha' : 2 ≤ X'.card) (ha₁ : X.card ≤ 3)
    (hr : numRows X ≤ 2) (hc : numCols X ≤ 2) (hs : span X ≤ 3)
    {L L' : Lambda} (hL' : L' ∈ supported ℚ {k : ℕ+ | (k : ℕ) < χ.period.toNat})
    (hL'0 : L' ≠ 0) (he : L * cellSchur (χ.ω.compose X) = L' * cellSchur (θ.ω.compose X')) :
    ProbePair χ θ X X' := by
  have hη := hχ.2.2.2
  have hθl := hθ.2.2.2
  obtain ⟨hp, hcard⟩ := probe_schur_eq_of_normalized hη hθl hX hX' hL' hL'0 he
  exact ⟨proper_probe hη hχ.2.2.1 hX ha, proper_probe hθl hθ.2.2.1 hX' ha', hp, hcard,
    probe_area_bound hη hχ.1 hX hI ha₁ hr hc hs⟩

private theorem mode_two_geometry (η : MarkedInner) :
    IsConnectedSkew (ordinaryProbeTwo η) ∧ 2 ≤ (ordinaryProbeTwo η).card ∧
      (ordinaryProbeTwo η).card ≤ 3 ∧ numRows (ordinaryProbeTwo η) ≤ 2 ∧
      numCols (ordinaryProbeTwo η) ≤ 2 ∧ span (ordinaryProbeTwo η) ≤ 3 := by
  unfold ordinaryProbeTwo
  split_ifs
  · obtain ⟨h, hr, hc, hs⟩ := probeColumn_dimensions
    exact ⟨probeColumn_connected, by omega, by omega, by omega, by omega, by omega⟩
  · obtain ⟨h, hr, hc, hs⟩ := probeRow_dimensions
    exact ⟨probeRow_connected, by omega, by omega, by omega, by omega, by omega⟩

/-- An active mode two gives Schur-equal proper probes at a common period. -/
theorem ordinary_probe_two_pair {χ θ : Chart} (hχ : χ.IsProperOrdinary)
    (hθ : θ.IsProperReadoutLegal) (hI : (southeastInterior χ.D).Nonempty)
    (hP : cellSchur θ.parent = cellSchur χ.parent) (hp : θ.period = χ.period)
    (ha : ModeTwoActive χ) : ProbePair χ θ (ordinaryProbeTwo χ.ω) (ordinaryProbeTwo θ.ω) := by
  have hθo := ordinary_of_equal_parent_at_period hχ hθ hP hp
  obtain ⟨d, hw, hq⟩ := ha
  have hd : Finsupp.weight degWeight (Finsupp.single (2 : ℕ+) 1 + d) = χ.D.card := by
    rw [probe_weight_single_add, probe_pnat_val_two]; omega
  have hpt := congrArg Int.toNat hp
  obtain ⟨hd', hq'⟩ := probe_q_share hχ hθo hP.symm hpt.symm hd
  rw [probe_weight_single_add, probe_pnat_val_two] at hd'
  have h1 := ordinary_probe_two hχ hw hq
  have h2 := ordinary_probe_two hθo (d := d) (by omega) (hq' ▸ hq)
  rw [hP, hpt] at h2
  have eq := IsFractionRing.injective Lambda ReadoutField (h1.symm.trans h2)
  obtain ⟨hX, ha₁, ha₂, hr, hc, hs⟩ := mode_two_geometry χ.ω
  obtain ⟨hX', ha', -⟩ := mode_two_geometry θ.ω
  refine probe_pair_of_normalized hχ.1 hθ hI hX hX' ha₁ ha' ha₂ hr hc hs ?_ ?_ eq
  · obtain ⟨hA, hB⟩ := readout_probe_factors_low hθ.2.2.2
    change θ.ω.period.toNat = χ.ω.period.toNat at hpt
    rw [hpt] at hA hB
    unfold ordinaryProbeTwoFactor
    split_ifs <;> assumption
  · obtain ⟨hA, hB, -⟩ := normalizers_ne_zero hθ.2.2.2
    unfold ordinaryProbeTwoFactor
    split_ifs <;> assumption

/-- When mode two is inactive and mode three active, the proper hook probes agree. -/
theorem ordinary_probe_three_pair {χ θ : Chart} (hχ : χ.IsProperOrdinary)
    (hθ : θ.IsProperReadoutLegal) (hI : (southeastInterior χ.D).Nonempty)
    (hP : cellSchur θ.parent = cellSchur χ.parent) (hp : θ.period = χ.period)
    (h₂ : ¬ ModeTwoActive χ) (h₃ : pDeriv 3 (cellSchur χ.D) ≠ 0) :
    ProbePair χ θ probeHook probeHook := by
  have hθo := ordinary_of_equal_parent_at_period hχ hθ hP hp
  have hcard := four_le_card_of_interior hχ.1.1.1 hI
  obtain ⟨d, hw, hq⟩ := (probe_mode_active_iff hχ (k := 3) (by change 3 ≤ _; omega)).mpr h₃
  change Finsupp.weight degWeight d + 3 = χ.D.card at hw
  have hd : Finsupp.weight degWeight (Finsupp.single (3 : ℕ+) 1 + d) = χ.D.card := by
    rw [probe_weight_single_add, probe_pnat_val_three]; omega
  have hpt := congrArg Int.toNat hp
  obtain ⟨hd', hq'⟩ := probe_q_share hχ hθo hP.symm hpt.symm hd
  rw [probe_weight_single_add, probe_pnat_val_three] at hd'
  have h₂' : ¬ ModeTwoActive θ := by
    rintro ⟨e, hw₂, hq₂⟩
    have he : Finsupp.weight degWeight (Finsupp.single (2 : ℕ+) 1 + e) = θ.D.card := by
      rw [probe_weight_single_add, probe_pnat_val_two]; omega
    obtain ⟨he', hq₂'⟩ := probe_q_share hθo hχ hP hpt he
    rw [probe_weight_single_add, probe_pnat_val_two] at he'
    exact h₂ ⟨e, by omega, hq₂' ▸ hq₂⟩
  have h1 := ordinary_probe_three hχ hw hq h₂
  have h2 := ordinary_probe_three hθo (d := d) (by omega) (hq' ▸ hq) h₂'
  rw [hP, hpt] at h2
  have eq := IsFractionRing.injective Lambda ReadoutField (h1.symm.trans h2)
  obtain ⟨h, hr, hc, hs⟩ := probeHook_dimensions
  refine probe_pair_of_normalized hχ.1 hθ hI probeHook_connected probeHook_connected
    (by omega) (by omega) h.le hr.le hc.le hs.le ?_ ?_ eq
  · obtain ⟨hA, hB⟩ := readout_probe_factors_low hθ.2.2.2
    change θ.ω.period.toNat = χ.ω.period.toNat at hpt
    rw [hpt] at hA hB
    exact Subalgebra.mul_mem _ hA hB
  · obtain ⟨hA, hB, -⟩ := normalizers_ne_zero hθ.2.2.2
    exact mul_ne_zero hA hB

/-- For mixed parents with active terminal and weight-two data, the common row-two
probe is proper, and its area drops by at least one period. The mate's interior is unrestricted. -/
theorem mixed_probe_pair_of_activity {χ θ : Chart}
    (hχ : χ.IsProperReadoutLegal) (hθ : θ.IsProperReadoutLegal)
    (hm : χ.ω.case.IsMixed) (hI : (southeastInterior χ.D).Nonempty)
    (hP : cellSchur θ.parent = cellSchur χ.parent) (hp : θ.period = χ.period)
    {s t : ℤ} (hph : χ.ω.dForm.IsPhases s t)
    (hκ : powerSumSpecialize (((s - t : ℤ) : ℚ) / (χ.ω.period : ℚ)) (cellSchur χ.D) ≠ 0)
    {α β : ℚ} (hα : α ≠ 0)
    (htwo : (mixedOp (χ.ω.period : ℚ) ((s - t : ℤ) : ℚ) 1)^[χ.D.card - 2] (cellSchur χ.D) =
      C α * hPos 2 + C β * hPos 1 ^ 2) :
    ProbePair χ θ probeRow probeRow := by
  have hm' := (equal_parent_mixed_iff hχ hθ hP hp).mp hm
  have hl := readoutLegal_isLegal_of_mixed hχ.2.2.2 hm
  have hl' := readoutLegal_isLegal_of_mixed hθ.2.2.2 hm'
  obtain ⟨s', t', hph', -⟩ := mixed_rho_exists hl' hm'
  have he := mixed_probe_eq_of_nonzero_specialization hl hl' hm hm' hχ.1 hθ.1 hχ.2.1
    hph hph' hκ hp.symm hP.symm hα htwo
  obtain ⟨h, hr, hc, hs⟩ := probeRow_dimensions
  refine probe_pair_of_normalized hχ hθ hI probeRow_connected probeRow_connected
    h.ge h.ge (by omega) (by omega) hc.le (by omega) ?_
    (normalizers_ne_zero hθ.2.2.2).1 he
  have hA := (readout_probe_factors_low hθ.2.2.2).1
  exact (congrArg Int.toNat hp) ▸ hA

end SkewMarkedFactor
