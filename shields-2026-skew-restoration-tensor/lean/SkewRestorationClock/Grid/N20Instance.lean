/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/N20Instance.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.L2Instance
import SkewRestorationClock.Strip.WordsExtendsRatio
import SkewRestorationClock.Probes.N20Final

/-!
# `lem_calibration_of_composites` at the `N = 20` pair with a trial that differs from the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`) at the pair `pairSrc`, `pairMate` (`p = 3`, `w = 2`, `M = 6`, span `20`, the mate
has the large components `[6, 11]`, `[12, 17]`, so `t = 1`).

The mate outer `matOuter` has the neutral bits `(Y, X) = (1, 1)` at the free coarse site `1`; the
trial `trialOuter 2 6 prA (fun _ => cellD)` has the neutral bits `(0, 0)` there.  The trial therefore
differs from the mate, and the forward ratio is not `1` (`n20_ratioP_ne_one`: the coefficient of
`z^4` of `U` is zero for the mate and nonzero for the trial, by the support of the signal).
`n20_calibration_trial` discharges every hypothesis of `lem_calibration_of_composites` here,
including `ExtendsThrough` in both reads with the nontrivial ratios.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Cell PowerSeries

theorem n20_cut_of_height {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ 20)
    (hh : heightB pairMate.cells (d - 1) = 1) : IsCut (Prof.properPaddedInverse pairMate) d :=
  isCut_properPadded_generic pairMate hd1 (by rw [pairMate_span]; exact hd) hh

theorem n20_cut_3 : IsCut (Prof.properPaddedInverse pairMate) 3 :=
  n20_cut_of_height (by norm_num) (by norm_num) (by decide +kernel)

theorem n20_cut_6 : IsCut (Prof.properPaddedInverse pairMate) 6 :=
  n20_cut_of_height (by norm_num) (by norm_num) (by decide +kernel)

theorem n20_cut_12 : IsCut (Prof.properPaddedInverse pairMate) 12 :=
  n20_cut_of_height (by norm_num) (by norm_num) (by decide +kernel)

theorem n20_cut_18 : IsCut (Prof.properPaddedInverse pairMate) 18 :=
  n20_cut_of_height (by norm_num) (by norm_num) (by decide +kernel)

theorem n20_cut_21 : IsCut (Prof.properPaddedInverse pairMate) 21 := by
  have : (21 : ℕ) = Prof.span pairMate + 1 := by rw [pairMate_span]
  rw [this]
  exact Cell.isCut_top _

/-- The large intervals of the forward read of the mate: `[6, 11]` and `[12, 17]`. -/
theorem n20_hcutH : ∀ a l, trialLarge 2 prA (fun _ => cellD) a l →
    IsCut (Prof.properPaddedInverse pairMate) (a * 3) ∧
      IsCut (Prof.properPaddedInverse pairMate) (a * 3 + (l * 3 + 2 + 1)) := by
  rintro a l ⟨i, hi, rfl, rfl⟩
  interval_cases i
  · simp only [prA, cellD_span]; exact ⟨n20_cut_6, n20_cut_12⟩
  · simp only [prA, cellD_span]; exact ⟨n20_cut_12, n20_cut_18⟩

theorem n20_hfree : FreeHeadCuts (Prof.properPaddedInverse pairMate) 3 2 6
    (fun i => ∃ a l, trialLarge 2 prA (fun _ => cellD) a l ∧ a ≤ i ∧ i ≤ a + l) := by
  intro i hi hnot
  have hcases : i = 0 ∨ i = 1 ∨ i = 6 := by
    by_contra h
    push_neg at h
    apply hnot
    obtain ⟨h0, h1, h6⟩ := h
    by_cases hi3 : i ≤ 3
    · exact ⟨2, 1, ⟨0, by norm_num, rfl, cellD_span.symm⟩, by omega, by omega⟩
    · exact ⟨4, 1, ⟨1, by norm_num, rfl, cellD_span.symm⟩, by omega, by omega⟩
  rcases hcases with rfl | rfl | rfl
  · exact ⟨Cell.isCut_zero _, n20_cut_3⟩
  · exact ⟨n20_cut_3, n20_cut_6⟩
  · exact ⟨n20_cut_18, n20_cut_21⟩


/-- **The forward ratio of the pair is not `1`.**  `U` of the mate has a zero coefficient at `z^4`
(the bit `Y_4` of the mate is `0`: its neutral bits at the free site `1` are `(1, 1)`), the trial has
`Y_4 = 1` (neutral bits `(0, 0)`), so `U_{mate} ≠ U_{trial}`. -/
theorem n20_ratioP_ne_one : ratioP pairMate prT ≠ 1 := by
  intro h
  have hcp := pr_cellProfile_mate
  have hCB : IsConnectedSkew prB := pairMark'_legal.isConnectedSkew_compose pr_facts.1
  have hCT : IsConnectedSkew prT :=
    pairMark'_legal.isConnectedSkew_compose (trialOuter_connected pr_layout)
  have e : unitU (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries = diagU prB := by
    unfold diagU; rw [hcp]
  have hD : constantCoeff (diagU prT) ≠ 0 := by rw [constantCoeff_diagU]; exact one_ne_zero
  have hU : unitU (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries =
      diagU prT := by
    unfold ratioP at h
    calc _ = (unitU (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries *
          (diagU prT)⁻¹) * diagU prT := by
            rw [mul_assoc, PowerSeries.inv_mul_cancel _ hD, mul_one]
      _ = diagU prT := by rw [h, one_mul]
  rw [e] at hU
  -- the coefficient of `z^4`
  have hspB : span prB = 20 := pr_facts.2.2.1
  have hz : coeff 4 (diagU prB) = 0 := by
    have := diagSignal_eq_zero hCB Label.Y (k := 4) (by norm_num) (by omega) (by
      simp only [support]; decide +kernel)
    simpa [diagSignal] using this
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases pairMark'_legal
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts pairMark'_legal hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hs1 : s' = 1 := pair_phase s' t' hph
  subst hs1
  have hsig := (compose_signals pairMark'_legal pairMark'_period hph
    (trialOuter_connected pr_layout) (j := 1) (by rw [trialOuter_span pr_layout]; norm_num)).2
  have hcase : xPortLabel pairMark'.case = Label.Y := by decide +kernel
  rw [hcase] at hsig
  have hx : wordX (trialOuter 2 6 prA (fun _ => cellD)) 1 = 0 := by
    rw [(trialOuter_words pr_layout (by norm_num)).1]
    simp [trialX, prA, cellD_span, Finset.sum_range_succ]
  have hspT : span prT = 20 := by
    rw [prT, trial_span pairMark'_legal pairMark'_period pr_layout, pairMark'_width]
  have hsig' : wordY prT 4 = 1 - wordX (trialOuter 2 6 prA (fun _ => cellD)) 1 := by
    simpa [support] using hsig
  have hnz := diagSignal_ne_zero hCT Label.Y (k := 4) (by norm_num) (by omega) (by
    simp only [support]; rw [hsig', hx]; norm_num)
  simp only [diagSignal] at hnz
  rw [← hU] at hnz
  exact hnz hz


theorem n20_calibration_trial :
    ∃ S : Windows.Setting 3 2 (11 - 6) (compProfile pairMate_comp1).schur pairSrc pairMate,
      ratioP pairMate prT ≠ 1 ∧ GriddedBelow 3 (1 * 3 + 1) (ratioP pairMate prT) ∧
        GriddedBelow 3 (1 * 3 + 1) (ratioM pairMate prT) := by
  obtain ⟨S, -, hmax⟩ := pair_setting_unconditional
  have hocc := pair_largeAreOccurrences S hmax
  obtain ⟨hr, h1, h2⟩ := pr_occ S hocc
  obtain ⟨-, -, -, -, hw1, hw2, -⟩ := pr_facts
  have hch := pr_childSettings S hr h1 h2
  refine ⟨S, n20_ratioP_ne_one, ?_⟩
  have hR : IsConnectedSkew (skewOf [7] []) := pair_row_words.1
  have hrow : ∀ i, 1 ≤ i → i ≤ 7 → wordY (skewOf [7] []) i = 0 := by decide +kernel
  have hspR : span (skewOf [7] []) = 7 := by decide +kernel
  have hTc := trialOuter_connected pr_layout
  have hTs := trialOuter_span pr_layout
  have hmatC : IsConnectedSkew matOuter := pr_facts.1
  have hmatS : span matOuter = 6 := pr_facts.2.1
  have hsrcC : IsConnectedSkew srcOuter := pr_outer_facts.1
  have hsrcS : span srcOuter = 6 := pr_outer_facts.2.1
  have hv : ∃ v, pairMark'.compose matOuter = translate v pairMate.cells :=
    ⟨0, by rw [translate_zero]; exact pairMate_cells.symm⟩
  have hcellsF : pairSrc.cells = translate 0 (pairMark'.compose srcOuter) := by
    rw [translate_zero]; exact pairSrc_cells
  have hLHsrc : LargeHeights (pairMark'.compose srcOuter) 3 2 (Prof.span pairSrc) := by
    rw [pairSrc_span]; exact largeHeights_of_key (by decide +kernel)
  have hws : (11 - 6 : ℕ) = 1 * 3 + pairMark'.width := by rw [pairMark'_width]
  have hocc₁ : ∀ k (hk : k < S.O₁.r), ∃ (D : Diagram) (u : ℤ × ℤ) (MD : ℕ), IsConnectedSkew D ∧
      span D = MD ∧ MD < 7 ∧ 1 * 3 ≤ MD * 3 ∧
      (compProfile (S.O₁.flags.comp k hk)).cells = translate u (pairMark'.compose D) := by
    intro k hk
    obtain ⟨D, hD, hsD, u, hu⟩ := exists_composite_occ pairSrc S.O₁ pairMark'_legal
      pairMark'_period (by norm_num) hsrcC hcellsF hLHsrc (t := 1) (by norm_num) hws hk
    exact ⟨D, u, 1, hD, hsD, by norm_num, by norm_num, hu⟩
  have hocc₂ : ∀ k (hk : k < S.O₂.r), ∃ (D : Diagram) (u : ℤ × ℤ) (MD : ℕ), IsConnectedSkew D ∧
      span D = MD ∧ MD < 7 ∧ 1 * 3 ≤ MD * 3 ∧
      (compProfile (S.O₂.flags.comp k hk)).cells = translate u (pairMark'.compose D) := by
    intro k hk
    have hk2 : k < 2 := by omega
    interval_cases k
    · obtain ⟨v, hv'⟩ := pr_chart S (k := 0) hk h1 hw1
      refine ⟨cellD, v, 1, cellD_connected, cellD_span, by norm_num, by norm_num, ?_⟩
      simpa [Windows.Setting.cellOf, hk] using hv'
    · obtain ⟨v, hv'⟩ := pr_chart S (k := 1) hk h2 hw2
      refine ⟨cellD, v, 1, cellD_connected, cellD_span, by norm_num, by norm_num, ?_⟩
      simpa [Windows.Setting.cellOf, hk] using hv'
  have hdata : ∀ i, i < 2 → ChildData pairMate pairMark' 3 ((fun _ => cellD) i) (prA i) := by
    intro i hi
    interval_cases i
    · exact childData_of_childSetting pairMark'_legal pairMark'_period cellD_connected
        (by simpa [prA] using hch.1)
    · exact childData_of_childSetting pairMark'_legal pairMark'_period cellD_connected
        (by simpa [prA] using hch.2)
  have hextp : ExtendsThrough 3 2 (trialLarge 2 prA (fun _ => cellD))
      (ratioP pairMate prT) := by
    have := extendsThrough_ratioP (ω := pairMark') (p := 3) (r := 2) (A := matOuter)
      (R := skewOf [7] []) (T := trialOuter 2 6 prA (fun _ => cellD)) (M := 6) (N := 7)
      pairMark'_legal pairMark'_period (by norm_num) hmatC hR hTc hmatS hspR hTs (by norm_num)
      hrow hv (fun _ _ => cellD_connected) hdata (trialLarge 2 prA (fun _ => cellD))
      (by rintro a' l ⟨i, hi, h1', h2'⟩; exact ⟨i, hi, h1'.symm, h2'.symm⟩)
    rw [pairMark'_width] at this
    exact this
  have hextm : ExtendsThrough 3 2 (trialLargeRefl 2 6 prA (fun _ => cellD))
      (ratioM pairMate prT) := by
    have := extendsThrough_ratioM (ω := pairMark') (p := 3) (r := 2) (A := matOuter)
      (R := skewOf [7] []) (T := trialOuter 2 6 prA (fun _ => cellD)) (M := 6) (N := 7)
      pairMark'_legal pairMark'_period (by norm_num) hmatC hR hTc hmatS hspR hTs (by norm_num)
      hrow hv (fun _ _ => cellD_connected) hdata (trialLargeRefl 2 6 prA (fun _ => cellD))
      (by rintro a' l ⟨hle, i, hi, e1, e2⟩; exact ⟨i, hi, hle, e1, e2.symm⟩)
    rw [pairMark'_width] at this
    exact this
  obtain ⟨lT, lT', -, hlT, hlT', sT, sT', -⟩ := lem_strip pairMark'_legal pairMark'_period
    (by norm_num) hTc hR hTs hspR (by norm_num) hrow
  have hlowT : ∀ m, m < 1 * 3 → (∀ a l, trialLarge 2 prA (fun _ => cellD) a l →
      ¬ (a * 3 ≤ m ∧ m ≤ (a + l) * 3 + 2)) →
      LowCoeffs (11 - 6).toPNat' m (diagU (pairMark'.compose (skewOf [7] [])) * gridExpand 3 lT) := by
    intro m hm _
    have hrow' := diagU_lowCoeffs_row pairMark'_legal pairMark'_period (by norm_num) hR hspR hrow
      (j := 0) (m := m) (by norm_num) (by omega) (S := (11 - 6).toPNat')
      (by rw [PNat.toPNat'_coe (by norm_num)]; norm_num)
    intro j hj
    rw [coeff_mul_gridExpand_below (by norm_num) _ _ hlT (by omega)]
    exact hrow' j hj
  have := lem_calibration_of_composites (t := 1) (s := 11 - 6) S pairMark'_legal
    pairMark'_period (by norm_num) hR hTc hsrcC hspR hTs hsrcS hrow (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hcellsF hocc₁ hocc₂ (S.O₂.r_pos)
    (largeP := trialLarge 2 prA (fun _ => cellD)) (largeM := trialLargeRefl 2 6 prA (fun _ => cellD))
    (fun a l h => by
      obtain ⟨i, hi, rfl, rfl⟩ := h
      interval_cases i <;> simp [prA])
    (fun a l h => by
      obtain ⟨hle, i, hi, e1, e2⟩ := h
      have e2' : l = 1 := by rw [e2]; exact cellD_span
      have e1' : 6 - a - l = prA i := e1
      interval_cases i <;> simp [prA] at e1' <;> omega)
    hextp hextm (by norm_num) (by rw [pairMate_span]; norm_num)
    ⟨2, by rw [h1], ⟨0, by norm_num, rfl, cellD_span.symm⟩⟩ (M := 6) (by norm_num)
    n20_hcutH n20_hfree hlT (fun k hk => sT k (by omega)) hlowT
  exact this

end SkewRestorationClock.Grid
