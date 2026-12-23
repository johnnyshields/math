/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.T2Pair
import SkewRestorationClock.Grid.L2Layout
import SkewRestorationClock.Grid.L2Instance
import SkewRestorationClock.Strip.WordsExtendsRatio
import SkewRestorationClock.Probes.N20Coframe
import SkewRestorationClock.Probes.TrialFinal

/-!
# `lem_calibration_of_composites` at a `t = 2` pair with a trial that differs from the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`) at the pair `t2Src`, `t2Mate` of `Grid/T2Pair`: `p = 3`, `w = 2`, `M = 5`, the
mate has the large component `[3, 11]` (`t = 2`) and the neutral bits `(Y, X) = (1, 1)` at the free
interior site `4` of its outer; the trial `trialOuter 1 5 (fun _ => 1) (fun _ => D₀)` has `(0, 0)`
there.  The forward ratio is not `1` (`t2_ratioP_ne_one`): the coefficient of `z^13` of `U` is zero
for the mate and nonzero for the trial.  `t2_calibration_trial` discharges every hypothesis of
`lem_calibration_of_composites`, with `ExtendsThrough` in both reads for the nontrivial ratios; the
calibration range `m < t p = 6` contains the defects `m = 1, 2` (below `p`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Cell PowerSeries

theorem t2_mate_occ_r {f : Lambda} (O : ProfileOcc t2Mate f 8) : O.r ≤ 1 :=
  occ_r_le_one_of_unique (B := pairMark.compose t2OuterM) (a₀ := 3) t2Mate_hv
    (by rw [t2Mate_span]; decide +kernel) O

theorem t2_cut_of_height {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ 17)
    (hh : heightB t2Mate.cells (d - 1) = 1) : IsCut (Prof.properPaddedInverse t2Mate) d :=
  isCut_properPadded_generic t2Mate hd1 (by rw [t2Mate_span]; exact hd) hh

theorem t2_cut_3 : IsCut (Prof.properPaddedInverse t2Mate) 3 :=
  t2_cut_of_height (by norm_num) (by norm_num) (by decide +kernel)

theorem t2_cut_12 : IsCut (Prof.properPaddedInverse t2Mate) 12 :=
  t2_cut_of_height (by norm_num) (by norm_num) (by decide +kernel)

theorem t2_cut_15 : IsCut (Prof.properPaddedInverse t2Mate) 15 :=
  t2_cut_of_height (by norm_num) (by norm_num) (by decide +kernel)

theorem t2_cut_18 : IsCut (Prof.properPaddedInverse t2Mate) 18 := by
  have : (18 : ℕ) = Prof.span t2Mate + 1 := by rw [t2Mate_span]
  rw [this]
  exact Cell.isCut_top _

theorem t2_hcutH : ∀ a l, l2Large a l → IsCut (Prof.properPaddedInverse t2Mate) (a * 3) ∧
    IsCut (Prof.properPaddedInverse t2Mate) (a * 3 + (l * 3 + 2 + 1)) := by
  rintro a l ⟨rfl, rfl⟩
  exact ⟨t2_cut_3, t2_cut_12⟩

theorem t2_hfree : FreeHeadCuts (Prof.properPaddedInverse t2Mate) 3 2 5
    (fun i => ∃ a l, l2Large a l ∧ a ≤ i ∧ i ≤ a + l) := by
  intro i hi hnot
  have hcases : i = 0 ∨ i = 4 ∨ i = 5 := by
    by_contra h
    push_neg at h
    apply hnot
    refine ⟨1, 2, ⟨rfl, rfl⟩, ?_, ?_⟩ <;> omega
  rcases hcases with rfl | rfl | rfl
  · exact ⟨Cell.isCut_zero _, t2_cut_3⟩
  · exact ⟨t2_cut_12, t2_cut_15⟩
  · exact ⟨t2_cut_15, t2_cut_18⟩

theorem t2_a_one {f : Lambda} (S : Setting 3 2 8 f t2Src t2Mate)
    (h : ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = 3) : S.O₂.a 1 = 3 := by
  obtain ⟨i, hi, hai⟩ := h
  have hr := t2_mate_occ_r S.O₂
  have hi0 : i = 0 := by omega
  subst hi0
  exact hai

theorem t2_phase : ∀ s0 t0 : ℕ, pairMark.HasPhases (s0 : ℤ) (t0 : ℤ) → s0 = 1 := by
  intro s0 t0 h
  rcases h with ⟨hW, -, -⟩ | ⟨-, hP⟩
  · exact absurd hW (by decide +kernel)
  · obtain ⟨h1, h2, -, -, hl, -⟩ := hP
    have e : (pairMark.widthZ : ℤ) = 2 := by
      show ((pairMark.width : ℕ) : ℤ) = 2
      rw [pairMark_width]; rfl
    rw [e] at h2 hl
    have t1 : ¬ (0 < pairMark.dLo 0 ∨ pairMark.dHi 0 < 0) ∧
        (0 < pairMark.dLo 1 ∨ pairMark.dHi 1 < 0) := by decide +kernel
    have a1 := hl 1 (by norm_num) (by norm_num)
    unfold MarkedInner.TailLower at a1
    have := a1.1 t1.2
    omega

theorem t2_mate_cellProfile : cellProfile (pairMark.compose t2OuterM) = ⟨8, t2Mate⟩ := by
  obtain ⟨v, hv⟩ := t2Mate_hv
  exact cellProfile_of_eq_translate hv

/-- **The forward ratio of the pair is not `1`.**  The bit `X_4` of the mate outer is `1` (neutral
`(1, 1)`), so `Y_{13}` of the mate composite is `0` and `U` has a zero coefficient at `z^13`; the trial
has `X_4 = 0`, so `Y_{13} = 1` and the coefficient is nonzero. -/
theorem t2_ratioP_ne_one {D₀ : Diagram} (hD₀ : IsConnectedSkew D₀) (hsD₀ : span D₀ = 2) :
    ratioP t2Mate (pairMark.compose (trialOuter 1 5 (fun _ => 1) (fun _ => D₀))) ≠ 1 := by
  have hlay : TrialLayout 1 5 (fun _ => 1) (fun _ => D₀) :=
    ⟨by norm_num, fun _ _ => hD₀, fun _ _ => le_rfl, fun _ _ => by simp [hsD₀], fun i j hij hj => by
      omega⟩
  set T := trialOuter 1 5 (fun _ => 1) (fun _ => D₀) with hT
  have hTc := trialOuter_connected hlay
  intro h
  have hcp := t2_mate_cellProfile
  have hCB : IsConnectedSkew (pairMark.compose t2OuterM) :=
    pairMark_legal.isConnectedSkew_compose t2OuterM_connected
  have hCT : IsConnectedSkew (pairMark.compose T) := pairMark_legal.isConnectedSkew_compose hTc
  have e : unitU (Prof.span t2Mate) (Prof.properPaddedInverse t2Mate) jtSeries =
      diagU (pairMark.compose t2OuterM) := by
    unfold diagU; rw [hcp]
  have hD : constantCoeff (diagU (pairMark.compose T)) ≠ 0 := by
    rw [constantCoeff_diagU]; exact one_ne_zero
  have hU : unitU (Prof.span t2Mate) (Prof.properPaddedInverse t2Mate) jtSeries =
      diagU (pairMark.compose T) := by
    unfold ratioP at h
    calc _ = (unitU (Prof.span t2Mate) (Prof.properPaddedInverse t2Mate) jtSeries *
          (diagU (pairMark.compose T))⁻¹) * diagU (pairMark.compose T) := by
            rw [mul_assoc, PowerSeries.inv_mul_cancel _ hD, mul_one]
      _ = diagU (pairMark.compose T) := by rw [h, one_mul]
  rw [e] at hU
  have hspB : span (pairMark.compose t2OuterM) = 17 := by
    have := span_compose_nat pairMark_legal pairMark_period t2OuterM_connected
    rw [t2OuterM_span, pairMark_width] at this; exact this
  have hz : coeff 13 (diagU (pairMark.compose t2OuterM)) = 0 := by
    have := diagSignal_eq_zero hCB Label.Y (k := 13) (by norm_num) (by omega) (by
      simp only [support]; decide +kernel)
    simpa [diagSignal] using this
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases pairMark_legal
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts pairMark_legal hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hs1 : s' = 1 := t2_phase s' t' hph
  subst hs1
  have hTs := trialOuter_span hlay
  have hsig := (compose_signals pairMark_legal pairMark_period hph hTc (j := 4)
    (by rw [hTs]; norm_num)).2
  have hcase : xPortLabel pairMark.case = Label.Y := by decide +kernel
  rw [hcase] at hsig
  have hx : wordX T 4 = 0 := by
    rw [(trialOuter_words hlay (by norm_num)).1]
    simp [trialX, hsD₀, Finset.sum_range_succ]
  have hspT : span (pairMark.compose T) = 17 := by
    rw [trial_span pairMark_legal pairMark_period hlay, pairMark_width]
  have hsig' : wordY (pairMark.compose T) 13 = 1 - wordX T 4 := by
    simpa [support] using hsig
  have hnz := diagSignal_ne_zero hCT Label.Y (k := 13) (by norm_num) (by omega) (by
    simp only [support]; rw [hsig', hx]; norm_num)
  simp only [diagSignal] at hnz
  rw [← hU] at hnz
  exact hnz hz

theorem t2_calibration_trial :
    ∃ (S : Setting 3 2 (11 - 3) (compProfile t2Mate_comp).schur t2Src t2Mate) (D₀ : Diagram),
      IsConnectedSkew D₀ ∧ span D₀ = 2 ∧
      ratioP t2Mate (pairMark.compose (trialOuter 1 5 (fun _ => 1) (fun _ => D₀))) ≠ 1 ∧
      GriddedBelow 3 (2 * 3 + 1)
        (ratioP t2Mate (pairMark.compose (trialOuter 1 5 (fun _ => 1) (fun _ => D₀)))) ∧
      GriddedBelow 3 (2 * 3 + 1)
        (ratioM t2Mate (pairMark.compose (trialOuter 1 5 (fun _ => 1) (fun _ => D₀)))) := by
  obtain ⟨S, hS1, -⟩ := t2_setting
  obtain ⟨S', hS'⟩ : ∃ S' : Setting 3 pairMark.width (11 - 3) (compProfile t2Mate_comp).schur
      t2Src t2Mate, ∃ i, i < S'.O₂.r ∧ S'.O₂.a (i + 1) = 3 := by
    rw [pairMark_width]; exact ⟨S, hS1⟩
  have hR : IsConnectedSkew (skewOf [6] []) := by decide +kernel
  have hspR : span (skewOf [6] []) = 6 := by decide +kernel
  have hRrow : ∀ i, 1 ≤ i → i ≤ 6 → wordY (skewOf [6] []) i = 0 := by
    intro i h1 h2; interval_cases i <;> decide +kernel
  have hspT : span t2OuterM = 5 := t2OuterM_span
  have hspF : span t2OuterS = 5 := t2OuterS_span
  obtain ⟨vS, hvS⟩ := t2Src_hv
  obtain ⟨vM, hvM⟩ := t2Mate_hv
  have hws : (11 - 3 : ℕ) = 2 * 3 + pairMark.width := by rw [pairMark_width]
  have hocc₁ : ∀ k (hk : k < S.O₁.r), ∃ (D : Diagram) (u : ℤ × ℤ) (MD : ℕ), IsConnectedSkew D ∧
      span D = MD ∧ MD < 6 ∧ 2 * 3 ≤ MD * 3 ∧
      (compProfile (S.O₁.flags.comp k hk)).cells = translate u (pairMark.compose D) := by
    intro k hk
    obtain ⟨D, hD, hsD, u, hu⟩ := exists_composite_occ t2Src S.O₁ pairMark_legal pairMark_period
      (by norm_num) t2OuterS_connected (eq_translate_symm hvS)
      (by rw [t2Src_span]; exact t2_largeHeights_src) (t := 2) (by norm_num) hws hk
    exact ⟨D, u, 2, hD, hsD, by norm_num, by norm_num, hu⟩
  have hocc₂ : ∀ k (hk : k < S.O₂.r), ∃ (D : Diagram) (u : ℤ × ℤ) (MD : ℕ), IsConnectedSkew D ∧
      span D = MD ∧ MD < 6 ∧ 2 * 3 ≤ MD * 3 ∧
      (compProfile (S.O₂.flags.comp k hk)).cells = translate u (pairMark.compose D) := by
    intro k hk
    obtain ⟨D, hD, hsD, u, hu⟩ := exists_composite_occ t2Mate S.O₂ pairMark_legal pairMark_period
      (by norm_num) t2OuterM_connected (eq_translate_symm hvM)
      (by rw [t2Mate_span]; exact t2_largeHeights_mate) (t := 2) (by norm_num) hws hk
    exact ⟨D, u, 2, hD, hsD, by norm_num, by norm_num, hu⟩
  -- the coarse child of the mate component, read through the setting of width `pairMark.width`
  have hk0' : 0 < S'.O₂.r := S'.O₂.r_pos
  obtain ⟨D₀, hD₀, hsD₀, u₀, hu₀⟩ := exists_composite_occ t2Mate S'.O₂ pairMark_legal
    pairMark_period (by norm_num) t2OuterM_connected (eq_translate_symm hvM)
    (by rw [t2Mate_span]; exact t2_largeHeights_mate) (t := 2) (by norm_num) hws hk0'
  have ha' : S'.O₂.a (0 + 1) = 1 * 3 := by
    obtain ⟨i, hi, hai⟩ := hS'
    have hr := t2_mate_occ_r S'.O₂
    have : i = 0 := by omega
    subst this; simpa using hai
  have hchild : ChildSetting t2Mate pairMark 3 D₀ 1 :=
    ⟨_, _, _, t2Src, S', 0, u₀, hk0', ha', by simp [Setting.cellOf, hk0', hu₀], by
      rw [hsD₀, hws]⟩
  have hdata : ChildData t2Mate pairMark 3 D₀ 1 :=
    childData_of_childSetting pairMark_legal pairMark_period hD₀ hchild
  -- the trial
  have hlay : TrialLayout 1 5 (fun _ => 1) (fun _ => D₀) :=
    ⟨by norm_num, fun _ _ => hD₀, fun _ _ => le_rfl, fun _ _ => by simp [hsD₀], fun i j hij hj => by
      omega⟩
  have hTc := trialOuter_connected hlay
  have hTs := trialOuter_span hlay
  set T := trialOuter 1 5 (fun _ => 1) (fun _ => D₀) with hT
  have hcpM := t2_mate_cellProfile
  have eF : unitU (Prof.span t2Mate) (Prof.properPaddedInverse t2Mate) jtSeries =
      diagU (pairMark.compose t2OuterM) :=
    (congrArg (fun c : (Σ n, Profile n) => unitU (Prof.span c.2) (Prof.properPaddedInverse c.2)
      jtSeries) hcpM).symm
  have eG : unitU (Prof.span t2Mate) (antiT (Prof.properPaddedInverse t2Mate)) jtSeries =
      unitU (Prof.span (cellProfile (pairMark.compose t2OuterM)).2)
        (antiT (bdL (pairMark.compose t2OuterM))) jtSeries :=
    (congrArg (fun c : (Σ n, Profile n) => unitU (Prof.span c.2)
      (antiT (Prof.properPaddedInverse c.2)) jtSeries) hcpM).symm
  have hextp : ExtendsThrough 3 2 (trialLarge 1 (fun _ => 1) (fun _ => D₀))
      (ratioP t2Mate (pairMark.compose T)) := by
    unfold ratioP
    rw [eF]
    have := extendsThrough_of_childData (ω := pairMark) (p := 3) (r := 1) (A := t2OuterM)
      (R := skewOf [6] []) (T := T) (M := 5) (N := 6) pairMark_legal pairMark_period
      (by norm_num) t2OuterM_connected hR hTc hspT hspR hTs (by norm_num) hRrow
      ⟨vM, hvM⟩ (fun _ _ => hD₀) (fun _ _ => hdata)
    rw [pairMark_width] at this
    exact this
  have hextm : ExtendsThrough 3 2 (trialLargeRefl 1 5 (fun _ => 1) (fun _ => D₀))
      (ratioM t2Mate (pairMark.compose T)) := by
    unfold ratioM
    rw [eG, ← Strip.diagU_rotate_compose_gen pairMark_legal t2OuterM_connected,
      ← Strip.diagU_rotate_compose_gen pairMark_legal hTc]
    have := extendsThrough_rot_of_childData (ω := pairMark) (p := 3) (r := 1) (A := t2OuterM)
      (R := skewOf [6] []) (T := T) (M := 5) (N := 6) pairMark_legal pairMark_period
      (by norm_num) t2OuterM_connected hR hTc hspT hspR hTs (by norm_num) hRrow
      ⟨vM, hvM⟩ (fun _ _ => hD₀) (fun _ _ => hdata)
    rw [pairMark_width] at this
    exact this
  obtain ⟨lT, lT', -, hlT, hlT', sT, sT', -⟩ := lem_strip pairMark_legal pairMark_period
    (by norm_num) hTc hR hTs hspR (by norm_num) hRrow
  have hlarge_iff : ∀ a l, trialLarge 1 (fun _ => 1) (fun _ => D₀) a l ↔ l2Large a l := by
    intro a l
    constructor
    · rintro ⟨i, hi, rfl, rfl⟩
      exact ⟨rfl, hsD₀⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨0, by norm_num, rfl, hsD₀.symm⟩
  have hlowT : ∀ m, m < 2 * 3 → (∀ a l, trialLarge 1 (fun _ => 1) (fun _ => D₀) a l →
      ¬ (a * 3 ≤ m ∧ m ≤ (a + l) * 3 + 2)) →
      LowCoeffs (11 - 3).toPNat' m (diagU (pairMark.compose (skewOf [6] [])) * gridExpand 3 lT) := by
    intro m hm hnot
    have hm2 : m < 3 := by
      by_contra hge
      push_neg at hge
      exact hnot 1 2 ((hlarge_iff 1 2).2 ⟨rfl, rfl⟩) ⟨by omega, by omega⟩
    have hrow := diagU_lowCoeffs_row pairMark_legal pairMark_period (by norm_num) hR hspR hRrow
      (j := 0) (m := m) (by norm_num) (by omega) (S := (11 - 3).toPNat')
      (by rw [PNat.toPNat'_coe (by norm_num)]; norm_num)
    intro j hj
    have h1 : coeff 0 lT = 1 := hlT
    rw [coeff_mul_gridExpand_below (by norm_num) _ _ h1 (by omega)]
    exact hrow j hj
  have hp1 := (hextp)
  refine ⟨S, D₀, hD₀, hsD₀, t2_ratioP_ne_one hD₀ hsD₀, ?_⟩
  exact lem_calibration_of_composites (t := 2) (s := 11 - 3) S pairMark_legal pairMark_period
    (by norm_num) hR hTc t2OuterS_connected hspR hTs hspF hRrow (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (eq_translate_symm hvS) hocc₁ hocc₂
    (S.O₂.r_pos) (largeP := trialLarge 1 (fun _ => 1) (fun _ => D₀))
    (largeM := trialLargeRefl 1 5 (fun _ => 1) (fun _ => D₀))
    (fun a l h => by obtain ⟨i, hi, rfl, rfl⟩ := h; norm_num)
    (fun a l h => by
      obtain ⟨hle, i, hi, e1, rfl⟩ := h
      have e1' : 5 - a - span D₀ = 1 := e1
      have : a = 5 - 1 - span D₀ := by omega
      rw [this, hsD₀]; norm_num)
    hextp hextm
    (by norm_num) (by rw [t2Mate_span]; norm_num)
    ⟨1, by rw [t2_a_one S hS1], (hlarge_iff 1 2).2 ⟨rfl, rfl⟩⟩
    (M := 5) (by norm_num)
    (fun a l h => t2_hcutH a l ((hlarge_iff a l).1 h))
    (fun i hi hnot => t2_hfree i hi (fun ⟨a, l, hl, h1, h2⟩ =>
      hnot ⟨a, l, (hlarge_iff a l).2 hl, h1, h2⟩))
    hlT (fun k hk => sT k (by omega)) hlowT


end SkewRestorationClock.Grid
