/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.L2Instance
import SkewRestorationClock.Strip.WordsLayoutBridge

/-!
# `lem_calibration_of_composites` at the `l2` pair with a neutral-fill trial

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`): "Construct a trial `T_K` on the mate's actual layout.  Use its actual coarse
children on their disjoint closed intervals, fill the other internal sites with arbitrary neutral
choices and add the two extreme flags."

At the pair `l2Src`, `l2Mate` the trial outer is `trialOuter 1 5 (fun _ => 1) (fun _ => D₀)`, with
`D₀` the coarse child of the mate component `[3, 11]` (`exists_composite_occ`).  `ExtendsThrough` in
both reads comes from `Strip.extendsThrough_of_childData` and `Strip.extendsThrough_rot_of_childData`
for the child at the grid position `1`; the defects `m < 6` outside the large interval are `m ≤ 2 < p`,
where the low coefficients of the trial's strip form are those of the row strip
(`diagU_lowCoeffs_row`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Cell PowerSeries

theorem l2_calibration_trial :
    ∃ (S : Setting 3 2 (11 - 3) (compProfile l2Mate_comp).schur l2Src l2Mate) (D₀ : Diagram),
      IsConnectedSkew D₀ ∧ span D₀ = 2 ∧
      GriddedBelow 3 (2 * 3 + 1)
        (ratioP l2Mate (pairMark.compose (trialOuter 1 5 (fun _ => 1) (fun _ => D₀)))) ∧
      GriddedBelow 3 (2 * 3 + 1)
        (ratioM l2Mate (pairMark.compose (trialOuter 1 5 (fun _ => 1) (fun _ => D₀)))) := by
  obtain ⟨S, hS1, -⟩ := l2_setting
  obtain ⟨S', hS'⟩ : ∃ S' : Setting 3 pairMark.width (11 - 3) (compProfile l2Mate_comp).schur
      l2Src l2Mate, ∃ i, i < S'.O₂.r ∧ S'.O₂.a (i + 1) = 3 := by
    rw [pairMark_width]; exact ⟨S, hS1⟩
  have hR : IsConnectedSkew (skewOf [6] []) := by decide +kernel
  have hspR : span (skewOf [6] []) = 6 := by decide +kernel
  have hRrow : ∀ i, 1 ≤ i → i ≤ 6 → wordY (skewOf [6] []) i = 0 := by
    intro i h1 h2; interval_cases i <;> decide +kernel
  have hspT : span l2OuterM = 5 := l2OuterM_span
  have hspF : span l2OuterS = 5 := l2OuterS_span
  obtain ⟨vS, hvS⟩ := l2Src_hv
  obtain ⟨vM, hvM⟩ := l2Mate_hv
  have hLHM : LargeHeights (pairMark.compose l2OuterM) 3 2 17 :=
    largeHeights_of_key (by decide +kernel)
  have hws : (11 - 3 : ℕ) = 2 * 3 + pairMark.width := by rw [pairMark_width]
  have hocc₁ : ∀ k (hk : k < S.O₁.r), ∃ (D : Diagram) (u : ℤ × ℤ) (MD : ℕ), IsConnectedSkew D ∧
      span D = MD ∧ MD < 6 ∧ 2 * 3 ≤ MD * 3 ∧
      (compProfile (S.O₁.flags.comp k hk)).cells = translate u (pairMark.compose D) := by
    intro k hk
    obtain ⟨D, hD, hsD, u, hu⟩ := exists_composite_occ l2Src S.O₁ pairMark_legal pairMark_period
      (by norm_num) l2OuterS_connected (eq_translate_symm hvS)
      (by rw [l2Src_span]; exact l2_largeHeights_src) (t := 2) (by norm_num) hws hk
    exact ⟨D, u, 2, hD, hsD, by norm_num, by norm_num, hu⟩
  have hocc₂ : ∀ k (hk : k < S.O₂.r), ∃ (D : Diagram) (u : ℤ × ℤ) (MD : ℕ), IsConnectedSkew D ∧
      span D = MD ∧ MD < 6 ∧ 2 * 3 ≤ MD * 3 ∧
      (compProfile (S.O₂.flags.comp k hk)).cells = translate u (pairMark.compose D) := by
    intro k hk
    obtain ⟨D, hD, hsD, u, hu⟩ := exists_composite_occ l2Mate S.O₂ pairMark_legal pairMark_period
      (by norm_num) l2OuterM_connected (eq_translate_symm hvM)
      (by rw [l2Mate_span]; exact hLHM) (t := 2) (by norm_num) hws hk
    exact ⟨D, u, 2, hD, hsD, by norm_num, by norm_num, hu⟩
  -- the coarse child of the mate component, read through the setting of width `pairMark.width`
  have hk0' : 0 < S'.O₂.r := S'.O₂.r_pos
  obtain ⟨D₀, hD₀, hsD₀, u₀, hu₀⟩ := exists_composite_occ l2Mate S'.O₂ pairMark_legal
    pairMark_period (by norm_num) l2OuterM_connected (eq_translate_symm hvM)
    (by rw [l2Mate_span]; exact hLHM) (t := 2) (by norm_num) hws hk0'
  have ha' : S'.O₂.a (0 + 1) = 1 * 3 := by
    obtain ⟨i, hi, hai⟩ := hS'
    have hr := l2_mate_occ_r S'.O₂
    have : i = 0 := by omega
    subst this; simpa using hai
  have hchild : ChildSetting l2Mate pairMark 3 D₀ 1 :=
    ⟨_, _, _, l2Src, S', 0, u₀, hk0', ha', by simp [Setting.cellOf, hk0', hu₀], by
      rw [hsD₀, hws]⟩
  have hdata : ChildData l2Mate pairMark 3 D₀ 1 :=
    childData_of_childSetting pairMark_legal pairMark_period hD₀ hchild
  -- the trial
  have hlay : TrialLayout 1 5 (fun _ => 1) (fun _ => D₀) :=
    ⟨by norm_num, fun _ _ => hD₀, fun _ _ => le_rfl, fun _ _ => by simp [hsD₀], fun i j hij hj => by
      omega⟩
  have hTc := trialOuter_connected hlay
  have hTs := trialOuter_span hlay
  set T := trialOuter 1 5 (fun _ => 1) (fun _ => D₀) with hT
  have hcpM := l2_mate_cellProfile
  have eF : unitU (Prof.span l2Mate) (Prof.properPaddedInverse l2Mate) jtSeries =
      diagU (pairMark.compose l2OuterM) :=
    (congrArg (fun c : (Σ n, Profile n) => unitU (Prof.span c.2) (Prof.properPaddedInverse c.2)
      jtSeries) hcpM).symm
  have eG : unitU (Prof.span l2Mate) (antiT (Prof.properPaddedInverse l2Mate)) jtSeries =
      unitU (Prof.span (cellProfile (pairMark.compose l2OuterM)).2)
        (antiT (bdL (pairMark.compose l2OuterM))) jtSeries :=
    (congrArg (fun c : (Σ n, Profile n) => unitU (Prof.span c.2)
      (antiT (Prof.properPaddedInverse c.2)) jtSeries) hcpM).symm
  have hextp : ExtendsThrough 3 2 (trialLarge 1 (fun _ => 1) (fun _ => D₀))
      (ratioP l2Mate (pairMark.compose T)) := by
    unfold ratioP
    rw [eF]
    have := extendsThrough_of_childData (ω := pairMark) (p := 3) (r := 1) (A := l2OuterM)
      (R := skewOf [6] []) (T := T) (M := 5) (N := 6) pairMark_legal pairMark_period
      (by norm_num) l2OuterM_connected hR hTc hspT hspR hTs (by norm_num) hRrow
      ⟨vM, hvM⟩ (fun _ _ => hD₀) (fun _ _ => hdata)
    rw [pairMark_width] at this
    exact this
  have hextm : ExtendsThrough 3 2 (trialLargeRefl 1 5 (fun _ => 1) (fun _ => D₀))
      (ratioM l2Mate (pairMark.compose T)) := by
    unfold ratioM
    rw [eG, ← Strip.diagU_rotate_compose_gen pairMark_legal l2OuterM_connected,
      ← Strip.diagU_rotate_compose_gen pairMark_legal hTc]
    have := extendsThrough_rot_of_childData (ω := pairMark) (p := 3) (r := 1) (A := l2OuterM)
      (R := skewOf [6] []) (T := T) (M := 5) (N := 6) pairMark_legal pairMark_period
      (by norm_num) l2OuterM_connected hR hTc hspT hspR hTs (by norm_num) hRrow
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
  refine ⟨S, D₀, hD₀, hsD₀, ?_⟩
  exact lem_calibration_of_composites (t := 2) (s := 11 - 3) S pairMark_legal pairMark_period
    (by norm_num) hR hTc l2OuterS_connected hspR hTs hspF hRrow (by norm_num)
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
    (by norm_num) (by rw [l2Mate_span]; norm_num)
    (by obtain ⟨a, ha, hl⟩ := l2_hmax S hS1; exact ⟨a, ha, (hlarge_iff a 2).2 hl⟩)
    (M := 5) (by norm_num)
    (fun a l h => l2_hcutH a l ((hlarge_iff a l).1 h))
    (fun i hi hnot => l2_hfree i hi (fun ⟨a, l, hl, h1, h2⟩ =>
      hnot ⟨a, l, (hlarge_iff a l).2 hl, h1, h2⟩))
    hlT (fun k hk => sT k (by omega)) hlowT

end SkewRestorationClock.Grid
