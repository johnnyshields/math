/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/L2Instance.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.CalibrationComposites
import SkewRestorationClock.Grid.L2Layout
import SkewRestorationClock.Windows.BordersWinClosingL2

/-!
# `lem_calibration_of_composites` at the `l2` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`) at the pair `l2Src`, `l2Mate` of `Windows/BordersWinL2Pair`: `p = 3`, `w = 2`,
`M = 5`, span `17`, the mate component `[3, 11]` of coarse span `t = 2`, with the trial equal to
the mate (`pairMark ∘ l2OuterM`).

Every hypothesis of `lem_calibration_of_composites` is discharged: the `Setting` of
`Windows.l2_setting`, the long row `(6)`, the layout facts of `Grid/L2Layout`, the composite form
of the source and of every component of the occurrences (`exists_composite_occ` with the heights
of the pair), and the low coefficients of the trial at a defect from the cut after the defect
(`mate_cut_after`).  The ratios of the conclusion are `1`, because the trial is the mate; the
instance shows that the hypotheses are satisfiable together at a chart with `t = 2`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell PowerSeries

theorem l2_mate_cellProfile : cellProfile (pairMark.compose l2OuterM) = ⟨9, l2Mate⟩ := by
  obtain ⟨v, hv⟩ := l2Mate_hv
  exact cellProfile_of_eq_translate hv

theorem ratioP_eq_one {n : ℕ} {P : Profile n} {BT : Diagram} (h : cellProfile BT = ⟨n, P⟩) :
    ratioP P BT = 1 := by
  have e : unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries = diagU BT := by
    unfold diagU; rw [h]
  unfold ratioP
  rw [e]
  exact PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_diagU]; exact one_ne_zero)

theorem ratioM_eq_one {n : ℕ} {P : Profile n} {BT : Diagram} (h : cellProfile BT = ⟨n, P⟩) :
    ratioM P BT = 1 := by
  have e : unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries =
      unitU (Prof.span (cellProfile BT).2) (antiT (bdL BT)) jtSeries :=
    (turnedU_of_cellProfile h).symm
  have hc := ratio_m_const P BT
  unfold ratioM at hc ⊢
  rw [e] at hc ⊢
  have hY : constantCoeff (unitU (Prof.span (cellProfile BT).2) (antiT (bdL BT)) jtSeries) ≠ 0 := by
    intro h0
    rw [map_mul, h0, PowerSeries.constantCoeff_inv, h0] at hc
    simp at hc
  exact PowerSeries.mul_inv_cancel _ hY

theorem griddedBelow_one {p n : ℕ} : GriddedBelow p n (1 : LambdaField⟦X⟧) := by
  intro k _ hk
  have : k ≠ 0 := fun h => hk (h ▸ dvd_zero p)
  simp [coeff_one, this]

theorem l2_calibration_instance :
    ∃ S : Setting 3 2 (11 - 3) (compProfile l2Mate_comp).schur l2Src l2Mate,
      GriddedBelow 3 (2 * 3 + 1) (ratioP l2Mate (pairMark.compose l2OuterM)) ∧
      GriddedBelow 3 (2 * 3 + 1) (ratioM l2Mate (pairMark.compose l2OuterM)) := by
  obtain ⟨S, hS1, -⟩ := l2_setting
  refine ⟨S, ?_⟩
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
  obtain ⟨lT, lT', -, hlT, hlT', sT, sT', -⟩ := lem_strip pairMark_legal pairMark_period
    (by norm_num) l2OuterM_connected hR hspT hspR (by norm_num) hRrow
  have hcpM := l2_mate_cellProfile
  have hlowT : ∀ m, m < 2 * 3 → (∀ a l, l2Large a l → ¬ (a * 3 ≤ m ∧ m ≤ (a + l) * 3 + 2)) →
      LowCoeffs (11 - 3).toPNat' m
        (diagU (pairMark.compose (skewOf [6] [])) * gridExpand 3 lT) := by
    intro m hm hnot
    have hdiv : m / 3 < 2 := (Nat.div_lt_iff_lt_mul (by norm_num)).2 hm
    have hcut := mate_cut_after l2_hcutH l2_hfree (by norm_num) (by omega) hnot
    have hbal := bal_of_isCut_profile l2Mate hcut
    have hlow := lowCoeffs_parent l2Mate (by omega) hbal
      (by rw [l2Mate_span]; omega) (S := (11 - 3).toPNat')
      (by rw [PNat.toPNat'_coe (by norm_num)]; omega)
    have e : unitU (Prof.span l2Mate) (Prof.properPaddedInverse l2Mate) jtSeries =
        diagU (pairMark.compose l2OuterM) := by unfold diagU; rw [hcpM]
    rw [e] at hlow
    intro j hj
    rw [← sT j (by omega)]
    exact hlow j (by omega)
  have hm1 := ratioM_eq_one (P := l2Mate) hcpM
  have hp1 := ratioP_eq_one (P := l2Mate) hcpM
  have := lem_calibration_of_composites (t := 2) (s := 11 - 3) S pairMark_legal pairMark_period
    (by norm_num) hR l2OuterM_connected l2OuterS_connected hspR hspT hspF hRrow (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (eq_translate_symm hvS) hocc₁ hocc₂
    (S.O₂.r_pos) (largeP := l2Large) (largeM := fun a l => a = 2 ∧ l = 2)
    (fun a l h => by rw [h.1]; norm_num) (fun a l h => by rw [h.1]; norm_num)
    (by rw [hp1]; exact fun _ _ _ _ _ => griddedBelow_one)
    (by rw [hm1]; exact fun _ _ _ _ _ => griddedBelow_one)
    (by norm_num) (by rw [l2Mate_span]; norm_num) (l2_hmax S hS1) (M := 5) (by norm_num)
    l2_hcutH l2_hfree hlT (fun k hk => sT k (by omega)) (fun m hm hnot => hlowT m hm hnot)
  exact this

end SkewRestorationClock.Grid
