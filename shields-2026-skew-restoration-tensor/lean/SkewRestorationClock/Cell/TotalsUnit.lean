/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TotalsUnit.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.TotalsThreshold
import SkewRestorationClock.Cell.TotalsSource
import SkewRestorationClock.Cell.UniqUnitCellNoWords
import SkewRestorationClock.Ribbon.Homog.UnitMate

/-!
# `HTotU` (`MateTotalsUnit` at `d = 0`) unconditionally in the cell setting

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`) and «Heads» (`lem:unique-end`, `d = 0`), without any word equality
`WordsFL` or `FirstWords`:

Under `hχp : IsProperLegalOfPitch χ p`, `hch : χ.IsChartOf P₁.cells`, `hD : ¬ IsRibbon χ.D`,
`hS : P₁.schur = P₂.schur`, and `D : EnterBoardData (Prof.span P₁) w p` (`D.LF = properPaddedInverse P₁`,
`D.LH = castBoard P₂ hspan`), when the first rows of the two source heads at `1 * p` vanish above
`0` and differ at `(0, 0)`:

1. `enter_source_cuts_and_heights` supplies `2 < M`, the source cuts at `0, p, (M - 1) p, M p`,
   outer heights, and mate terminal cuts.
2. `source_caps_unit_of_cuts` gives `CapStarts eF 1 p w 1`, `hN`, and balanced cuts on `D.LF`.
3. `head_diag_unit` shows that the `(0, 0)` entry of each head at `1 * p` equals its unit
   indicator at `1 * p`, so `L_F(0, 0) ≠ L_F^T(0, 0)` means `1 * p` is a unit start in exactly
   one of the two reads of the source.
4. Hence on `[0, w]`, the source unit start sets `(startsColor eF 1).filter (· < w + 1)` and
   `(startsColor (turnPair eF) 1).filter (· < w + 1)` omit `0`, lie in `[0, w]`, reflect into
   each other on `(0, w)` (`initial_shape_unit`), and contain `w` in exactly one of them.
   `source_cap_total_and_split` gives the source total `2 m' + 1` and the split lower bound at
   `m' + 1`.
5. `common_G` and `first_degree_enum_mate_unit` (with `prodCoeff_gOf`) give
   `mate_Ioo_card_le_of_first_degree`: each mate initial list has at most `m'` unit starts in
   `(0, w)`.
6. `window_unit_count_common` on `[0, w]` gives the mate total `2 m' + 1`.
7. `source_terminal_row0_vanish` and `mate_terminal_row0_vanish` (at `d = 0`) show that the
   first rows of both source and mate terminal heads at `M * p` vanish above `0`.
   Evaluating `common_P_sum` at `M * p` entry `(0, 0)` (where `mulMat w u * L * mulMat w v` at
   `(0, 0)` equals `L 0 0` since `u, v` are lower-triangular with constant coeff `1` and row `0`
   of `L` vanishes above `0`) gives `L_H^+(M p, M p) + L_H^-(M p, M p) = L_F^+(M p, M p) +
   L_F^-(M p, M p) = 1`, so `M * p` is a unit start in exactly one mate terminal read, hence
   `w` lies in exactly one mate initial unit start set (`startsUnit_turn_iff`).
8. `totals_of_counts` concludes `((Ioo 0 w).filter (· ∈ startsColor e 1)).card =
   ((Ioo 0 w).filter (· ∈ startsColor (turnPair e) 1)).card`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows PowerSeries Matrix Finset

/-- For lower-triangular gauges with constant coefficient `1` and a `HeadBoard w` whose row `0`
vanishes above `0`, entry `(0, 0)` of the gauged matrix equals `H.L 0 0`. -/
theorem gauged_entry00_of_row0_zero {w : ℕ} (H : HeadBoard w) (u v : LambdaField⟦X⟧)
    (hu : constantCoeff u = 1) (hv : constantCoeff v = 1)
    (hrow : ∀ y : Fin (w + 1), 0 < (y : ℕ) → H.L 0 y = 0) :
    (mulMat w u * H.L * mulMat w v) 0 0 = H.L 0 0 := by
  have h1 : (mulMat w u * H.L * mulMat w v) 0 0 =
      dDiag (mulMat w u * H.L * mulMat w v) 0 0 := by
    unfold dDiag; rw [dif_pos (by omega)]; rfl
  have h2 := gauge_row0 u v hu hv 0 H.L hrow
  have h3 : dDiag H.L 0 0 = H.L 0 0 := by
    unfold dDiag; rw [dif_pos (by omega)]; rfl
  rw [h1, h2, h3]

set_option maxHeartbeats 3200000 in
/-- **`HTotU P₁ P₂ hspan p w` unconditionally for a chart source with nonribbon outer and a
Schur mate.** -/
theorem htotU_of_chart {r p w : ℕ} {P₁ P₂ : Profile (r + 1)} {χ : Chart}
    (hχp : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf P₁.cells) (hD : ¬ IsRibbon χ.D)
    (hwid : χ.ω.width = w) (hS : P₁.schur = P₂.schur) (hspan : Prof.span P₂ = Prof.span P₁)
    (hwpos : 0 < w) :
    HTotU P₁ P₂ hspan p w := by
  classical
  intro D hLF hLH eF heF hwF' e he hweak hrows hdiff0
  have hc : 1 ≤ w := hwpos
  have hsp : SkewGluing.span P₁.cells = SkewGluing.span P₂.cells :=
    span_eq_of_cellSchur_eq P₁.isConnectedSkew_cells P₂.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
  have hpos : 0 < SkewGluing.span P₁.cells := by
    have := P₁.isConnectedSkew_cells
    have h := span_eq_of_isConnectedSkew this
    have h2 := minContent_le (maxContent_mem this.2.1)
    omega
  set Lp : ℕ+ := ⟨SkewGluing.span P₁.cells, hpos⟩ with hLpdef
  have hχF := chi_eq_schur_div_pderiv P₁ Lp rfl
  obtain ⟨-, -, -, -, -, hχH⟩ := board_of_profile P₂ Lp hsp (Prof.span P₁) hspan
  have hχ' : coeff (Prof.span P₁) (valueV (Prof.span P₁) D.LF jtSeries) =
      coeff (Prof.span P₁) (valueV (Prof.span P₁) D.LH jtSeries) := by
    rw [hLF, hLH]
    dsimp only [castBoard]
    rw [hχF, hχH, hS]
  have hrS : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow heF hwF' D.hF D.hws D.cF1 D.cF2).L 0 y = 0 :=
    fun y hy => (hrows y hy).1
  have hrT : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF')
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 y = 0 :=
    fun y hy => (hrows y hy).2
  -- Step 1: source cuts, outer heights, and terminal cuts
  obtain ⟨hM3, hspP1, cutsF, cutsG, hjh, hjhR, hLH_Mp, hLH_Mpw, haLH_Mp, haLH_Mpw⟩ :=
    enter_source_cuts_and_heights hχp hch hD hwid hS hspan D hLF hLH
  set M := span χ.D with hMdef
  have hFsrc : IsPaddedInverse (mulMat (Prof.span P₁) jtSeries) (Prof.properPaddedInverse P₁)
      D.CF D.IF := by rw [← hLF]; exact D.hF
  have hFsrc' := (board_antiT D.hF D.h0F D.hlastF).1
  have hHmate' := (board_antiT D.hH D.h0H D.hlastH).1
  have heFT := turnPair_mono eF heF
  have hwFT := turnPair_weak eF hwF'
  have heHT := turnPair_mono e he
  have hwHT := turnPair_weak e hweak
  -- Step 2: unit caps of the source
  have hrS' : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      Operators.blk (Prof.properPaddedInverse P₁) (1 * p) (1 * p) (w + 1) 0 y = 0 := by
    intro y hy
    have h := hrS y hy
    change Operators.blk D.LF p p (w + 1) 0 y = 0 at h
    rwa [one_mul, ← hLF]
  have hrT' : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      Operators.blk (antiT (Prof.properPaddedInverse P₁)) (1 * p) (1 * p) (w + 1) 0 y = 0 := by
    intro y hy
    have h := hrT y hy
    change Operators.blk (antiT D.LF) p p (w + 1) 0 y = 0 at h
    rwa [one_mul, ← hLF]
  have hcorner : ∀ t, 1 ≤ t → t < M → (t = 1 ∨ t = M - 1) →
      Operators.blk (Prof.properPaddedInverse P₁) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 := by
    rw [hwid]
    intro t _ _ hc
    rcases hc with rfl | rfl
    · exact hrS' (Fin.last w) (by simp; omega)
    · have h := hrT' (Fin.last w) (by simp; omega)
      have e1 : (M - 1) * p + (w + 1) + 1 * p = Prof.span P₁ + 1 := by
        have : M * p = (M - 1) * p + p := by rw [← Nat.succ_mul]; congr 1; omega
        omega
      rwa [Operators.blk_antiT (Prof.properPaddedInverse P₁) e1, antiT_apply, Fin.rev_last,
        Fin.rev_zero] at h
  have hmaxP : ∀ d', 0 < d' → d' ≤ χ.ω.width →
      ¬ ReadSig (Prof.properPaddedInverse P₁) (1 * p) d' := by
    rw [hwid]
    intro d' hd1 hd2
    rw [one_mul, ← hLF]
    exact not_readSig_of_row0_zero heF hwF' D.hF D.hws D.cF1 D.cF2 hrS d' hd1 hd2
  have hmaxT : ∀ d', 0 < d' → d' ≤ χ.ω.width →
      ¬ ReadSig (antiT (Prof.properPaddedInverse P₁)) (1 * p) d' := by
    rw [hwid]
    intro d' hd1 hd2
    rw [one_mul, ← hLF]
    exact not_readSig_of_row0_zero heFT hwFT hFsrc' D.hws D.cG1 D.cG2 hrT d' hd1 hd2
  obtain ⟨hcaps, hN, hcutM⟩ := Operators.source_caps_unit_of_cuts hχp hch P₁ 0
    (SkewGluing.translate_zero).symm (by rw [hwid]; exact hwpos) hM3 hFsrc eF heF hwF'
    hjh hjhR
    (fun i hi hc => by rw [hwid]; exact cutsF i hi hc)
    (fun i hi hc => by rw [hwid]; exact cutsG i hi hc)
    hcorner hmaxP hmaxT
  rw [hwid] at hcaps hN
  -- Step 3: `head_diag_unit` gives `1 * p` in exactly one of `startsColor eF 1`, `startsColor (turnPair eF) 1`
  have hd_FP := head_diag_unit (HeadBoard.ofWindow heF hwF' D.hF D.hws D.cF1 D.cF2) 0 hrS
  have hd_FM := head_diag_unit (HeadBoard.ofWindow heFT hwFT hFsrc' D.hws D.cG1 D.cG2) 0 hrT
  have hw0_FP : (0 : ℕ) ∈ startsColor (HeadBoard.ofWindow heF hwF' D.hF D.hws D.cF1 D.cF2).e 1 ↔
      1 * p ∈ startsColor eF 1 := by
    have := ofWindow_startUnit heF hwF' D.hF D.hws D.cF1 D.cF2 0
    simpa [one_mul, add_zero] using this
  have hw0_FM : (0 : ℕ) ∈ startsColor (HeadBoard.ofWindow heFT hwFT hFsrc' D.hws D.cG1 D.cG2).e 1 ↔
      1 * p ∈ startsColor (turnPair eF) 1 := by
    have := ofWindow_startUnit heFT hwFT hFsrc' D.hws D.cG1 D.cG2 0
    simpa [one_mul, add_zero] using this
  have h1p_xor : (1 * p ∈ startsColor eF 1 ∧ 1 * p ∉ startsColor (turnPair eF) 1) ∨
      (1 * p ∉ startsColor eF 1 ∧ 1 * p ∈ startsColor (turnPair eF) 1) := by
    rw [← hw0_FP, ← hw0_FM]
    by_cases h1 : (0 : ℕ) ∈ startsColor (HeadBoard.ofWindow heF hwF' D.hF D.hws D.cF1 D.cF2).e 1 <;>
      by_cases h2 : (0 : ℕ) ∈ startsColor (HeadBoard.ofWindow heFT hwFT hFsrc' D.hws D.cG1 D.cG2).e 1
    · exfalso; apply hdiff0; rw [hd_FP, hd_FM]; simp [h1, h2]
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exfalso; apply hdiff0; rw [hd_FP, hd_FM]; simp [h1, h2]
  -- Initial start sets of the source and the mate
  have hw0le : 0 + (w + 1) ≤ Prof.span P₁ + 1 := by have := D.hws; omega
  have hF_c0 : IsCut D.LF 0 := Strip.isCut_zero' D.LF
  have hF_cw : IsCut D.LF (0 + (w + 1)) := by simpa using D.cF0
  have hFT_c0 : IsCut (antiT D.LF) 0 := Strip.isCut_zero' (antiT D.LF)
  have hFT_cw : IsCut (antiT D.LF) (0 + (w + 1)) := by simpa using D.cG0
  have hH_c0 : IsCut D.LH 0 := Strip.isCut_zero' D.LH
  have hH_cw : IsCut D.LH (0 + (w + 1)) := by simpa using D.cH0
  have hHT_c0 : IsCut (antiT D.LH) 0 := Strip.isCut_zero' (antiT D.LH)
  have hHT_cw : IsCut (antiT D.LH) (0 + (w + 1)) := by simpa using D.cK0
  have h0F' := (board_antiT D.hF D.h0F D.hlastF).2.1
  have h0H' := (board_antiT D.hH D.h0H D.hlastH).2.1
  have hnot0_of_cut0 : ∀ {C' I' : Finset (Fin (Prof.span P₁ + 1))} (e' : C' ≃ I'),
      (0 : Fin (Prof.span P₁ + 1)) ∉ C' → 0 ∉ startsColor e' 1 := by
    intro C' I' e' h0C hmem
    obtain ⟨c', -, hc'⟩ := (mem_startsColor e' 1 0).mp hmem
    exact h0C (by rw [show (0 : Fin (Prof.span P₁ + 1)) = c'.1 from Fin.ext hc'.symm]; exact c'.2)
  have hF0not0 : 0 ∉ startsColor eF 1 := hnot0_of_cut0 eF D.h0F
  have hFT0not0 : 0 ∉ startsColor (turnPair eF) 1 := hnot0_of_cut0 (turnPair eF) h0F'
  have hH0not0 : 0 ∉ startsColor e 1 := hnot0_of_cut0 e D.h0H
  have hHT0not0 : 0 ∉ startsColor (turnPair e) 1 := hnot0_of_cut0 (turnPair e) h0H'
  have hle_w : ∀ {C' I' : Finset (Fin (Prof.span P₁ + 1))} (e' : C' ≃ I'),
      ∀ x ∈ startsColor e' 1, x < w + 1 → x ≤ w := fun _ _ _ hx => by omega
  have href_F : ∀ a, 0 < a → a < w → (a ∈ startsColor eF 1 ↔ w - a ∈ startsColor (turnPair eF) 1) :=
    fun a ha haw => initial_shape_unit heF hwF' hspP1 (by omega)
      (by simpa [hLF] using hcutM) hcaps.1 hcaps.2 hN ha haw
  have hMp_eq : M * p = 1 * p + (M - 1) * p := by
    rw [← Nat.add_mul]; congr 1; omega
  have hone_F : (w ∈ startsColor eF 1 ∧ w ∉ startsColor (turnPair eF) 1) ∨
      (w ∉ startsColor eF 1 ∧ w ∈ startsColor (turnPair eF) 1) := by
    have h_turn_w : 1 * p ∈ startsColor (turnPair eF) 1 ↔ w ∈ startsColor eF 1 := by
      have h := Ribbon.Homog.turn_indicator_unit heF hwF' (i := 1) (j := M - 1) (p := p) (w := w)
        (by rw [hspP1, hMp_eq]) (by simpa [hLF] using hcutM) (l := 0) (Nat.zero_le _)
      simp only [add_zero, Nat.sub_zero] at h
      rw [h, and_iff_right (Nat.zero_le _)]
      change (span χ.D - 1) * p + w ∈ startsColor eF 1 ↔ w ∈ startsColor eF 1
      rw [hN w (le_refl _), hcaps.1 w (le_refl _)]
      exact (and_iff_right hwpos.ne').symm
    have h_plain_w : 1 * p ∈ startsColor eF 1 ↔ w ∈ startsColor (turnPair eF) 1 := by
      have h := Ribbon.Homog.turn_indicator_unit heF hwF' (i := 1) (j := M - 1) (p := p) (w := w)
        (by rw [hspP1, hMp_eq]) (by simpa [hLF] using hcutM) (l := w) (le_refl _)
      simp only [Nat.sub_self, add_zero, le_rfl, true_and] at h
      have h0N := hN 0 (Nat.zero_le _)
      simp only [add_zero] at h0N
      rw [hcaps.2 w (le_refl _), and_iff_right hwpos.ne', h]
      change 1 * p ∈ startsColor eF 1 ↔ (span χ.D - 1) * p ∈ startsColor eF 1
      exact h0N.symm
    rcases h1p_xor with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exact Or.inr ⟨fun hm => hB (h_turn_w.mpr hm), h_plain_w.mp hA⟩
    · exact Or.inl ⟨h_turn_w.mp hB, fun hm => hA (h_plain_w.mpr hm)⟩
  -- Step 4 & 5: `first_degree_enum_mate_unit` and `mate_Ioo_card_le_of_first_degree`
  have hH0ne : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hcomm' := common_G D.hF D.hH D.hlastF D.hlastH hH0ne hχ'
    (exists_letter_derivation (Prof.span P₁))
  have hG : ∀ d', d' ≤ Prof.span P₁ →
      Ribbon.prodCoeff (fun p => Ribbon.Homog.iotaInfField (coeff p (unitU (Prof.span P₁) D.LF jtSeries)))
        (fun p => Ribbon.Homog.iotaInfField (coeff p (unitU (Prof.span P₁) (antiT D.LF) jtSeries))) d' =
      Ribbon.prodCoeff (fun p => Ribbon.Homog.iotaInfField (coeff p (unitU (Prof.span P₁) D.LH jtSeries)))
        (fun p => Ribbon.Homog.iotaInfField (coeff p (unitU (Prof.span P₁) (antiT D.LH) jtSeries))) d' := fun d' hd' => by
    rw [prodCoeff_gOf, prodCoeff_gOf, hcomm' d' hd']
  obtain ⟨q, q', q₃, q₄, x, x', x₃, x₄, hEx, hEx', hEx₃, hEx₄, hx0, hx0', hx03, hx04, hfd⟩ :=
    Ribbon.Homog.first_degree_enum_mate_unit heF hwF' D.h0F heFT hwFT h0F' he hweak D.h0H
      heHT hwHT h0H' D.hF hFsrc' D.hH hHmate' hG
  set m' := ((Ioo 0 w).filter (· ∈ startsColor eF 1)).card with hm'def
  obtain ⟨hsumF, hsrc_split⟩ := source_cap_total_and_split hc (le_refl w) hF0not0 hFT0not0
    (hle_w eF) (hle_w (turnPair eF)) href_F hone_F hEx hEx' hx0 hx0'
  have hcm : w ≤ Prof.span P₁ := by
    have := Nat.mul_le_mul_right p (show 1 ≤ M by omega)
    have := hχp.span_data hch
    omega
  obtain ⟨hAm, hBm⟩ := mate_Ioo_card_le_of_first_degree hcm hH0not0 hHT0not0 hEx₃ hEx₄ hx03 hx04
    hsrc_split hfd
  -- Step 6: `window_unit_count_common` on `[0, w]` gives the mate total `2 * m' + 1`
  have cut0 : ∀ (L' : Matrix (Fin (Prof.span P₁ + 1)) (Fin (Prof.span P₁ + 1)) LambdaField),
      IsCut L' 0 := fun L' k l hk _ => absurd hk (Nat.not_lt_zero _)
  have key0 := Ribbon.Homog.window_unit_count_common (a := 0) (w := w) D.hF D.hH D.h0F D.h0H
    D.hlastF D.hlastH hχ' hw0le (cut0 _) (by simpa using D.cF0) (cut0 _) (by simpa using D.cG0)
    (cut0 _) (by simpa using D.cH0) (cut0 _) (by simpa using D.cK0)
    eF heF hwF' (turnPair eF) heFT hwFT e he hweak (turnPair e) heHT hwHT
  have b0 : ∀ {C' I' : Finset (Fin (Prof.span P₁ + 1))} (e' : C' ≃ I') (c' : C'),
      ((c' : Fin (Prof.span P₁ + 1)) : ℕ) < 0 → ((e' c' : Fin (Prof.span P₁ + 1)) : ℕ) < 0 :=
    fun _ _ h => absurd h (Nat.not_lt_zero _)
  rw [card_winColorBlocks_eq eF (b0 eF) 1, card_winColorBlocks_eq (turnPair eF) (b0 _) 1,
    card_winColorBlocks_eq e (b0 e) 1, card_winColorBlocks_eq (turnPair e) (b0 _) 1] at key0
  have hfilt : ∀ (S : Finset ℕ), (S.filter fun t => 0 ≤ t ∧ t < 0 + (w + 1)) =
      S.filter (· < w + 1) := fun S => by
    ext t; simp only [mem_filter]
    exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, by omega⟩, fun ⟨h1, h3⟩ => ⟨h1, Nat.zero_le _, by omega⟩⟩
  simp only [hfilt] at key0
  have hsum : ((startsColor e 1).filter (· < w + 1)).card +
      ((startsColor (turnPair e) 1).filter (· < w + 1)).card = 2 * m' + 1 := by
    rw [← key0, hsumF]
  -- Step 7: `hone` on the mate via `source_terminal_row0_vanish`, `mate_terminal_row0_vanish`,
  -- `common_P_sum` at `(M * p, M * p)` entry `(0, 0)`, and `head_diag_unit`
  have hwT : M * p + (w + 1) ≤ Prof.span P₁ + 1 := by omega
  have hterm_src := source_terminal_row0_vanish hχp hch hwid hwpos hM3 hspP1 cutsF cutsG hrS' hrT'
    hwpos
  have hLF_Mp : IsCut D.LF (M * p) := by rw [hLF]; exact (cutsF M le_rfl (by omega)).1
  have hLF_Mpw : IsCut D.LF (M * p + (w + 1)) := by rw [hLF]; exact (cutsF M le_rfl (by omega)).2
  have haLF_Mp : IsCut (antiT D.LF) (M * p) := by rw [hLF]; exact (cutsG M le_rfl (by omega)).1
  have haLF_Mpw : IsCut (antiT D.LF) (M * p + (w + 1)) := by
    rw [hLF]; exact (cutsG M le_rfl (by omega)).2
  have hterm_src_P : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow heF hwF' D.hF hwT hLF_Mp hLF_Mpw).L 0 y = 0 := fun y hy => by
    change Operators.blk D.LF (M * p) (M * p) (w + 1) 0 y = 0
    rw [hLF]; exact (hterm_src y hy).1
  have hterm_src_M : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow heFT hwFT hFsrc' hwT haLF_Mp haLF_Mpw).L 0 y = 0 := fun y hy => by
    change Operators.blk (antiT D.LF) (M * p) (M * p) (w + 1) 0 y = 0
    rw [hLF]; exact (hterm_src y hy).2
  obtain ⟨hterm_mate_P, hterm_mate_M⟩ := mate_terminal_row0_vanish he hweak D.hH D.h0H D.hlastH
    heF hwF' D.hF D.h0F D.hlastF hχ' hwT hLH_Mp hLH_Mpw haLH_Mp haLH_Mpw hLF_Mp hLF_Mpw haLF_Mp
    haLF_Mpw hterm_src_P hterm_src_M
  have hP_Mp := common_P_sum D.hF D.hH D.h0F D.h0H D.hlastF D.hlastH hH0ne hχ'
    (exists_letter_derivation (Prof.span P₁)) (exists_variation (Prof.span P₁))
  have hblk_Mp : Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) (M * p) (M * p) (w + 1) +
      Operators.blk (projOp (Prof.span P₁) (antiT D.LH) jtSeries) (M * p) (M * p) (w + 1) =
      Operators.blk (projOp (Prof.span P₁) D.LF jtSeries) (M * p) (M * p) (w + 1) +
      Operators.blk (projOp (Prof.span P₁) (antiT D.LF) jtSeries) (M * p) (M * p) (w + 1) := by
    rw [← blk_add, ← blk_add, hP_Mp]
  have h00_eq := congrFun (congrFun hblk_Mp 0) 0
  simp only [Matrix.add_apply] at h00_eq
  rw [projOp_head he hweak D.hH D.h0H hwT hLH_Mp hLH_Mpw,
    projOp_head heHT hwHT hHmate' h0H' hwT haLH_Mp haLH_Mpw,
    projOp_head heF hwF' D.hF D.h0F hwT hLF_Mp hLF_Mpw,
    projOp_head heFT hwFT hFsrc' h0F' hwT haLF_Mp haLF_Mpw] at h00_eq
  rw [gauged_entry00_of_row0_zero _ _ _ (gauge_inv_const D.hH D.h0H) (valueV_const D.hH D.h0H)
      hterm_mate_P,
    gauged_entry00_of_row0_zero _ _ _ (gauge_inv_const hHmate' h0H') (valueV_const hHmate' h0H')
      hterm_mate_M,
    gauged_entry00_of_row0_zero _ _ _ (gauge_inv_const D.hF D.h0F) (valueV_const D.hF D.h0F)
      hterm_src_P,
    gauged_entry00_of_row0_zero _ _ _ (gauge_inv_const hFsrc' h0F') (valueV_const hFsrc' h0F')
      hterm_src_M] at h00_eq
  rw [head_diag_unit _ 0 hterm_mate_P, head_diag_unit _ 0 hterm_mate_M,
    head_diag_unit _ 0 hterm_src_P, head_diag_unit _ 0 hterm_src_M] at h00_eq
  simp only [Fin.val_zero] at h00_eq
  -- Connect `(0 : ℕ) ∈ startsColor (HeadBoard.ofWindow ...).e 1` at `M * p` to `w ∈ startsColor (turnPair ...) 1`
  have hturn_w : ∀ {C' I' : Finset (Fin (Prof.span P₁ + 1))} (e' : C' ≃ I')
      (he' : ∀ c₁ c₂ : C', ((c₁ : Fin (Prof.span P₁ + 1)) : ℕ) < (c₂ : Fin (Prof.span P₁ + 1)) →
        ((e' c₁ : Fin (Prof.span P₁ + 1)) : ℕ) < ((e' c₂ : Fin (Prof.span P₁ + 1)) : ℕ))
      (hw' : ∀ c₁ : C', ((c₁ : Fin (Prof.span P₁ + 1)) : ℕ) ≤ ((e' c₁ : Fin (Prof.span P₁ + 1)) : ℕ))
      {L' : Matrix (Fin (Prof.span P₁ + 1)) (Fin (Prof.span P₁ + 1)) LambdaField}
      (hL' : IsPaddedInverse (mulMat (Prof.span P₁) jtSeries) L' C' I')
      (cMp : IsCut L' (M * p)) (cMpw : IsCut L' (M * p + (w + 1))),
      (0 : ℕ) ∈ startsColor (HeadBoard.ofWindow he' hw' hL' hwT cMp cMpw).e 1 ↔
        w ∈ startsColor (turnPair e') 1 := fun {C' I'} e' he' hw' {L'} hL' cMp cMpw => by
    have h1 := ofWindow_startUnit he' hw' hL' hwT cMp cMpw 0
    rw [add_zero] at h1
    rw [h1, and_iff_left (Nat.zero_lt_succ _), Ribbon.Homog.startsUnit_turn_iff he' hw']
    constructor
    · intro hmem
      exact ⟨M * p, hmem, by omega, by omega⟩
    · rintro ⟨a, ha, had, hac⟩
      have : a = M * p := by omega
      rwa [← this]
  have hturn_w_rev : ∀ {C' I' : Finset (Fin (Prof.span P₁ + 1))} (e' : C' ≃ I')
      (he' : ∀ c₁ c₂ : C', ((c₁ : Fin (Prof.span P₁ + 1)) : ℕ) < (c₂ : Fin (Prof.span P₁ + 1)) →
        ((e' c₁ : Fin (Prof.span P₁ + 1)) : ℕ) < ((e' c₂ : Fin (Prof.span P₁ + 1)) : ℕ))
      (hw' : ∀ c₁ : C', ((c₁ : Fin (Prof.span P₁ + 1)) : ℕ) ≤ ((e' c₁ : Fin (Prof.span P₁ + 1)) : ℕ))
      {L' : Matrix (Fin (Prof.span P₁ + 1)) (Fin (Prof.span P₁ + 1)) LambdaField}
      (hL' : IsPaddedInverse (mulMat (Prof.span P₁) jtSeries) (antiT L')
        (I'.map Fin.revPerm.toEmbedding) (C'.map Fin.revPerm.toEmbedding))
      (cMp : IsCut (antiT L') (M * p)) (cMpw : IsCut (antiT L') (M * p + (w + 1))),
      (0 : ℕ) ∈ startsColor (HeadBoard.ofWindow (turnPair_mono e' he') (turnPair_weak e' hw') hL'
        hwT cMp cMpw).e 1 ↔ w ∈ startsColor e' 1 := fun {C' I'} e' he' hw' {L'} hL' cMp cMpw => by
    have h1 := ofWindow_startUnit (turnPair_mono e' he') (turnPair_weak e' hw') hL' hwT cMp cMpw 0
    rw [add_zero] at h1
    rw [h1, and_iff_left (Nat.zero_lt_succ _), Ribbon.Homog.startsUnit_turn_iff he' hw']
    constructor
    · rintro ⟨a, ha, had, haeq⟩
      have : a = w := by omega
      rwa [← this]
    · intro hmem
      exact ⟨w, hmem, by omega, by omega⟩
  have hst_FP := hturn_w eF heF hwF' D.hF hLF_Mp hLF_Mpw
  have hst_FM := hturn_w_rev eF heF hwF' hFsrc' haLF_Mp haLF_Mpw
  have hst_HP := hturn_w e he hweak D.hH hLH_Mp hLH_Mpw
  have hst_HM := hturn_w_rev e he hweak hHmate' haLH_Mp haLH_Mpw
  -- `h00_eq` in `LambdaField` forces the mate's sum of unit indicators at `M * p` to equal `1`
  have hone_term :
      ((0 : ℕ) ∈ startsColor (HeadBoard.ofWindow he hweak D.hH hwT hLH_Mp hLH_Mpw).e 1 ∧
        (0 : ℕ) ∉ startsColor (HeadBoard.ofWindow heHT hwHT hHmate' hwT haLH_Mp haLH_Mpw).e 1) ∨
      ((0 : ℕ) ∉ startsColor (HeadBoard.ofWindow he hweak D.hH hwT hLH_Mp hLH_Mpw).e 1 ∧
        (0 : ℕ) ∈ startsColor (HeadBoard.ofWindow heHT hwHT hHmate' hwT haLH_Mp haLH_Mpw).e 1) := by
    have hrhs_xor :
        ((0 : ℕ) ∈ startsColor (HeadBoard.ofWindow heF hwF' D.hF hwT hLF_Mp hLF_Mpw).e 1 ∧
          (0 : ℕ) ∉ startsColor (HeadBoard.ofWindow heFT hwFT hFsrc' hwT haLF_Mp haLF_Mpw).e 1) ∨
        ((0 : ℕ) ∉ startsColor (HeadBoard.ofWindow heF hwF' D.hF hwT hLF_Mp hLF_Mpw).e 1 ∧
          (0 : ℕ) ∈ startsColor (HeadBoard.ofWindow heFT hwFT hFsrc' hwT haLF_Mp haLF_Mpw).e 1) := by
      rcases hone_F with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · exact Or.inr ⟨fun hm => hB (hst_FP.mp hm), hst_FM.mpr hA⟩
      · exact Or.inl ⟨hst_FP.mpr hB, fun hm => hA (hst_FM.mp hm)⟩
    by_cases hP : (0 : ℕ) ∈
        startsColor (HeadBoard.ofWindow he hweak D.hH hwT hLH_Mp hLH_Mpw).e 1 <;>
      by_cases hM : (0 : ℕ) ∈
        startsColor (HeadBoard.ofWindow heHT hwHT hHmate' hwT haLH_Mp haLH_Mpw).e 1
    · exfalso
      rcases hrhs_xor with ⟨hFP, hFM⟩ | ⟨hFP, hFM⟩ <;>
        simp only [hP, hM, hFP, hFM, ite_true, ite_false, add_zero, zero_add] at h00_eq <;>
        norm_num at h00_eq
    · exact Or.inl ⟨hP, hM⟩
    · exact Or.inr ⟨hP, hM⟩
    · exfalso
      rcases hrhs_xor with ⟨hFP, hFM⟩ | ⟨hFP, hFM⟩ <;>
        simp only [hP, hM, hFP, hFM, ite_true, ite_false, add_zero, zero_add] at h00_eq <;>
        norm_num at h00_eq
  have hone : (w ∈ startsColor e 1 ∧ w ∉ startsColor (turnPair e) 1) ∨
      (w ∉ startsColor e 1 ∧ w ∈ startsColor (turnPair e) 1) := by
    rcases hone_term with ⟨hP, hM⟩ | ⟨hP, hM⟩
    · exact Or.inr ⟨fun hm => hM (hst_HM.mpr hm), hst_HP.mp hP⟩
    · exact Or.inl ⟨hst_HM.mp hM, fun hm => hP (hst_HP.mpr hm)⟩
  -- Step 8: conclude via `totals_of_counts`
  have key := totals_of_counts (A := (startsColor e 1).filter (· < w + 1))
    (B := (startsColor (turnPair e) 1).filter (· < w + 1)) (c := w) (m := m') hc
    (fun h => hH0not0 (mem_filter.mp h).1) (fun h => hHT0not0 (mem_filter.mp h).1)
    (fun a ha => hle_w e a (mem_filter.mp ha).1 (mem_filter.mp ha).2)
    (fun b hb => hle_w (turnPair e) b (mem_filter.mp hb).1 (mem_filter.mp hb).2)
    (by
      rcases hone with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨mem_filter.mpr ⟨h1, by omega⟩, fun h => h2 (mem_filter.mp h).1⟩
      · exact Or.inr ⟨fun h => h1 (mem_filter.mp h).1, mem_filter.mpr ⟨h2, by omega⟩⟩)
    hsum
    (by
      have : (Ioo 0 w).filter (· ∈ (startsColor e 1).filter (· < w + 1)) =
          (Ioo 0 w).filter (· ∈ startsColor e 1) := by
        ext t; simp only [mem_filter, mem_Ioo]
        exact ⟨fun ⟨h, h2, _⟩ => ⟨h, h2⟩, fun ⟨h, h2⟩ => ⟨h, h2, by omega⟩⟩
      rw [this]; exact hAm)
    (by
      have : (Ioo 0 w).filter (· ∈ (startsColor (turnPair e) 1).filter (· < w + 1)) =
          (Ioo 0 w).filter (· ∈ startsColor (turnPair e) 1) := by
        ext t; simp only [mem_filter, mem_Ioo]
        exact ⟨fun ⟨h, h2, _⟩ => ⟨h, h2⟩, fun ⟨h, h2⟩ => ⟨h, h2, by omega⟩⟩
      rw [this]; exact hBm)
  have e1 : (Ioo 0 w).filter (· ∈ (startsColor e 1).filter (· < w + 1)) =
      (Ioo 0 w).filter (· ∈ startsColor e 1) := by
    ext t; simp only [mem_filter, mem_Ioo]
    exact ⟨fun ⟨h, h2, _⟩ => ⟨h, h2⟩, fun ⟨h, h2⟩ => ⟨h, h2, by omega⟩⟩
  have e2 : (Ioo 0 w).filter (· ∈ (startsColor (turnPair e) 1).filter (· < w + 1)) =
      (Ioo 0 w).filter (· ∈ startsColor (turnPair e) 1) := by
    ext t; simp only [mem_filter, mem_Ioo]
    exact ⟨fun ⟨h, h2, _⟩ => ⟨h, h2⟩, fun ⟨h, h2⟩ => ⟨h, h2, by omega⟩⟩
  rwa [e1, e2] at key

end SkewRestorationClock.Cell
