/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TotalsColor.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.TotalsThreshold
import SkewRestorationClock.Cell.TotalsSource
import SkewRestorationClock.Cell.UniqTotalsEnter
import SkewRestorationClock.Cell.UniqCellCounts
import SkewRestorationClock.Ribbon.FirstDegreeMate

/-!
# `HTot` (`MateTotals` at `d > 0`) unconditionally in the cell setting

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`) and «Heads» (`lem:unique-end`) for positive-span colors `0 < d < w`,
without any word equality `WordsFL` or `FirstWords`:

Under `hχp : IsProperLegalOfPitch χ p`, `hch : χ.IsChartOf P₁.cells`, `hD : ¬ IsRibbon χ.D`,
`hS : P₁.schur = P₂.schur`, and `D : EnterBoardData (Prof.span P₁) w p` (`D.LF = properPaddedInverse P₁`,
`D.LH = castBoard P₂ hspan`), let `E : PoleExp` have span `d` (`0 < d`), with the source first
heads starting `E.s` at local `0` once in total and both source first rows vanishing above `d`:

1. For `c = 0` (`c + d = w`), `Ioo 0 0 = ∅` and `MateTotals` holds trivially.
2. For `1 ≤ c`, `enter_source_cuts_and_heights` supplies the source cuts at `0, p, (M-1)p, M p`
   and outer heights; `source_caps_of_cuts` gives `CapStarts eF E.s p w 1`, `hN`, and balanced cuts.
3. On `[0, w]`, the two source initial start sets `(startsColor eF E.s).filter (· < w + 1)` and
   `(startsColor (turnPair eF) E.s).filter (· < w + 1)` omit `0`, lie in `[0, c]`, reflect into
   each other on `(0, c)` (`initial_shape_of_caps`), and have `c` in exactly one of them (`hsum0`
   at `1 * p`, `turn_indicator`, and `CapStarts`). Hence `source_cap_total_and_split` gives their
   total `2 m' + 1` and the split lower bound `c ≤ x i + x' j` at `i + j = m' + 1`.
4. `common_G` and `first_degree_enum_mate` give `mate_Ioo_card_le_of_first_degree`: each mate
   initial list has at most `m'` starts in `(0, c)`.
5. `window_color_count_common` on `[0, w]` gives the mate total `2 m' + 1`.
6. `source_terminal_row0_vanish` and `mate_terminal_row0_vanish` show that both mate terminal
   first rows at `M * p` vanish above `d`, and `start_sum_blocks` at `M * p` (with
   `startsColor_turn_iff`) shows that `c` lies in exactly one of the mate initial start sets.
7. `mateTotals_of_counts` concludes `((Ioo 0 c).filter (· ∈ startsColor e E.s)).card =
   ((Ioo 0 c).filter (· ∈ startsColor (turnPair e) E.s)).card`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows PowerSeries Matrix Finset

set_option maxHeartbeats 3200000 in
/-- **`HTot P₁ P₂ hspan p w` unconditionally for a chart source with nonribbon outer and a
Schur mate.** -/
theorem htot_of_chart {r p w : ℕ} {P₁ P₂ : Profile (r + 1)} {χ : Chart}
    (hχp : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf P₁.cells) (hD : ¬ IsRibbon χ.D)
    (hwid : χ.ω.width = w) (hS : P₁.schur = P₂.schur) (hspan : Prof.span P₂ = Prof.span P₁) :
    HTot P₁ P₂ hspan p w := by
  classical
  intro D hLF hLH eF heF hwF' d c hd hcd e he hweak E hE hsum0 hrows
  by_cases hc0 : c = 0
  · subst hc0; simp
  have hc : 1 ≤ c := Nat.pos_of_ne_zero hc0
  have hdw : d < w := by omega
  have hw0 : 0 < w := by omega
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
  have hrS : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow heF hwF' D.hF D.hws D.cF1 D.cF2).L 0 y = 0 :=
    fun y hy => (hrows y hy).1
  have hrT : ∀ y : Fin (w + 1), d < (y : ℕ) →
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
  -- Step 2: `ColorSpan E.s d` and source caps
  have hstart : p + 0 ∈ startsColor eF E.s ∨ p + 0 ∈ startsColor (turnPair eF) E.s := by
    have c1 := headBoard_start_cases (HeadBoard.ofWindow heF hwF' D.hF D.hws D.cF1 D.cF2) E.s 0
    have c2 := headBoard_start_cases (HeadBoard.ofWindow heFT hwFT hFsrc' D.hws D.cG1 D.cG2) E.s 0
    rcases c1 with h | h
    · right
      have h' : (HeadBoard.ofWindow heFT hwFT hFsrc' D.hws D.cG1 D.cG2).start E.s 0 = 1 := by omega
      exact ((ofWindow_start heFT hwFT hFsrc' D.hws D.cG1 D.cG2 E.hirr 0).mp h').1
    · left
      exact ((ofWindow_start heF hwF' D.hF D.hws D.cF1 D.cF2 E.hirr 0).mp h).1
  have hCS : ColorSpan E.s d := by
    have h1 : ColorSpan E.s (E.b : ℕ) := hstart.elim
      (fun h => colorSpan_of_pole heF hwF' E h)
      (fun h => colorSpan_of_pole heFT hwFT E h)
    rwa [hE] at h1
  have hrS' : ∀ y : Fin (w + 1), d < (y : ℕ) →
      Operators.blk (Prof.properPaddedInverse P₁) (1 * p) (1 * p) (w + 1) 0 y = 0 := by
    intro y hy
    have h := hrS y hy
    change Operators.blk D.LF p p (w + 1) 0 y = 0 at h
    rwa [one_mul, ← hLF]
  have hrT' : ∀ y : Fin (w + 1), d < (y : ℕ) →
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
  have hmaxP : ∀ d', d < d' → d' ≤ χ.ω.width →
      ¬ ReadSig (Prof.properPaddedInverse P₁) (1 * p) d' := by
    rw [hwid]
    intro d' hd1 hd2
    rw [one_mul, ← hLF]
    exact not_readSig_of_row0_zero heF hwF' D.hF D.hws D.cF1 D.cF2 hrS d' hd1 hd2
  have hmaxT : ∀ d', d < d' → d' ≤ χ.ω.width →
      ¬ ReadSig (antiT (Prof.properPaddedInverse P₁)) (1 * p) d' := by
    rw [hwid]
    intro d' hd1 hd2
    rw [one_mul, ← hLF]
    exact not_readSig_of_row0_zero heFT hwFT hFsrc' D.hws D.cG1 D.cG2 hrT d' hd1 hd2
  obtain ⟨hcaps, hN, hcutM⟩ := Operators.source_caps_of_cuts hχp hch P₁ 0
    (SkewGluing.translate_zero).symm (by rw [hwid]; exact hw0) hM3 hFsrc eF heF hwF'
    hjh hjhR
    (fun i hi hc => by rw [hwid]; exact cutsF i hi hc)
    (fun i hi hc => by rw [hwid]; exact cutsG i hi hc)
    hcorner E.hirr.prime hCS hmaxP hmaxT
  rw [hwid] at hcaps hN
  -- Step 3: initial start sets of the source and the mate, and `source_cap_total_and_split`
  have hw0le : 0 + (w + 1) ≤ Prof.span P₁ + 1 := by have := D.hws; omega
  have hF_c0 : IsCut D.LF 0 := Strip.isCut_zero' D.LF
  have hF_cw : IsCut D.LF (0 + (w + 1)) := by simpa using D.cF0
  have hFT_c0 : IsCut (antiT D.LF) 0 := Strip.isCut_zero' (antiT D.LF)
  have hFT_cw : IsCut (antiT D.LF) (0 + (w + 1)) := by simpa using D.cG0
  have hH_c0 : IsCut D.LH 0 := Strip.isCut_zero' D.LH
  have hH_cw : IsCut D.LH (0 + (w + 1)) := by simpa using D.cH0
  have hHT_c0 : IsCut (antiT D.LH) 0 := Strip.isCut_zero' (antiT D.LH)
  have hHT_cw : IsCut (antiT D.LH) (0 + (w + 1)) := by simpa using D.cK0
  have hF0not0 : 0 ∉ startsColor eF E.s := by
    intro h
    have := (ofWindow_start heF hwF' D.hF hw0le hF_c0 hF_cw E.hirr 0).mpr
      ⟨by simpa using h, by omega⟩
    have hz := initial_start_zero heF hwF' D.hF D.h0F hw0le hF_c0 hF_cw E.hirr
    omega
  have hFT0not0 : 0 ∉ startsColor (turnPair eF) E.s := by
    intro h
    have := (ofWindow_start heFT hwFT hFsrc' hw0le hFT_c0 hFT_cw E.hirr 0).mpr
      ⟨by simpa using h, by omega⟩
    have hz := initial_start_zero heFT hwFT hFsrc' (board_antiT D.hF D.h0F D.hlastF).2.1
      hw0le hFT_c0 hFT_cw E.hirr
    omega
  have hH0not0 : 0 ∉ startsColor e E.s := by
    intro h
    have := (ofWindow_start he hweak D.hH hw0le hH_c0 hH_cw E.hirr 0).mpr
      ⟨by simpa using h, by omega⟩
    have hz := initial_start_zero he hweak D.hH D.h0H hw0le hH_c0 hH_cw E.hirr
    omega
  have hHT0not0 : 0 ∉ startsColor (turnPair e) E.s := by
    intro h
    have := (ofWindow_start heHT hwHT hHmate' hw0le hHT_c0 hHT_cw E.hirr 0).mpr
      ⟨by simpa using h, by omega⟩
    have hz := initial_start_zero heHT hwHT hHmate' (board_antiT D.hH D.h0H D.hlastH).2.1
      hw0le hHT_c0 hHT_cw E.hirr
    omega
  have hAle_F : ∀ a ∈ startsColor eF E.s, a < w + 1 → a ≤ c := fun a ha haw => by
    let hHP := HeadBoard.ofWindow heF hwF' D.hF hw0le hF_c0 hF_cw
    have := (ofWindow_start heF hwF' D.hF hw0le hF_c0 hF_cw E.hirr a).mpr ⟨by simpa using ha, haw⟩
    change hHP.start E.s a = 1 at this
    unfold HeadBoard.start at this
    have hcs : ColorStart hHP.e E.s a := by
      by_contra hn; rw [if_neg hn] at this; exact absurd this (by norm_num)
    have hlt := colorStart_lt hHP E.hs hcs
    rw [hE] at hlt
    omega
  have hBle_F : ∀ b ∈ startsColor (turnPair eF) E.s, b < w + 1 → b ≤ c := fun b hb hbw => by
    let hHM := HeadBoard.ofWindow heFT hwFT hFsrc' hw0le hFT_c0 hFT_cw
    have := (ofWindow_start heFT hwFT hFsrc' hw0le hFT_c0 hFT_cw E.hirr b).mpr
      ⟨by simpa using hb, hbw⟩
    change hHM.start E.s b = 1 at this
    unfold HeadBoard.start at this
    have hcs : ColorStart hHM.e E.s b := by
      by_contra hn; rw [if_neg hn] at this; exact absurd this (by norm_num)
    have hlt := colorStart_lt hHM E.hs hcs
    rw [hE] at hlt
    omega
  have href_F : ∀ a, 0 < a → a < c → (a ∈ startsColor eF E.s ↔ c - a ∈ startsColor (turnPair eF) E.s) :=
    fun a ha hac => initial_shape_of_caps heF hwF' E.hirr.prime hCS (by omega) hspP1 (by omega)
      (by simpa [hLF] using hcutM) hcaps.1 hcaps.2 hN ha hac
  have hMp_eq : M * p = 1 * p + (M - 1) * p := by
    rw [← Nat.add_mul]; congr 1; omega
  have hone_F : (c ∈ startsColor eF E.s ∧ c ∉ startsColor (turnPair eF) E.s) ∨
      (c ∉ startsColor eF E.s ∧ c ∈ startsColor (turnPair eF) E.s) := by
    have h_m1 : (HeadBoard.ofWindow heF hwF' D.hF D.hws D.cF1 D.cF2).start E.s 0 = 1 ↔
        1 * p ∈ startsColor eF E.s := by
      simpa using ofWindow_start heF hwF' D.hF D.hws D.cF1 D.cF2 E.hirr 0
    have h_m2 : (HeadBoard.ofWindow heFT hwFT hFsrc' D.hws D.cG1 D.cG2).start E.s 0 = 1 ↔
        1 * p ∈ startsColor (turnPair eF) E.s := by
      simpa using ofWindow_start heFT hwFT hFsrc' D.hws D.cG1 D.cG2 E.hirr 0
    have h_c1 := headBoard_start_cases (HeadBoard.ofWindow heF hwF' D.hF D.hws D.cF1 D.cF2) E.s 0
    have h_c2 := headBoard_start_cases (HeadBoard.ofWindow heFT hwFT hFsrc' D.hws D.cG1 D.cG2) E.s 0
    have h_turn_c : 1 * p ∈ startsColor (turnPair eF) E.s ↔ c ∈ startsColor eF E.s := by
      have h := turn_indicator heF hwF' E.hirr.prime hCS (i := 1) (j := M - 1) (p := p) (w := w)
        (by rw [hspP1, hMp_eq]) (by omega) (by simpa [hLF] using hcutM) (l := 0) (by omega)
      simp only [add_zero, show w - d = c by omega, Nat.sub_zero] at h
      rw [h, and_iff_right (Nat.zero_le _)]
      change (span χ.D - 1) * p + c ∈ startsColor eF E.s ↔ c ∈ startsColor eF E.s
      rw [hN c (by omega), hcaps.1 c (by omega)]
      exact (and_iff_right hc0).symm
    have h_plain_c : 1 * p ∈ startsColor eF E.s ↔ c ∈ startsColor (turnPair eF) E.s := by
      have h := turn_indicator heF hwF' E.hirr.prime hCS (i := 1) (j := M - 1) (p := p) (w := w)
        (by rw [hspP1, hMp_eq]) (by omega) (by simpa [hLF] using hcutM) (l := c) (by omega)
      simp only [show w - d = c by omega, Nat.sub_self, add_zero, le_rfl, true_and] at h
      have h0N := hN 0 (Nat.zero_le _)
      simp only [add_zero] at h0N
      rw [hcaps.2 c (by omega), and_iff_right hc0, h]
      change 1 * p ∈ startsColor eF E.s ↔ (span χ.D - 1) * p ∈ startsColor eF E.s
      exact h0N.symm
    rcases h_c1 with h1 | h1 <;> rcases h_c2 with h2 | h2
    · exfalso; omega
    · have hp_not : 1 * p ∉ startsColor eF E.s := fun hm => by
        have := h_m1.mpr hm; omega
      have ht_mem : 1 * p ∈ startsColor (turnPair eF) E.s := h_m2.mp h2
      exact Or.inl ⟨h_turn_c.mp ht_mem, fun hm => hp_not (h_plain_c.mpr hm)⟩
    · have hp_mem : 1 * p ∈ startsColor eF E.s := h_m1.mp h1
      have ht_not : 1 * p ∉ startsColor (turnPair eF) E.s := fun hm => by
        have := h_m2.mpr hm; omega
      exact Or.inr ⟨fun hm => ht_not (h_turn_c.mpr hm), h_plain_c.mp hp_mem⟩
    · exfalso; omega
  -- Step 4: `first_degree_enum_mate` and `mate_Ioo_card_le_of_first_degree`
  have h0F' := (board_antiT D.hF D.h0F D.hlastF).2.1
  have h0H' := (board_antiT D.hH D.h0H D.hlastH).2.1
  have hH0ne : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hcomm' := common_G D.hF D.hH D.hlastF D.hlastH hH0ne hχ'
    (exists_letter_derivation (Prof.span P₁))
  have hG : ∀ d', d' ≤ Prof.span P₁ →
      Ribbon.prodCoeff (fun p => E.ι (coeff p (unitU (Prof.span P₁) D.LF jtSeries)))
        (fun p => E.ι (coeff p (unitU (Prof.span P₁) (antiT D.LF) jtSeries))) d' =
      Ribbon.prodCoeff (fun p => E.ι (coeff p (unitU (Prof.span P₁) D.LH jtSeries)))
        (fun p => E.ι (coeff p (unitU (Prof.span P₁) (antiT D.LH) jtSeries))) d' := fun d' hd' => by
    rw [prodCoeff_gOf, prodCoeff_gOf, hcomm' d' hd']
  obtain ⟨q, q', q₃, q₄, x, x', x₃, x₄, hEx, hEx', hEx₃, hEx₄, hx0, hx0', hx03, hx04, hfd⟩ :=
    first_degree_enum_mate heF hwF' D.h0F heFT hwFT h0F' he hweak D.h0H heHT hwHT h0H'
      D.hF hFsrc' D.hH hHmate' E.hs E.hirr E.ι E.hι hG
  set m' := ((Ioo 0 c).filter (· ∈ startsColor eF E.s)).card with hm'def
  obtain ⟨hsumF, hsrc_split⟩ := source_cap_total_and_split hc (by omega : c ≤ w) hF0not0 hFT0not0
    hAle_F hBle_F href_F hone_F hEx hEx' hx0 hx0'
  have hcm : c ≤ Prof.span P₁ := by
    have := Nat.mul_le_mul_right p (show 1 ≤ M by omega)
    have := hχp.span_data hch
    omega
  obtain ⟨hAm, hBm⟩ := mate_Ioo_card_le_of_first_degree hcm hH0not0 hHT0not0 hEx₃ hEx₄ hx03 hx04
    hsrc_split hfd
  -- Step 5: `window_color_count_common` on `[0, w]` gives the mate total `2 * m' + 1`
  have cut0 : ∀ (L' : Matrix (Fin (Prof.span P₁ + 1)) (Fin (Prof.span P₁ + 1)) LambdaField),
      IsCut L' 0 := fun L' k l hk _ => absurd hk (Nat.not_lt_zero _)
  have key0 := window_color_count_common (a := 0) (w := w) D.hF D.hH D.h0F D.h0H D.hlastF D.hlastH
    hχ' hw0le (cut0 _) (by simpa using D.cF0) (cut0 _) (by simpa using D.cG0)
    (cut0 _) (by simpa using D.cH0) (cut0 _) (by simpa using D.cK0)
    eF heF hwF' (turnPair eF) heFT hwFT e he hweak (turnPair e) heHT hwHT E.hirr.prime
  have b0 : ∀ {C' I' : Finset (Fin (Prof.span P₁ + 1))} (e' : C' ≃ I') (c' : C'),
      ((c' : Fin (Prof.span P₁ + 1)) : ℕ) < 0 → ((e' c' : Fin (Prof.span P₁ + 1)) : ℕ) < 0 :=
    fun _ _ h => absurd h (Nat.not_lt_zero _)
  rw [card_winColorBlocks_eq eF (b0 eF) E.s, card_winColorBlocks_eq (turnPair eF) (b0 _) E.s,
    card_winColorBlocks_eq e (b0 e) E.s, card_winColorBlocks_eq (turnPair e) (b0 _) E.s] at key0
  have hfilt : ∀ (S : Finset ℕ), (S.filter fun t => 0 ≤ t ∧ t < 0 + (w + 1)) =
      S.filter (· < w + 1) := fun S => by
    ext t; simp only [mem_filter]
    exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, by omega⟩, fun ⟨h1, h3⟩ => ⟨h1, Nat.zero_le _, by omega⟩⟩
  simp only [hfilt] at key0
  have hsum : ((startsColor e E.s).filter (· < w + 1)).card +
      ((startsColor (turnPair e) E.s).filter (· < w + 1)).card = 2 * m' + 1 := by
    rw [← key0, hsumF]
  -- Step 6: `hone` on the mate via `source_terminal_row0_vanish`, `mate_terminal_row0_vanish`,
  -- `start_sum_blocks` at `M * p`, and `startsColor_turn_iff`
  have hwT : M * p + (w + 1) ≤ Prof.span P₁ + 1 := by omega
  have hterm_src := source_terminal_row0_vanish hχp hch hwid hw0 hM3 hspP1 cutsF cutsG hrS' hrT' hdw
  have hLF_Mp : IsCut D.LF (M * p) := by rw [hLF]; exact (cutsF M le_rfl (by omega)).1
  have hLF_Mpw : IsCut D.LF (M * p + (w + 1)) := by rw [hLF]; exact (cutsF M le_rfl (by omega)).2
  have haLF_Mp : IsCut (antiT D.LF) (M * p) := by rw [hLF]; exact (cutsG M le_rfl (by omega)).1
  have haLF_Mpw : IsCut (antiT D.LF) (M * p + (w + 1)) := by
    rw [hLF]; exact (cutsG M le_rfl (by omega)).2
  have hterm_src_P : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow heF hwF' D.hF hwT hLF_Mp hLF_Mpw).L 0 y = 0 := fun y hy => by
    change Operators.blk D.LF (M * p) (M * p) (w + 1) 0 y = 0
    rw [hLF]; exact (hterm_src y hy).1
  have hterm_src_M : ∀ y : Fin (w + 1), d < (y : ℕ) →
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
  have hd_eq : dDiag (Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) (M * p) (M * p) (w + 1))
        (E.b : ℕ) 0 +
      dDiag (Operators.blk (projOp (Prof.span P₁) (antiT D.LH) jtSeries) (M * p) (M * p) (w + 1))
        (E.b : ℕ) 0 =
      dDiag (Operators.blk (projOp (Prof.span P₁) D.LF jtSeries) (M * p) (M * p) (w + 1))
        (E.b : ℕ) 0 +
      dDiag (Operators.blk (projOp (Prof.span P₁) (antiT D.LF) jtSeries) (M * p) (M * p) (w + 1))
        (E.b : ℕ) 0 := by
    have hd0 := congrFun (congrFun hblk_Mp 0) ⟨(E.b : ℕ), by omega⟩
    simp only [Matrix.add_apply] at hd0
    have e' : ∀ P : Matrix (Fin (Prof.span P₁ + 1)) (Fin (Prof.span P₁ + 1)) LambdaField,
        dDiag (Operators.blk P (M * p) (M * p) (w + 1)) (E.b : ℕ) 0 =
          Operators.blk P (M * p) (M * p) (w + 1) 0 ⟨(E.b : ℕ), by omega⟩ := fun P => by
      unfold dDiag; rw [dif_pos (by omega)]; simp [Fin.ext_iff]
    rw [e', e', e', e']
    exact hd0
  have hsum_term := start_sum_blocks hwT E.ι E.hs E.hirr E.hι he hweak D.hH D.h0H hLH_Mp hLH_Mpw
    (fun y hy => hterm_mate_P y (hE ▸ hy)) heHT hwHT hHmate' h0H' haLH_Mp haLH_Mpw
    (fun y hy => hterm_mate_M y (hE ▸ hy)) heF hwF' D.hF D.h0F hLF_Mp hLF_Mpw
    (fun y hy => hterm_src_P y (hE ▸ hy)) heFT hwFT hFsrc' h0F' haLF_Mp haLF_Mpw
    (fun y hy => hterm_src_M y (hE ▸ hy)) hd_eq
  -- Connect the start indicators at `M * p` to `c` in the initial heads via `startsColor_turn_iff`
  have hturn_c : ∀ {C' I' : Finset (Fin (Prof.span P₁ + 1))} (e' : C' ≃ I')
      (he' : ∀ c₁ c₂ : C', ((c₁ : Fin (Prof.span P₁ + 1)) : ℕ) < (c₂ : Fin (Prof.span P₁ + 1)) →
        ((e' c₁ : Fin (Prof.span P₁ + 1)) : ℕ) < ((e' c₂ : Fin (Prof.span P₁ + 1)) : ℕ))
      (hw' : ∀ c₁ : C', ((c₁ : Fin (Prof.span P₁ + 1)) : ℕ) ≤ ((e' c₁ : Fin (Prof.span P₁ + 1)) : ℕ))
      {L' : Matrix (Fin (Prof.span P₁ + 1)) (Fin (Prof.span P₁ + 1)) LambdaField}
      (hL' : IsPaddedInverse (mulMat (Prof.span P₁) jtSeries) L' C' I')
      (cMp : IsCut L' (M * p)) (cMpw : IsCut L' (M * p + (w + 1))),
      (HeadBoard.ofWindow he' hw' hL' hwT cMp cMpw).start E.s 0 = 1 ↔
        c ∈ startsColor (turnPair e') E.s := fun {C' I'} e' he' hw' {L'} hL' cMp cMpw => by
    have h1 := ofWindow_start he' hw' hL' hwT cMp cMpw E.hirr 0
    rw [add_zero] at h1
    rw [h1, and_iff_left (Nat.zero_lt_succ _), startsColor_turn_iff he' hw' E.hirr.prime hCS]
    constructor
    · intro hmem
      exact ⟨M * p, hmem, by omega, by omega⟩
    · rintro ⟨a, ha, had, hac⟩
      have : a = M * p := by omega
      rwa [← this]
  have hturn_c_rev : ∀ {C' I' : Finset (Fin (Prof.span P₁ + 1))} (e' : C' ≃ I')
      (he' : ∀ c₁ c₂ : C', ((c₁ : Fin (Prof.span P₁ + 1)) : ℕ) < (c₂ : Fin (Prof.span P₁ + 1)) →
        ((e' c₁ : Fin (Prof.span P₁ + 1)) : ℕ) < ((e' c₂ : Fin (Prof.span P₁ + 1)) : ℕ))
      (hw' : ∀ c₁ : C', ((c₁ : Fin (Prof.span P₁ + 1)) : ℕ) ≤ ((e' c₁ : Fin (Prof.span P₁ + 1)) : ℕ))
      {L' : Matrix (Fin (Prof.span P₁ + 1)) (Fin (Prof.span P₁ + 1)) LambdaField}
      (hL' : IsPaddedInverse (mulMat (Prof.span P₁) jtSeries) (antiT L')
        (I'.map Fin.revPerm.toEmbedding) (C'.map Fin.revPerm.toEmbedding))
      (cMp : IsCut (antiT L') (M * p)) (cMpw : IsCut (antiT L') (M * p + (w + 1))),
      (HeadBoard.ofWindow (turnPair_mono e' he') (turnPair_weak e' hw') hL' hwT cMp cMpw).start
        E.s 0 = 1 ↔ c ∈ startsColor e' E.s := fun {C' I'} e' he' hw' {L'} hL' cMp cMpw => by
    have h1 := ofWindow_start (turnPair_mono e' he') (turnPair_weak e' hw') hL' hwT cMp cMpw E.hirr 0
    rw [add_zero] at h1
    rw [h1, and_iff_left (Nat.zero_lt_succ _), startsColor_turn_iff he' hw' E.hirr.prime hCS]
    constructor
    · rintro ⟨a, ha, had, haeq⟩
      have : a = c := by omega
      rwa [← this]
    · intro hmem
      exact ⟨c, hmem, by omega, by omega⟩
  have hst_FP := hturn_c eF heF hwF' D.hF hLF_Mp hLF_Mpw
  have hst_FM := hturn_c_rev eF heF hwF' hFsrc' haLF_Mp haLF_Mpw
  have hst_HP := hturn_c e he hweak D.hH hLH_Mp hLH_Mpw
  have hst_HM := hturn_c_rev e he hweak hHmate' haLH_Mp haLH_Mpw
  have h_sum_src : (HeadBoard.ofWindow heF hwF' D.hF hwT hLF_Mp hLF_Mpw).start E.s 0 +
      (HeadBoard.ofWindow heFT hwFT hFsrc' hwT haLF_Mp haLF_Mpw).start E.s 0 = 1 := by
    have h1 := headBoard_start_cases (HeadBoard.ofWindow heF hwF' D.hF hwT hLF_Mp hLF_Mpw) E.s 0
    have h2 := headBoard_start_cases (HeadBoard.ofWindow heFT hwFT hFsrc' hwT haLF_Mp haLF_Mpw) E.s 0
    rcases hone_F with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · have hP0 : (HeadBoard.ofWindow heF hwF' D.hF hwT hLF_Mp hLF_Mpw).start E.s 0 = 0 := by
        rcases h1 with h1 | h1
        · exact h1
        · exact absurd (hst_FP.mp h1) hB
      have hM1 : (HeadBoard.ofWindow heFT hwFT hFsrc' hwT haLF_Mp haLF_Mpw).start E.s 0 = 1 :=
        hst_FM.mpr hA
      rw [hP0, hM1, zero_add]
    · have hP1 : (HeadBoard.ofWindow heF hwF' D.hF hwT hLF_Mp hLF_Mpw).start E.s 0 = 1 :=
        hst_FP.mpr hB
      have hM0 : (HeadBoard.ofWindow heFT hwFT hFsrc' hwT haLF_Mp haLF_Mpw).start E.s 0 = 0 := by
        rcases h2 with h2 | h2
        · exact h2
        · exact absurd (hst_FM.mp h2) hA
      rw [hP1, hM0, add_zero]
  rw [h_sum_src] at hsum_term
  have hone : (c ∈ startsColor e E.s ∧ c ∉ startsColor (turnPair e) E.s) ∨
      (c ∉ startsColor e E.s ∧ c ∈ startsColor (turnPair e) E.s) := by
    have h1 := headBoard_start_cases (HeadBoard.ofWindow he hweak D.hH hwT hLH_Mp hLH_Mpw) E.s 0
    have h2 := headBoard_start_cases (HeadBoard.ofWindow heHT hwHT hHmate' hwT haLH_Mp haLH_Mpw) E.s 0
    rcases h1 with hP | hP <;> rcases h2 with hM | hM
    · exfalso; omega
    · exact Or.inl ⟨hst_HM.mp hM, fun hcT => by have := hst_HP.mpr hcT; omega⟩
    · exact Or.inr ⟨fun hcP => by have := hst_HM.mpr hcP; omega, hst_HP.mp hP⟩
    · exfalso; omega
  -- Step 7: apply `mateTotals_of_counts`
  exact mateTotals_of_counts (P₂ := P₂) D hcd hc e he hweak E hE hone hsum hAm hBm

end SkewRestorationClock.Cell
