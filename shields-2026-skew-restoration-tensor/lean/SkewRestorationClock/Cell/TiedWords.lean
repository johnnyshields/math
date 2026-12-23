/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TiedWords.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.SourceTied
import SkewRestorationClock.Cell.SourceCross
import SkewRestorationClock.Cell.TiedMid
import SkewRestorationClock.Cell.TiedSlots
import SkewRestorationClock.Operators.SpanHeadIncl

/-!
# The tied case, assembled from the source word

`TiedHeights`: the fourteen heights of the source word at the ends of the leading, middle and
trailing windows of the heads `0`, `1`, `M - 1`, `M` ("the required subcuts transfer at those
sites"), `N = M p + w`, `w = 2 d + 2 + L`.

`tied_mid_words`: the middle zone of the first internal head (`tied_mid_zone`) from
`SourceTiedWords`, `TiedHeights` and the mate board: the chain cuts of the edge `0 → 1` and the
stationarity `stp`, `stm` of the source middle blocks are derived from the heights and the head
lists, `hend` from `tied_hend_words`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words
  SkewRestorationClock.Ribbon Matrix PowerSeries

/-- **The middle windows of every head of the source have the selections of the head `0`.** -/
theorem middle_sel_eq_head {r : ℕ} (PF : Profile (r + 1)) {p M w d L j : ℕ}
    (hSN : SourceNeutral PF p M w d) (hL : w = 2 * d + 2 + L) (hspan : Prof.span PF = M * p + w)
    (hj : j ≤ M) (hwj : d + 1 + j * p + (L + 1) ≤ Prof.span PF + 1)
    (hw0 : d + 1 + (L + 1) ≤ Prof.span PF + 1) :
    winSel (d + 1 + j * p) L hwj (Finset.univ.image (Prof.properCol PF)) =
        winSel (d + 1) L hw0 (Finset.univ.image (Prof.properCol PF)) ∧
      winSel (d + 1 + j * p) L hwj (Finset.univ.image (Prof.properRow PF)) =
        winSel (d + 1) L hw0 (Finset.univ.image (Prof.properRow PF)) := by
  have hlist : ∀ q, d + 1 ≤ q → q ≤ w - d - 1 →
      ((q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w j).1 ↔
          q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w 0).1) ∧
        (q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w j).2 ↔
          q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w 0).2)) := by
    intro q h1 h2
    obtain ⟨a0, a1⟩ := hSN.initial q h1
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact ⟨Iff.rfl, Iff.rfl⟩
    by_cases hjM : j = M
    · subst hjM
      obtain ⟨b0, b1⟩ := hSN.terminal q h2
      exact ⟨b0.trans a0.symm, b1.trans a1.symm⟩
    · have := hSN.neutral j hj0 (by omega)
      rw [this]
      exact ⟨a0.symm, a1.symm⟩
  have hip : j * p ≤ M * p := Nat.mul_le_mul_right p hj
  constructor
  · ext x
    rw [mem_winSel_cols PF hwj x, mem_winSel_cols PF hw0 x]
    have hr := (hlist (d + 1 + x) (by omega) (by omega)).2
    simp only [headLists, Finset.mem_filter, Finset.mem_range, zero_mul, zero_add] at hr
    have e1 : d + 1 + j * p + (x : ℕ) = j * p + (d + 1 + x) := by ring
    rw [e1]
    constructor
    · rintro ⟨h1, -⟩; exact ⟨(hr.mp ⟨by omega, h1⟩).2, by omega⟩
    · rintro ⟨h1, -⟩; exact ⟨(hr.mpr ⟨by omega, h1⟩).2, by omega⟩
  · ext x
    rw [mem_winSel_rows PF hwj x, mem_winSel_rows PF hw0 x]
    have hr := (hlist (d + 1 + x) (by omega) (by omega)).1
    simp only [headLists, Finset.mem_filter, Finset.mem_range, zero_mul, zero_add] at hr
    have e1 : d + 1 + j * p + (x : ℕ) = j * p + (d + 1 + x) := by ring
    rw [e1]
    constructor
    · rintro ⟨h1, -⟩; exact ⟨(hr.mp ⟨by omega, h1⟩).2, by omega⟩
    · rintro ⟨h1, -⟩; exact ⟨(hr.mpr ⟨by omega, h1⟩).2, by omega⟩

/-- **The equal end traces of the middle windows, from the source word facts.**  `SourceTiedWords`,
the six heights `H(d)`, `H(d + L + 1)`, `H(M p + d)`, `H(M p + d + L + 1)`, `H(w)`,
`H(M p - 1)` of the source word and a mate board of the same terminal value give `hend` of
`tied_mid_zone` (the traces `tr (S_v B)` of the principal blocks of the mate's projection at the
middle windows of the heads `0` and `M`). -/
theorem tied_hend_words {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {p M w d L : ℕ} (hp : 1 ≤ p) (hL : w = 2 * d + 2 + L)
    (hspan : Prof.span PF = M * p + w) (hd0 : 0 < d) (hM : 2 ≤ M)
    (hm : Prof.span PH = Prof.span PF) (hSTW : SourceTiedWords PF p M w d)
    (hTH : TiedHeights PF p M w d) (hws : 1 * p + (d + 1) ≤ Prof.span PF + 1)
    (hspanp : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (0 : Fin (d + 1)) ∈ winSel (1 * p) d hws CH ∧ Fin.last d ∈ winSel (1 * p) d hws IH ∧
        NoStart (winSel (1 * p) d hws CH) (winSel (1 * p) d hws IH))
    (hspanm : ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' →
      (0 : Fin (d + 1)) ∈ winSel (1 * p) d hws CH' ∧ Fin.last d ∈ winSel (1 * p) d hws IH' ∧
        NoStart (winSel (1 * p) d hws CH') (winSel (1 * p) d hws IH'))
    {LH : Matrix (Fin (Prof.span PF + 1)) (Fin (Prof.span PF + 1)) LambdaField}
    {CH IH : Finset (Fin (Prof.span PF + 1))}
    (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) LH CH IH) (h0H : 0 ∉ CH)
    (hlastH : Fin.last (Prof.span PF) ∉ IH)
    (hχ : PowerSeries.coeff (Prof.span PF)
        (valueV (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) =
      PowerSeries.coeff (Prof.span PF) (valueV (Prof.span PF) LH jtSeries)) :
    ∀ v, v < L + 1 →
      Matrix.trace (shiftMat (L + 1) v *
          blk (projOp (Prof.span PF) LH jtSeries) (d + 1 + M * p) (d + 1 + M * p) (L + 1)) =
        Matrix.trace (shiftMat (L + 1) v *
          blk (projOp (Prof.span PF) LH jtSeries) (d + 1) (d + 1) (L + 1)) := by
  have hMp1 : 1 ≤ M * p := Nat.mul_pos (by omega) hp
  have hd := hTH.d_
  have hdL : heightB PF.cells (d + L + 1) = 1 := by
    rw [show d + L + 1 = w - d - 1 by omega]; exact hTH.dL
  have hJ := hTH.J
  have hJL : heightB PF.cells (M * p + d + L + 1) = 1 := by
    rw [show M * p + d + L + 1 = M * p + (w - d - 1) by omega]; exact hTH.JL
  have hw1 := hTH.w_
  have hMp := hTH.Mp
  have hmN : Prof.span PF = M * p + (d + 1 + L + 1 + d) := by omega
  obtain ⟨cF1, cFP, cF1', cFP', cH1, cHP, cH1', cHP', cFJ⟩ :=
    tied_end_cuts PF hH h0H hlastH hχ hmN hd hdL hJ hJL
  have hF := Prof.isPaddedInverse_properPaddedInverse PF
  have h0F := Prof.properPadded_zero_notMem PF
  have hlF := Prof.properPadded_last_notMem PF
  obtain ⟨eF, heF⟩ := exists_sorted_pairing (padded_card_eq hF)
  have hwF := padded_col_le_row hF eF heF
  obtain ⟨hF2, h0F2, hlF2⟩ := board_antiT hF h0F hlF
  have heFT := turnPair_mono eF heF
  have hwFT := turnPair_weak eF hwF
  -- the source cuts at `w + 1`
  obtain ⟨cw, cw'⟩ := source_cuts_of_heights PF (q := w + 1) (by omega) (by omega)
    (by simpa using hw1) (by rw [show Prof.span PF - (w + 1) = M * p - 1 by omega]; exact hMp)
  have cz : ∀ {q : ℕ}, IsCut (Prof.properPaddedInverse PF) q → cross eF q = 0 := fun h =>
    cross_zero_of (balanced_of_isCut heF hwF hF h)
  have czT : ∀ {q : ℕ}, IsCut (antiT (Prof.properPaddedInverse PF)) q →
      cross (turnPair eF) q = 0 := fun h => cross_zero_of (balanced_of_isCut heFT hwFT hF2 h)
  have hw1' : cross eF (d + 1 + L + 1 + d + 1) = 0 := by
    have := cz cw; rwa [show w + 1 = d + 1 + L + 1 + d + 1 by omega] at this
  have hw1T : cross (turnPair eF) (d + 1 + L + 1 + d + 1) = 0 := by
    have := czT cw'; rwa [show w + 1 = d + 1 + L + 1 + d + 1 by omega] at this
  -- the repetition of the middle window at the last head
  have hwa : d + 1 + (L + 1) ≤ Prof.span PF + 1 := by omega
  have hwb : M * p + (d + 1) + (L + 1) ≤ Prof.span PF + 1 := by omega
  obtain ⟨hC, hI⟩ := middle_sel_eq PF hSTW.neutral hL hspan hwa hwb
  have hc4 : IsCut (Prof.properPaddedInverse PF) (M * p + (d + 1) + (L + 1)) :=
    isCut_of_antiT _ (by omega) (by
      rw [show Prof.span PF + 1 - (M * p + (d + 1) + (L + 1)) = d + 1 by omega]; exact cF1')
  have cFP2 : IsCut (Prof.properPaddedInverse PF) (d + 1 + (L + 1)) := by
    rw [show d + 1 + (L + 1) = d + 1 + L + 1 by omega]; exact cFP
  have hrep := middle_hrep hF eF heF hwF hwa hwb cF1 cFP2 cFJ hc4 hC hI
  -- the threshold bounds
  have hcross := cross_of_signature PF PH hS hp (by omega) hspan hd0 hM hm hSTW.neutral hTH hws
    hspanp hspanm eF heF hwF
  have hno : ∀ q, d + 1 + L + 1 < q → q ≤ d + 1 + L + 1 + d → 0 < cross eF q := by
    intro q h1 h2
    have := hcross.2 (q - (w - d)) (by omega) (by omega)
    rwa [show w - d + (q - (w - d)) = q by omega] at this
  have hnoT : ∀ q, d + 1 + L + 1 < q → q ≤ d + 1 + L + 1 + d → 0 < cross (turnPair eF) q := by
    intro q h1 h2
    rw [cross_turn]
    have := hcross.1 (w + 1 - q) (by omega) (by omega)
    rwa [show M * p + (w + 1 - q) = Prof.span PF + 1 - q by omega] at this
  have hBX : ∀ (s : Lambda) (σ : ℕ), Prime s → ColorSpan s σ → ∀ u ∈ startsColor eF s,
      d + 1 + L + 1 ≤ u → d + 1 + L + 1 + d - σ ≤ u := by
    intro s σ hs hCS
    exact start_ge_of_no_cut heF hwF hs hCS (B := d + 1 + L + 1) (w := d + 1 + L + 1 + d) hw1' hno
  have hBY : ∀ (s : Lambda) (σ : ℕ), Prime s → ColorSpan s σ → ∀ t ∈ startsColor (turnPair eF) s,
      d + 1 + L + 1 ≤ t → d + 1 + L + 1 + d - σ ≤ t := by
    intro s σ hs hCS
    exact start_ge_of_no_cut heFT hwFT hs hCS (B := d + 1 + L + 1) (w := d + 1 + L + 1 + d) hw1T
      hnoT
  have hBXu : ∀ u ∈ startsColor eF 1, d + 1 + L + 1 ≤ u → d + 1 + L + 1 + d - 0 ≤ u :=
    Homog.start_ge_of_no_cut_unit heF hwF (B := d + 1 + L + 1) (w := d + 1 + L + 1 + d)
      (by omega) hno
  have hBYu : ∀ t ∈ startsColor (turnPair eF) 1, d + 1 + L + 1 ≤ t →
      d + 1 + L + 1 + d - 0 ≤ t :=
    Homog.start_ge_of_no_cut_unit heFT hwFT (B := d + 1 + L + 1) (w := d + 1 + L + 1 + d)
      (by omega) hnoT
  exact tied_hend_board hF hH h0F h0H hlF hlastH hχ eF heF hwF hmN cF1 cFP cF1' cFP' cH1 cHP
    cH1' cHP' cFJ hrep hBX hBY hBXu hBYu


/-- **The middle zone of the first internal head from the source word.** -/
theorem tied_mid_words {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {p M w d L : ℕ} (hp : 1 ≤ p) (hL : w = 2 * d + 2 + L)
    (hspan : Prof.span PF = M * p + w) (hd0 : 0 < d) (hM : 2 ≤ M)
    (hm : Prof.span PH = Prof.span PF) (hSTW : SourceTiedWords PF p M w d)
    (hTH : TiedHeights PF p M w d) (hws : 1 * p + (d + 1) ≤ Prof.span PF + 1)
    (hspanp : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (0 : Fin (d + 1)) ∈ winSel (1 * p) d hws CH ∧ Fin.last d ∈ winSel (1 * p) d hws IH ∧
        NoStart (winSel (1 * p) d hws CH) (winSel (1 * p) d hws IH))
    (hspanm : ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' →
      (0 : Fin (d + 1)) ∈ winSel (1 * p) d hws CH' ∧ Fin.last d ∈ winSel (1 * p) d hws IH' ∧
        NoStart (winSel (1 * p) d hws CH') (winSel (1 * p) d hws IH'))
    {CH IH : Finset (Fin (Prof.span PF + 1))}
    (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH)
      CH IH)
    (h0 : (0 : Fin (Prof.span PF + 1)) ∉ CH) (hlast : Fin.last (Prof.span PF) ∉ IH)
    (hfree : ∀ x, rhoRow w (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) ⬝ᵥ x
        = 0 →
      blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) p p (w + 1) *ᵥ x =
        blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) (M * p) (M * p)
          (w + 1) *ᵥ x) :
    ∀ x : ℕ, d < x → x < w - d →
      (x ∈ natSet IH → p + x ∈ natSet IH) ∧ (p + x ∈ natSet CH → x ∈ natSet CH) := by
  obtain ⟨-, -, -, -, -, -, hχ⟩ := span_head_boards_chi PF PH hS hm
  have hMp1 : 1 ≤ M * p := Nat.mul_pos (by omega) hp
  have hpM : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
  have hspanH := hspan
  have hF := Prof.isPaddedInverse_properPaddedInverse PF
  have h0F := Prof.properPadded_zero_notMem PF
  have hlF := Prof.properPadded_last_notMem PF
  obtain ⟨hF2, h0F2, hlF2⟩ := board_antiT hF h0F hlF
  have hm' : Prof.span PF = M * p + (d + 1 + L + 1 + d) := by omega
  obtain ⟨cF1, cFP, cF1', cFP', cH1, cHP, cH1', cHP', cFJ⟩ :=
    tied_end_cuts PF hH h0 hlast hχ hm' hTH.d_
      (by rw [show d + L + 1 = w - d - 1 by omega]; exact hTH.dL) hTH.J
      (by rw [show M * p + d + L + 1 = M * p + (w - d - 1) by omega]; exact hTH.JL)
  -- source cuts at the windows of the head `1`
  obtain ⟨cp, cp'⟩ := source_cuts_of_heights PF (q := p) hp (by omega) hTH.p1
    (by rw [show Prof.span PF - p = M * p + w - p by omega]; exact hTH.p2)
  obtain ⟨cq, cq'⟩ := source_cuts_of_heights PF (q := d + 1 + p) (by omega) (by omega)
    (by rw [show d + 1 + p - 1 = p + d by omega]; exact hTH.pd)
    (by rw [show Prof.span PF - (d + 1 + p) = M * p + w - (p + d + 1) by omega]; exact hTH.pd')
  obtain ⟨cr, cr'⟩ := source_cuts_of_heights PF (q := d + 1 + p + (L + 1)) (by omega) (by omega)
    (by rw [show d + 1 + p + (L + 1) - 1 = p + (w - d - 1) by omega]; exact hTH.pdL)
    (by rw [show Prof.span PF - (d + 1 + p + (L + 1)) = M * p - p + d by omega]; exact hTH.Mpd)
  have cFP2 : IsCut (Prof.properPaddedInverse PF) (d + 1 + (L + 1)) := by
    rw [show d + 1 + (L + 1) = d + 1 + L + 1 by omega]; exact cFP
  have cFP2' : IsCut (antiT (Prof.properPaddedInverse PF)) (d + 1 + (L + 1)) := by
    rw [show d + 1 + (L + 1) = d + 1 + L + 1 by omega]; exact cFP'
  have chain : ∀ (Lx : Matrix (Fin (Prof.span PF + 1)) (Fin (Prof.span PF + 1)) LambdaField),
      IsCut Lx p → IsCut Lx (d + 1) → IsCut Lx (d + 1 + p) → IsCut Lx (d + 1 + (L + 1)) →
      IsCut Lx (d + 1 + p + (L + 1)) →
      ChainCuts (projOp (Prof.span PF) Lx jtSeries) p (L + 1) (d + 1) 1 := by
    intro Lx h1 h2 h3 h4 h5
    refine ⟨cutAt_projOp_of_isCut Lx jtSeries h1, fun i hi => ?_, fun i hi => ?_⟩
    · interval_cases i
      · simpa using cutAt_projOp_of_isCut Lx jtSeries h2
      · simpa using cutAt_projOp_of_isCut Lx jtSeries h3
    · interval_cases i
      · simpa using cutAt_projOp_of_isCut Lx jtSeries h4
      · rw [show d + 1 + 1 * p + (L + 1) = d + 1 + p + (L + 1) by ring]
        exact cutAt_projOp_of_isCut Lx jtSeries h5
  have cFp := chain _ cp cF1 cq cFP2 cr
  have cFm := chain _ cp' cF1' cq' cFP2' cr'
  -- stationarity of the source middle blocks
  have hwa : d + 1 + (L + 1) ≤ Prof.span PF + 1 := by omega
  have hw1 : d + 1 + 1 * p + (L + 1) ≤ Prof.span PF + 1 := by omega
  obtain ⟨hC, hI⟩ := middle_sel_eq_head PF hSTW.neutral hL hspan (j := 1) (by omega) hw1 hwa
  have stp : ∀ i ≤ 1, blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries)
      (d + 1 + i * p) (d + 1 + i * p) (L + 1) =
      blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) (d + 1) (d + 1)
        (L + 1) := by
    intro i hi
    interval_cases i
    · simp
    · exact blk_projOp_eq_of_winSel hF hw1 hwa (by simpa [add_assoc] using cq)
        (by rw [show d + 1 + 1 * p + (L + 1) = d + 1 + p + (L + 1) by ring]; exact cr) cF1 cFP2
        hC hI
  have hrevS : ∀ S : Finset (Fin (Prof.span PF + 1)),
      (∀ j ≤ M, ∀ (hwj : d + 1 + j * p + (L + 1) ≤ Prof.span PF + 1)
        (hw0 : d + 1 + (L + 1) ≤ Prof.span PF + 1),
        winSel (d + 1 + j * p) L hwj S = winSel (d + 1) L hw0 S) →
      ∀ i ≤ M, ∀ (hw1 : d + 1 + i * p + (L + 1) ≤ Prof.span PF + 1)
        (hw0 : d + 1 + (L + 1) ≤ Prof.span PF + 1),
        winSel (d + 1 + i * p) L hw1 (S.map Fin.revPerm.toEmbedding) =
          winSel (d + 1) L hw0 (S.map Fin.revPerm.toEmbedding) :=
    fun S hS => winSel_rev_stat hspan hL S hS
  have hCj : ∀ j ≤ M, ∀ (hwj : d + 1 + j * p + (L + 1) ≤ Prof.span PF + 1)
      (hw0 : d + 1 + (L + 1) ≤ Prof.span PF + 1),
      winSel (d + 1 + j * p) L hwj (Finset.univ.image (Prof.properCol PF)) =
        winSel (d + 1) L hw0 (Finset.univ.image (Prof.properCol PF)) :=
    fun j hj hwj hw0 => (middle_sel_eq_head PF hSTW.neutral hL hspan hj hwj hw0).1
  have hIj : ∀ j ≤ M, ∀ (hwj : d + 1 + j * p + (L + 1) ≤ Prof.span PF + 1)
      (hw0 : d + 1 + (L + 1) ≤ Prof.span PF + 1),
      winSel (d + 1 + j * p) L hwj (Finset.univ.image (Prof.properRow PF)) =
        winSel (d + 1) L hw0 (Finset.univ.image (Prof.properRow PF)) :=
    fun j hj hwj hw0 => (middle_sel_eq_head PF hSTW.neutral hL hspan hj hwj hw0).2
  have stm : ∀ i ≤ 1, blk (projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries)
      (d + 1 + i * p) (d + 1 + i * p) (L + 1) =
      blk (projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) (d + 1) (d + 1)
        (L + 1) := by
    intro i hi
    interval_cases i
    · simp
    · exact blk_projOp_eq_of_winSel hF2 hw1 hwa (by simpa [add_assoc] using cq')
        (by rw [show d + 1 + 1 * p + (L + 1) = d + 1 + p + (L + 1) by ring]; exact cr') cF1' cFP2'
        (hrevS _ hIj 1 (by omega) hw1 hwa) (hrevS _ hCj 1 (by omega) hw1 hwa)
  have cb : IsCut (hm ▸ Prof.properPaddedInverse PH) (M * p + (w - d)) :=
    isCut_of_antiT _ (by omega) (by
      rw [show Prof.span PF + 1 - (M * p + (w - d)) = d + 1 by omega]; exact cH1')
  have hend := tied_hend_words PF PH hS hp hL hspan hd0 hM hm hSTW hTH hws hspanp hspanm hH h0 hlast
    hχ
  exact tied_mid_zone hF hH h0F h0 hlF hlast hχ hp hL (by omega) (by omega) hw1 cFp cFm stp stm cb
    hfree hend

/-- **The tied case for the first internal head, from the source word.**  The inputs are exactly:
the tied signature (`hspanp`, `hspanm`, `hA1` at the first internal head `p` and `hspanp'`,
`hspanm'`, `hA1'` at the last internal head `(M - 1) p`: the case hypothesis "both largest
signatures are the same positive color of span `d`"), `SourceTiedWords` and `TiedHeights` of the
source word, `hconjF`, `hconjH` and `eq:free-first` (`hfree`); the mate board `CH`, `IH` is
arbitrary. -/
theorem firstHeadBetween_tied_words {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {p M w d L : ℕ} (hp : 1 ≤ p) (hL : w = 2 * d + 2 + L)
    (hspan : Prof.span PF = M * p + w) (hd0 : 0 < d) (hM : 2 ≤ M)
    (hm : Prof.span PH = Prof.span PF) (hSTW : SourceTiedWords PF p M w d)
    (hTH : TiedHeights PF p M w d)
    (hconjF : ∃ s, conjN PF = s + 1) (hconjH : ∃ s, conjN PH = s + 1)
    (hws : 1 * p + (d + 1) ≤ Prof.span PF + 1)
    (hspanp : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (0 : Fin (d + 1)) ∈ winSel (1 * p) d hws CH ∧ Fin.last d ∈ winSel (1 * p) d hws IH ∧
        NoStart (winSel (1 * p) d hws CH) (winSel (1 * p) d hws IH))
    (hspanm : ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' →
      (0 : Fin (d + 1)) ∈ winSel (1 * p) d hws CH' ∧ Fin.last d ∈ winSel (1 * p) d hws IH' ∧
        NoStart (winSel (1 * p) d hws CH') (winSel (1 * p) d hws IH'))
    (hA1 : ∀ {n n' : ℕ} (P : Profile n) (P' : Profile n') (hs : Prof.span P = d)
      (hs' : Prof.span P' = d),
      blk (hm ▸ Prof.properPaddedInverse PH) (1 * p) (1 * p) (d + 1) =
        hs ▸ Prof.fullPaddedInverse P →
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (1 * p) (1 * p) (d + 1) =
        hs' ▸ Prof.fullPaddedInverse P' → Associated P.schur P'.schur)
    (hws' : (M - 1) * p + (d + 1) ≤ Prof.span PF + 1)
    (hspanp' : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (0 : Fin (d + 1)) ∈ winSel ((M - 1) * p) d hws' CH ∧
        Fin.last d ∈ winSel ((M - 1) * p) d hws' IH ∧
        NoStart (winSel ((M - 1) * p) d hws' CH) (winSel ((M - 1) * p) d hws' IH))
    (hspanm' : ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' →
      (0 : Fin (d + 1)) ∈ winSel ((M - 1) * p) d hws' CH' ∧
        Fin.last d ∈ winSel ((M - 1) * p) d hws' IH' ∧
        NoStart (winSel ((M - 1) * p) d hws' CH') (winSel ((M - 1) * p) d hws' IH'))
    (hA1' : ∀ {n n' : ℕ} (P : Profile n) (P' : Profile n') (hs : Prof.span P = d)
      (hs' : Prof.span P' = d),
      blk (hm ▸ Prof.properPaddedInverse PH) ((M - 1) * p) ((M - 1) * p) (d + 1) =
        hs ▸ Prof.fullPaddedInverse P →
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) ((M - 1) * p) ((M - 1) * p) (d + 1) =
        hs' ▸ Prof.fullPaddedInverse P' → Associated P.schur P'.schur)
    {CH IH : Finset (Fin (Prof.span PF + 1))}
    (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH)
      CH IH)
    (h0 : (0 : Fin (Prof.span PF + 1)) ∉ CH) (hlast : Fin.last (Prof.span PF) ∉ IH)
    (hfree : ∀ x, rhoRow w (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) ⬝ᵥ x
        = 0 →
      blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) p p (w + 1) *ᵥ x =
        blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) (M * p) (M * p)
          (w + 1) *ᵥ x) :
    FirstHeadBetween CH IH p (M * p) w (by omega)
      (by have := Nat.le_mul_of_pos_left p (show 0 < M by omega); omega)
      (by have := Nat.le_mul_of_pos_left p (show 0 < M by omega); omega) := by
  obtain ⟨-, -, -, -, -, -, hχ⟩ := span_head_boards_chi PF PH hS hm
  have hMp1 : 1 ≤ M * p := Nat.mul_pos (by omega) hp
  have hpM : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
  have hpM2 : 2 * p ≤ M * p := Nat.mul_le_mul_right p hM
  have hMm : (M - 1) * p = M * p - p := Nat.sub_mul M 1 p ▸ by simp
  have hwwp : M * p + w - p = (M - 1) * p + w := by omega
  -- mate cuts at the first internal head and at the terminal head
  have hF := Prof.isPaddedInverse_properPaddedInverse PF
  have h0F := Prof.properPadded_zero_notMem PF
  have hlF := Prof.properPadded_last_notMem PF
  have transfer : ∀ q, 1 ≤ q → q ≤ Prof.span PF → heightB PF.cells (q - 1) = 1 →
      heightB PF.cells (Prof.span PF - q) = 1 →
      IsCut (hm ▸ Prof.properPaddedInverse PH) q := by
    intro q h1 h2 h3 h4
    obtain ⟨a1, a2⟩ := source_cuts_of_heights PF h1 h2 h3 h4
    exact (isCut_transfer hF hH h0F h0 hlF hlast hχ a1 a2).1
  have ca : IsCut (hm ▸ Prof.properPaddedInverse PH) p :=
    transfer p hp (by omega) hTH.p1
      (by rw [show Prof.span PF - p = M * p + w - p by omega]; exact hTH.p2)
  have caw : IsCut (hm ▸ Prof.properPaddedInverse PH) (p + (w + 1)) :=
    transfer (p + (w + 1)) (by omega) (by omega)
      (by rw [show p + (w + 1) - 1 = p + w by omega]; exact hTH.pw)
      (by rw [show Prof.span PF - (p + (w + 1)) = M * p - p - 1 by omega]; exact hTH.Mpp)
  have cb : IsCut (hm ▸ Prof.properPaddedInverse PH) (M * p) :=
    transfer (M * p) hMp1 (by omega) hTH.Mp
      (by rw [show Prof.span PF - M * p = w by omega]; exact hTH.w_)
  -- the three zones
  have hmid := tied_mid_words PF PH hS hp hL hspan hd0 hM hm hSTW hTH hws hspanp hspanm hH h0 hlast
    hfree
  have wcs : WinCuts PF PH hm ((M - 1) * p) ((M - 1) * p + (d + 1)) := by
    refine winCuts_of_heights PF PH hS hm (Or.inr ⟨by rw [hMm]; omega, by omega, ?_, ?_⟩)
      ⟨by omega, by omega, ?_, ?_⟩
    · rw [hMm]; exact hTH.Mpp
    · rw [show Prof.span PF - (M - 1) * p = p + w by omega]; exact hTH.pw
    · rw [show (M - 1) * p + (d + 1) - 1 = M * p - p + d by omega]; exact hTH.Mpd
    · rw [show Prof.span PF - ((M - 1) * p + (d + 1)) = p + (w - d - 1) by omega]; exact hTH.pdL
  obtain ⟨hcs, hcsm⟩ := corner_ne_zero_of_span PF PH hS hm hd0 hws' wcs hspanp' hspanm'
  obtain ⟨R, C, hSW⟩ := hSTW.slots
  have htrail := tied_trail_cell_of_neutral PF PH hS hp hspan hd0 (by omega) hM hm
    (by rw [hMm]; exact hTH.Mpp)
    (by rw [show Prof.span PF - (M - 1) * p = p + w by omega]; exact hTH.pw)
    (by rw [show (M - 1) * p + d = M * p - p + d by omega]; exact hTH.Mpd)
    (by rw [show Prof.span PF - ((M - 1) * p + (d + 1)) = p + (w - d - 1) by omega]; exact hTH.pdL)
    hTH.Mp (by rw [show Prof.span PF - M * p = w by omega]; exact hTH.w_) hTH.J
    (by rw [show Prof.span PF - (M * p + (d + 1)) = w - d - 1 by omega]; exact hTH.dL) hTH.d_
    (by rw [show Prof.span PF - (d + 1) = M * p + (w - d - 1) by omega]; exact hTH.JL)
    hconjF hconjH (by omega) hws' (by omega) hcs hcsm hA1' (by omega) hSTW.neutral hSW
  exact firstHeadBetween_tied_slots PF PH hS hp hd0 hm (by omega) hws (by omega) (by omega)
    (by omega) hconjF hconjH hTH.p1
    (by rw [show Prof.span PF - p = M * p + w - p by omega]; exact hTH.p2) hTH.pd
    (by rw [show Prof.span PF - (p + (d + 1)) = M * p + w - (p + d + 1) by omega]; exact hTH.pd')
    hTH.d_ (by rw [show Prof.span PF - (d + 1) = M * p + (w - d - 1) by omega]; exact hTH.JL)
    hspanp hspanm hA1 hSW hM rfl (by omega) hH h0 hlast ca caw cb
    (htrail CH IH hH) hmid hfree

end SkewRestorationClock.Cell
