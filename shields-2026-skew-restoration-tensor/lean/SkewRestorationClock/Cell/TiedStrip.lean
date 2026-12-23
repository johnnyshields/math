/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TiedStrip.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.TiedWordsC
import SkewRestorationClock.Cell.SourceCompose
import SkewRestorationClock.Operators.TiedWords
import SkewRestorationClock.Operators.TiedMateCuts
import SkewRestorationClock.Operators.Tied2Conj
import SkewRestorationClock.Strip.Bounds

/-!
# The tied case for the strip source

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:tied`): "The source neutral head has separate components `[0, d]`, `[w - d, w]`, so
`2 d < w`.  [...] Thus the two cuts separating the middle hold through both ends and transfer."

* `tiedHeights_of_compose`: for the strip `ω ∘ R` of a row outer, `TiedHeights` follow from the cut
  of the mate at the end of the leading component of the first internal head (both readings): the
  heights `H(p + d)`, `H(N - (p + d + 1))` of the source by `source_heights_of_mate_cuts`, the
  other tied-window heights by `tied_ends_full` and `tied_heights_internal`, the heights at the
  block ends by `heightB_compose_private`, `heightB_compose_head`;
* `conj_of_signature`: `hconjF`, `hconjH` from the crossing at `p + 1` of the source board
  (`source_cross_pos`, `conjN_pos_of_cross`);
* `firstHeadBetween_tied_strip`: the tied case for the first internal head of a strip source with
  inputs the tied signature at `p`, the mate cuts after the leading component and `eq:free-first`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words
  SkewRestorationClock.Ribbon SkewRestorationClock.Strip Matrix PowerSeries

/-- **The heights of the tied windows of the strip of a row outer** from the cut of the mate after
the leading component of the first internal head (both readings). -/
theorem tiedHeights_of_compose {r r' : ℕ} {PF : Profile (r + 1)} {PH : Profile (r' + 1)}
    {ω : MarkedInner} {s t p M d : ℕ} (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {R : Diagram} (hR : IsConnectedSkew R) (hspR : span R = M)
    (hRrow : ∀ i, 1 ≤ i → i ≤ M → wordY R i = 0) (hM : 2 ≤ M) (hsep : 2 * d + 1 ≤ ω.width)
    (hPF : PF.cells = ω.compose R) (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF)
    (c1 : IsCut (hm ▸ Prof.properPaddedInverse PH) (p + (d + 1)))
    (c2 : IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (p + (d + 1))) :
    TiedHeights PF p M ω.width d := by
  have hC := hω.isConnectedSkew_compose hR
  have hsp := span_compose_nat hω hp hR
  have hw := width_lt_of_legal hω hp
  have hspanPF : Prof.span PF = M * p + ω.width := by
    have := Prof.span_cells (P := PF)
    unfold Prof.span
    rw [← this, hPF, hsp, hspR]
  obtain ⟨hs, ht, hmix⟩ := phases_le hω hph
  have hcw := closedWord_wordX_wordY hC
  set w := ω.width with hwdef
  set X := wordX (ω.compose R) with hX
  set Y := wordY (ω.compose R) with hY
  set H0 := headLists X Y p w 0 with hH0
  have e0 : headLists X Y p w 0 = slotHead ω.case s t H0.1 H0.2 0 1 := by
    have := compose_head_eq hω hp hf hph hR (j := 0) (by omega)
    rw [wordX_zero, wordY_zero] at this
    exact this
  have eM : headLists X Y p w M = slotHead ω.case s t H0.1 H0.2 1 0 := by
    have := compose_head_eq hω hp hf hph hR (j := M) (by omega)
    have hX1 : wordX R M = 1 := by rw [← hspR]; exact wordX_span hR
    have hY0 : wordY R M = 0 := by rw [← hspR]; exact wordY_span hR
    rw [hX1, hY0] at this
    exact this
  have e1 : headLists X Y p w 1 = slotHead ω.case s t H0.1 H0.2 0 0 := by
    have := compose_head_eq hω hp hf hph hR (j := 1) (by omega)
    rw [wordX_row_eq_zero hR hspR hRrow (le_refl 1) (by omega),
      hRrow 1 (le_refl 1) (by omega)] at this
    exact this
  have hcut : ∀ j, j < M → wordHeight X Y ((j + 1) * p - 1) = 1 := by
    intro j hj
    have := heightB_compose_private hω hp hf hR (j := j) (by omega)
    rw [heightB_row hR hspR hRrow (j := j) hj] at this
    exact this
  have hbin : ∀ k, k ≤ M * p + w → (X k = 0 ∨ X k = 1) ∧ (Y k = 0 ∨ Y k = 1) :=
    fun k hk => hcw.binary_le (by rw [hsp, hspR]; omega)
  have hpos : ∀ k, k < M * p + w → 0 < wordHeight X Y k :=
    fun k hk => hcw.height_pos k (by rw [hsp, hspR]; omega)
  have hneutral : ∀ j, 1 ≤ j → j < M → headLists X Y p w j = headLists X Y p w 1 :=
    fun j hj1 hjM => headLists_compose_row_neutral hω hp hf hph hR hspR hRrow hj1 hjM
  have hdw : d + 1 ≤ w := by omega
  -- the heights at the first internal head from the mate cuts
  obtain ⟨hpd, hpd'⟩ := source_heights_of_mate_cuts PF PH hS hm (q := p + (d + 1)) (by omega)
    (by have : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega); omega) c1 c2
  rw [hPF] at hpd hpd'
  rw [hspanPF] at hpd'
  have hpd1 : wordHeight X Y (1 * p + d) = 1 := by
    have : p + (d + 1) - 1 = 1 * p + d := by omega
    rw [this] at hpd; exact hpd
  have hpd2 : wordHeight X Y (M * p + w - (1 * p + d + 1)) = 1 := by
    have : M * p + w - (p + (d + 1)) = M * p + w - (1 * p + d + 1) := by omega
    rw [this] at hpd'; exact hpd'
  obtain ⟨hlead, htrail⟩ := heights_head_one_of_internal X Y (M := M) (p := p) (w := w) (d := d)
    (t := 1) (by omega) hdw le_rfl (by omega) hbin hneutral hcut hpd1 hpd2
  have h := tied_ends_full X Y (M := M) (p := p) (w := w) (d := d) ω.case s t H0.1 H0.2 hmix
    (by omega) hdw (by omega) hM hbin hpos hcut e0 eM (Or.inl e1) hlead htrail
  -- the heights of the internal head `M - 1`
  obtain ⟨hMd, -⟩ := tied_heights_internal X Y (M := M) (p := p) (w := w) (d := d) (t := M - 1)
    (by omega) hdw (by omega) (by omega) hbin hneutral hcut hlead htrail
  have hh : ∀ k, heightB PF.cells k = wordHeight X Y k := fun k => by rw [hPF]; rfl
  have hp1 : 1 ≤ p := by omega
  have hMp : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
  have hhead : ∀ j, j < M → wordHeight X Y (j * p + w) = 1 := fun j hj => by
    have := heightB_compose_head hω hp hf hR (j := j) (by omega)
    rw [heightB_row hR hspR hRrow (j := j) hj] at this
    exact this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hh]; exact h.1
  · rw [hh]; exact h.2.2.1
  · rw [hh]; exact h.2.2.2.1
  · rw [hh, show M * p + (w - d - 1) = M * p + w - (d + 1) by omega]; exact h.2.1
  · rw [hh]; simpa using hhead 0 (by omega)
  · rw [hh]; have := hcut (M - 1) (by omega); rwa [show M - 1 + 1 = M by omega] at this
  · rw [hh]; have := hcut 0 (by omega); simpa using this
  · rw [hh]
    have := hhead (M - 1) (by omega)
    rwa [show (M - 1) * p + w = M * p + w - p by
      rw [Nat.sub_mul]; simp only [one_mul]; omega] at this
  · rw [hh]; simpa using hpd1
  · rw [hh, show M * p + w - (p + d + 1) = M * p + w - (1 * p + d + 1) by omega]; exact hpd2
  · rw [hh]; exact htrail
  · rw [hh]
    have := hMd
    rwa [show (M - 1) * p + d = M * p - p + d by rw [Nat.sub_mul]; simp only [one_mul]] at this
  · rw [hh]; simpa using hhead 1 (by omega)
  · rw [hh]
    have := hcut (M - 2) (by omega)
    rwa [show M - 2 + 1 = M - 1 by omega, show (M - 1) * p - 1 = M * p - p - 1 by
      rw [Nat.sub_mul]; simp only [one_mul]] at this

/-- **`hconjF`, `hconjH` from the tied signature.**  The source board crosses at `p + 1` (the
leading component of the first internal head is connected), so neither conjugate diagram is
degenerate (`conjN_pos_of_cross`). -/
theorem conj_of_signature {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {p M w d : ℕ} (hp : 1 ≤ p) (hsep : 2 * d + 1 ≤ w)
    (hspan : Prof.span PF = M * p + w) (hd0 : 0 < d) (hM : 2 ≤ M)
    (hm : Prof.span PH = Prof.span PF) (hTH : TiedHeights PF p M w d)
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
    : (∃ s, conjN PF = s + 1) ∧ (∃ s, conjN PH = s + 1) := by
  have hpM2 : 2 * p ≤ M * p := Nat.mul_le_mul_right p hM
  have hF := Prof.isPaddedInverse_properPaddedInverse PF
  obtain ⟨eF, heF⟩ := exists_sorted_pairing (padded_card_eq hF)
  have hweak := padded_col_le_row hF eF heF
  have wc1 : WinCuts PF PH hm (1 * p) (1 * p + (d + 1)) := by
    refine winCuts_of_heights PF PH hS hm (Or.inr ⟨by omega, by omega, ?_, ?_⟩)
      ⟨by omega, by omega, ?_, ?_⟩
    · simpa using hTH.p1
    · rw [show Prof.span PF - 1 * p = M * p + w - p by omega]; exact hTH.p2
    · rw [show 1 * p + (d + 1) - 1 = p + d by omega]; exact hTH.pd
    · rw [show Prof.span PF - (1 * p + (d + 1)) = M * p + w - (p + d + 1) by omega]; exact hTH.pd'
  have wc0 : WinCuts PF PH hm (0 * p) (d + 1) := by
    refine winCuts_of_heights PF PH hS hm (Or.inl (by simp)) ⟨by omega, by omega, ?_, ?_⟩
    · simpa using hTH.d_
    · rw [show Prof.span PF - (d + 1) = M * p + (w - d - 1) by omega]; exact hTH.JL
  obtain ⟨hcP, -⟩ := source_cross_pos p PF PH hS 1 hm wc1 wc0 hd0 hws hspanp hspanm eF heF hweak
  exact conjN_pos_of_cross PF PH hS hm (q := p + 1) (by omega) (by omega) eF heF hweak
    (hcP (p + 1) (by omega) (by omega))

/-- **The tied case for the first internal head of a strip source.**  `PF` is the profile of the
strip `ω ∘ R`, `R` a row outer of span `M ≥ 2`.  The inputs are exactly: the tied signature at the
first internal head (`hspanp`, `hspanm`, `hA1`), the cuts of the mate after the leading component
of that head in both readings (`c1`, `c2`), and `eq:free-first` (`hfree`); `2 d + 1 ≤ w` is
`2 d + 1 ≤ w`. -/
theorem firstHeadBetween_tied_strip {r r' : ℕ} {PF : Profile (r + 1)} (PH : Profile (r' + 1))
    {ω : MarkedInner} {s t p M d : ℕ} (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {R : Diagram} (hR : IsConnectedSkew R) (hspR : span R = M)
    (hRrow : ∀ i, 1 ≤ i → i ≤ M → wordY R i = 0) (hM : 2 ≤ M) (hsep : 2 * d + 1 ≤ ω.width)
    (hPF : PF.cells = ω.compose R) (hspan : Prof.span PF = M * p + ω.width)
    (hS : PF.schur = PH.schur) (hd0 : 0 < d) (hm : Prof.span PH = Prof.span PF)
    (c1 : IsCut (hm ▸ Prof.properPaddedInverse PH) (p + (d + 1)))
    (c2 : IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (p + (d + 1)))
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
    {CH IH : Finset (Fin (Prof.span PF + 1))}
    (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH)
      CH IH)
    (h0 : (0 : Fin (Prof.span PF + 1)) ∉ CH) (hlast : Fin.last (Prof.span PF) ∉ IH)
    (hfree : ∀ x, rhoRow ω.width (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)
        ⬝ᵥ x = 0 →
      blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) p p
          (ω.width + 1) *ᵥ x =
        blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) (M * p) (M * p)
          (ω.width + 1) *ᵥ x) :
    FirstHeadBetween CH IH p (M * p) ω.width (by omega)
      (by have := Nat.le_mul_of_pos_left p (show 0 < M by omega); omega)
      (by have := Nat.le_mul_of_pos_left p (show 0 < M by omega); omega) := by
  have hTH := tiedHeights_of_compose hω hp hf hph hR hspR hRrow hM hsep hPF hS hm c1 c2
  have hp1 : 1 ≤ p := by omega
  have hSTW := sourceTiedWords_of_compose (PF := PF) hω hp hf hph hR hspR hRrow hM hsep hPF
    hTH.pd hTH.pdL
  have hconj := conj_of_signature PF PH hS hp1 hsep hspan hd0 hM hm hTH hws hspanp hspanm
  exact firstHeadBetween_tied_words_c PF PH hS hp1 hsep hspan hd0 hM hm hSTW hTH hconj.1 hconj.2 hws
    hspanp hspanm hA1 hH h0 hlast hfree

end SkewRestorationClock.Cell
