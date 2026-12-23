-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs10Phase.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs10Phase.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs10Phase.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs10Compound
import SkewRibbonRecognition.Completion.ActivationProofs5Landing

/-!
# Two matched mixed marks have the same phases and the same window lists

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-compound` and `ph:activation`
(`sec:comparison`), the mixed case.  For a matched pair `ω`, `ω'` of mixed (d) marks (equal width
`w`, equal period `S - w`, window agreement of the sources on both end windows):

* `mixed_phases_eq`: the phases `(s, t)` agree, the analog of `phases_eq` for case (d);
* `markRows_eq`, `mxYw_eq`: the mark row list `X_W` and the mark column list `Y_W` agree;
* `privRows_card_eq`: the private blocks have the same size, because the sources have the same
  number of rows.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open SkewGluing

/-- The data of a matched pair of marks that the compound identity uses: legal marks of the same
width `w` on the sources `E`, `U`, with the same attachment case, and window agreement of the
sources. -/
structure WindowPair (E U : Diagram) (w : ℕ) (ω ω' : MarkedInner) : Prop where
  legal : ω.IsLegal
  legal' : ω'.IsLegal
  hE : ω.E = E
  hU : ω'.E = U
  hw : ω.width = w
  hw' : ω'.width = w
  hcase : ω.case = ω'.case
  win : WindowAgree E U w

variable {E U : Diagram} {w : ℕ} {ω ω' : MarkedInner} {s t s' t' : ℤ}

section Matched

variable (h : WindowPair E U w ω ω')
include h

theorem matched_period : ω.period = (span E : ℤ) - w ∧ ω'.period = (span E : ℤ) - w := by
  have e1 := (period_span h.legal).2
  have e2 := (period_span h.legal').2
  have hs : (span E : ℤ) = span U := by rw [h.win.1]
  rw [h.hE] at e1
  rw [h.hU, ← hs] at e2
  have := h.hw
  have := h.hw'
  omega

theorem matched_period_eq : ω.period = ω'.period := by
  have := matched_period h; omega

theorem matched_span_eq : (span ω.E : ℤ) = span ω'.E := by
  rw [h.hE, h.hU, h.win.1]

theorem matched_width_eq : ω.width = ω'.width := by rw [h.hw, h.hw']

/-- The closed words of two matched sources agree on the low window `[0, w]`. -/
theorem matched_low {k : ℤ} (h0 : 0 ≤ k) (h1 : k ≤ w) :
    Xw ω.E k = Xw ω'.E k ∧ Yw ω.E k = Yw ω'.E k := by
  rcases h0.lt_or_eq with h0 | rfl
  · have := h.win.2 k (Or.inl ⟨by omega, h1⟩)
    rw [h.hE, h.hU]; exact this
  · simp [Xw_zero, Yw_zero]

/-- The closed words of two matched sources agree on the high window `[r, S]`. -/
theorem matched_high {x : ℤ} (h0 : 0 ≤ x) (h1 : x ≤ w) :
    Xw ω.E (ω.period + x) = Xw ω'.E (ω'.period + x) ∧
      Yw ω.E (ω.period + x) = Yw ω'.E (ω'.period + x) := by
  obtain ⟨hp, hp'⟩ := matched_period h
  have hw := h.hw
  have hspan : (span E : ℤ) = ω.period + w := by omega
  have hspan' : (span ω'.E : ℤ) = ω'.period + w := by
    rw [h.hU, ← h.win.1]; omega
  rcases (show x < w ∨ x = w by omega) with hx | hxw
  · have := h.win.2 ((span E : ℤ) - w + x) (Or.inr ⟨by omega, by omega⟩)
    rw [h.hE, h.hU] at *
    rw [show ω.period + x = (span E : ℤ) - w + x by omega,
      show ω'.period + x = (span E : ℤ) - w + x by omega]
    exact this
  · have hE := h.legal.1.1
    have hE' := h.legal'.1.1
    rw [show ω.period + x = (span ω.E : ℤ) by rw [h.hE]; omega,
      show ω'.period + x = (span ω'.E : ℤ) by omega,
      Xw_span (span_pos hE), Xw_span (span_pos hE'), Yw_span (span_pos hE), Yw_span (span_pos hE')]
    exact ⟨rfl, rfl⟩

end Matched

/-- A slot of a mixed mark is exactly a position of the low window where the column word falls
from `1` to `0` across one period. -/
theorem slot_char {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d) {s t : ℤ}
    (hph : μ.HasPhases s t) {x : ℤ} (h0 : 0 ≤ x) (h1 : x ≤ μ.width) :
    (x = s ∨ x = t) ↔ (Yw μ.E x = 1 ∧ Yw μ.E (μ.period + x) = 0) := by
  have a1 := mixed_Yw_high hl hc hph h0 h1
  obtain ⟨s1, s2, -, -⟩ := mixed_slots hl hc hph
  constructor
  · intro hx
    refine ⟨?_, by rw [a1, if_pos hx]⟩
    rcases hx with hx | hx <;> rw [hx] <;> assumption
  · rintro ⟨y1, y2⟩
    by_contra hn
    rw [a1, if_neg hn] at y2
    omega

section Matched2

variable (h : WindowPair E U w ω ω')
include h

variable (hc : ω.case = .d) (hph : ω.HasPhases s t) (hph' : ω'.HasPhases s' t')
include hc hph hph'

theorem mixed_phases_eq : s = s' ∧ t = t' := by
  have hc' : ω'.case = .d := h.hcase ▸ hc
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases h.legal hc hph
  obtain ⟨ht0', hts', hsv', -⟩ := mixed_phases h.legal' hc' hph'
  have hw := h.hw
  have hw' := h.hw'
  have hper := matched_period_eq h
  have iff1 : ∀ x : ℤ, 0 ≤ x → x ≤ w → ((x = s ∨ x = t) ↔ (x = s' ∨ x = t')) := by
    intro x hx0 hx1
    rw [slot_char h.legal hc hph hx0 (by omega), slot_char h.legal' hc' hph' hx0 (by omega)]
    have b := matched_high h hx0 hx1
    have c := matched_low h hx0 hx1
    rw [c.2, b.2]
  have hs : s = s' := by
    have h1 := (iff1 s (by omega) (by omega)).mp (Or.inl rfl)
    have h2 := (iff1 s' (by omega) (by omega)).mpr (Or.inl rfl)
    omega
  refine ⟨hs, ?_⟩
  have h1 := (iff1 t (by omega) (by omega)).mp (Or.inr rfl)
  have h2 := (iff1 t' (by omega) (by omega)).mpr (Or.inr rfl)
  omega

end Matched2

section Lists

variable (h : WindowPair E U w ω ω')
include h

theorem markRows_eq : markRows ω = markRows ω' := by
  ext x
  simp only [markRows, Finset.mem_filter, Finset.mem_Icc, matched_width_eq h]
  constructor
  · rintro ⟨hx, h1⟩
    exact ⟨hx, by rw [← (matched_low h hx.1 (by have := h.hw'; omega)).1]; exact h1⟩
  · rintro ⟨hx, h1⟩
    exact ⟨hx, by rw [(matched_low h hx.1 (by have := h.hw'; omega)).1]; exact h1⟩

theorem mxYw_eq : mxYw ω = mxYw ω' := by
  ext x
  simp only [mxYw, Finset.mem_filter, Finset.mem_Icc, matched_width_eq h]
  constructor
  · rintro ⟨hx, h1⟩
    exact ⟨hx, by rw [← (matched_low h hx.1 (by have := h.hw'; omega)).2]; exact h1⟩
  · rintro ⟨hx, h1⟩
    exact ⟨hx, by rw [(matched_low h hx.1 (by have := h.hw'; omega)).2]; exact h1⟩

theorem matched_card_betaX (hs : cellSchur E = cellSchur U) (hE : IsConnectedSkew E)
    (hU : IsConnectedSkew U) : (betaX E).card = (betaX U).card := by
  have c1 : (betaX E).card = (cellProfile E).1 + 1 := by
    unfold betaX
    rw [Finset.card_image_of_injective _ (cellProfile E).2.xi_strictAnti.injective]
    simp
  have c2 : (betaX U).card = (cellProfile U).1 + 1 := by
    unfold betaX
    rw [Finset.card_image_of_injective _ (cellProfile U).2.xi_strictAnti.injective]
    simp
  have := congrArg MvPolynomial.totalDegree hs
  rw [cellSchur_of_isConnectedSkew hE, cellSchur_of_isConnectedSkew hU, totalDegree_schur,
    totalDegree_schur] at this
  omega


omit h in
theorem sum_split (f : ℤ → ℤ) {v r S : ℤ} (hv : 1 ≤ v) (hvr : v < r) (hrS : r ≤ S) :
    ∑ k ∈ Finset.Icc 1 S, f k =
      ∑ k ∈ Finset.Icc 1 v, f k + ∑ k ∈ Finset.Ioo v r, f k + ∑ k ∈ Finset.Icc r S, f k := by
  have e : Finset.Icc 1 S = (Finset.Icc 1 v ∪ Finset.Ioo v r) ∪ Finset.Icc r S := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioo]; omega
  rw [e, Finset.sum_union, Finset.sum_union]
  · rw [Finset.disjoint_left]; intro k; simp only [Finset.mem_Icc, Finset.mem_Ioo]; omega
  · rw [Finset.disjoint_left]; intro k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioo]
    omega

omit h in
theorem card_filter_eq_sum_Xw (D : Diagram) (hD : IsConnectedSkew D) (a b : ℤ) (ha : 0 ≤ a)
    (hb : b ≤ span D) :
    (((Finset.Icc a b).filter fun k => Xw D k = 1).card : ℤ) = ∑ k ∈ Finset.Icc a b, Xw D k := by
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  rcases Xw_bit hD (k := k) (by omega) (by omega) with h | h <;> simp [h]

omit h in
theorem card_betaX_sum (D : Diagram) (hD : IsConnectedSkew D) :
    ((betaX D).card : ℤ) = ∑ k ∈ Finset.Icc 1 (span D : ℤ), Xw D k := by
  rw [← card_filter_eq_sum_Xw D hD 1 (span D : ℤ) (by norm_num) le_rfl]
  congr 2
  ext k
  rw [mem_betaX_iff_Xw hD, Finset.mem_filter, Finset.mem_Icc]
  tauto

omit h in
theorem privRows_card_sum (μ : MarkedInner) (hl : μ.IsLegal) :
    ((privRows μ).card : ℤ) = ∑ k ∈ Finset.Ioo (μ.width : ℤ) μ.period, Xw μ.E k := by
  have hE := hl.1.1
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have : privRows μ = (Finset.Ioo (μ.width : ℤ) μ.period).filter fun k => Xw μ.E k = 1 := rfl
  rw [this, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Ioo] at hk
  rcases Xw_bit hE (k := k) (by omega) (by omega) with h | h <;> simp [h]

omit h in
theorem privRows_card_eq (hs : cellSchur E = cellSchur U) (hE : IsConnectedSkew E)
    (hU : IsConnectedSkew U) (hc : ω.case = .d) (hph : ω.HasPhases s t)
    (hph' : ω'.HasPhases s' t') (h : WindowPair E U w ω ω') :
    (privRows ω).card = (privRows ω').card := by
  have hc' : ω'.case = .d := h.hcase ▸ hc
  have hnar := h.legal.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hp, hp'⟩ := matched_period h
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases h.legal hc hph
  have hw := h.hw
  have hw' := h.hw'
  have hper := matched_period_eq h
  have hspE : (span E : ℤ) = ω.period + w := by omega
  have t1 := card_betaX_sum E hE
  have t2 := card_betaX_sum U hU
  have hcard := matched_card_betaX h hs hE hU
  have hspU : (span U : ℤ) = span E := by rw [h.win.1]
  rw [hspU] at t2
  have s1 := sum_split (Xw E) (v := w) (r := ω.period) (S := span E) (by omega) (by omega)
    (by omega)
  have s2 := sum_split (Xw U) (v := w) (r := ω.period) (S := span E) (by omega) (by omega)
    (by omega)
  have low : ∑ k ∈ Finset.Icc 1 (w : ℤ), Xw E k = ∑ k ∈ Finset.Icc 1 (w : ℤ), Xw U k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have := (matched_low h (k := k) (by omega) (by omega)).1
    rwa [h.hE, h.hU] at this
  have hi : ∑ k ∈ Finset.Icc ω.period (span E : ℤ), Xw E k =
      ∑ k ∈ Finset.Icc ω.period (span E : ℤ), Xw U k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have := (matched_high h (x := k - ω.period) (by omega) (by omega)).1
    rw [h.hE, h.hU, ← hper, show ω.period + (k - ω.period) = k by ring] at this
    exact this
  have m1 := privRows_card_sum ω h.legal
  have m2 := privRows_card_sum ω' h.legal'
  rw [h.hE, hw] at m1
  rw [h.hU, hw', ← hper] at m2
  have hcz : ((betaX E).card : ℤ) = (betaX U).card := by exact_mod_cast hcard
  have : ((privRows ω).card : ℤ) = (privRows ω').card := by
    rw [m1, m2]
    omega
  exact_mod_cast this

end Lists

end SkewRibbonRecognition.Comparison
