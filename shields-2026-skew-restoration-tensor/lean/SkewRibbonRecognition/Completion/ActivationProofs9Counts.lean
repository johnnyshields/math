-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs9Counts.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs9Counts.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs9Counts.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.MixedBlocks
import SkewRibbonRecognition.Cofaces.TwoCopyOrdinary
import SkewRibbonRecognition.Cofaces.TwoCopyMatrix

/-!
# The lists of a mixed (d) source interlace

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-compound` (`app:physical`).  For a
legal mixed (d) mark `μ` of width `v`, period `r` and phases `(t, s)`, with `X_W = X_J ∩ [0, v]`
(`markRows`), `Y_W = Y_J ∩ [0, v]` (`mxYw`) and `B`, `C` the private lists (`privRows`,
`privCols`):

* `count_markCols_le`: the lists `X_W` and `Y_W \ {t}` interlace in the threshold-count sense, so
  the block `G_t = JT(X_W, Y_W \ {t})` has interlaced decreasing enumerations;
* `count_privCols_le`: the same for `B` and `C`.

Both follow from the heights `1` at `v` and `r - 1` and the positivity of the height word.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open SkewGluing

variable {μ : MarkedInner} {s t : ℤ}

/-- The column list `Y_W = Y_J ∩ [0, v]` of the mark window. -/
noncomputable def mxYw (μ : MarkedInner) : Finset ℤ :=
  (Finset.Icc 0 (μ.width : ℤ)).filter fun y => Yw μ.E y = 1

theorem markCols_eq : markCols μ t = (mxYw μ).erase t := rfl

section Words

variable (hl : μ.IsLegal) (hc : μ.case = .d) (hph : μ.HasPhases s t)
include hl hc hph

/-- The closed words of a mixed finer, collected. -/
theorem mixedWords :
    0 ≤ t ∧ t < s ∧ s ≤ μ.width ∧ 1 ≤ (μ.width : ℤ) ∧ (μ.width : ℤ) < μ.period ∧
      (span μ.E : ℤ) = μ.period + μ.width ∧ hwd μ.E μ.width = 1 ∧
      hwd μ.E (μ.period - 1) = 1 ∧ (∀ k, 0 ≤ k → k < μ.period + μ.width → 1 ≤ hwd μ.E k) := by
  obtain ⟨ht0, hts, hsv, hv⟩ := mixed_phases hl hc hph
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨h1, h2, -⟩ := mixed_heights hl
  have hE := hl.1.1
  exact ⟨ht0, hts, hsv, hv, by omega, hsp, h1, h2, fun k hk0 hk1 => hwd_pos hE hk0 (by omega)⟩

theorem mem_mxYw {y : ℤ} : y ∈ mxYw μ ↔ (0 ≤ y ∧ y ≤ μ.width) ∧ Yw μ.E y = 1 := by
  simp [mxYw, Finset.mem_Icc]

theorem mem_markRows {x : ℤ} : x ∈ markRows μ ↔ (0 ≤ x ∧ x ≤ μ.width) ∧ Xw μ.E x = 1 := by
  simp [markRows, Finset.mem_Icc]

theorem mem_privRows {x : ℤ} :
    x ∈ privRows μ ↔ ((μ.width : ℤ) < x ∧ x < μ.period) ∧ Xw μ.E x = 1 := by
  simp [privRows, Finset.mem_Ioo]

theorem mem_privCols {x : ℤ} :
    x ∈ privCols μ ↔ ((μ.width : ℤ) < x ∧ x < μ.period) ∧ Yw μ.E x = 1 := by
  simp [privCols, Finset.mem_Ioo]

/-- The threshold count of the mark rows, as a sum of the row word. -/
theorem count_markRows (θ : ℤ) (hθ : 1 ≤ θ) :
    (((markRows μ).filter (θ ≤ ·)).card : ℤ) = ∑ k ∈ Finset.Icc θ (μ.width : ℤ), Xw μ.E k := by
  obtain ⟨-, -, hsv, hv1, hvr, hsp, -⟩ := mixedWords hl hc hph
  have hJ := hl.1.1
  rw [← card_filter_word _ _ _ fun k hk => by
    rw [Finset.mem_Icc] at hk; exact Xw_bit hJ (by omega) (by omega)]
  congr 2
  ext k; simp only [mem_markRows hl hc hph, Finset.mem_filter, Finset.mem_Icc]; omega

theorem count_mxYw (θ : ℤ) (hθ : 1 ≤ θ) :
    (((mxYw μ).filter (θ ≤ ·)).card : ℤ) = ∑ k ∈ Finset.Icc θ (μ.width : ℤ), Yw μ.E k := by
  obtain ⟨-, -, hsv, hv1, hvr, hsp, -⟩ := mixedWords hl hc hph
  have hJ := hl.1.1
  rw [← card_filter_word _ _ _ fun k hk => by
    rw [Finset.mem_Icc] at hk; exact Yw_bit hJ (by omega) (by omega)]
  congr 2
  ext k; simp only [mem_mxYw hl hc hph, Finset.mem_filter, Finset.mem_Icc]; omega

theorem count_privRows (θ : ℤ) (hθ : (μ.width : ℤ) < θ) :
    (((privRows μ).filter (θ ≤ ·)).card : ℤ) = ∑ k ∈ Finset.Icc θ (μ.period - 1), Xw μ.E k := by
  obtain ⟨-, -, hsv, hv1, hvr, hsp, -⟩ := mixedWords hl hc hph
  have hJ := hl.1.1
  rw [← card_filter_word _ _ _ fun k hk => by
    rw [Finset.mem_Icc] at hk; exact Xw_bit hJ (by omega) (by omega)]
  congr 2
  ext k; simp only [mem_privRows hl hc hph, Finset.mem_filter, Finset.mem_Icc]; omega

theorem count_privCols (θ : ℤ) (hθ : (μ.width : ℤ) < θ) :
    (((privCols μ).filter (θ ≤ ·)).card : ℤ) = ∑ k ∈ Finset.Icc θ (μ.period - 1), Yw μ.E k := by
  obtain ⟨-, -, hsv, hv1, hvr, hsp, -⟩ := mixedWords hl hc hph
  have hJ := hl.1.1
  rw [← card_filter_word _ _ _ fun k hk => by
    rw [Finset.mem_Icc] at hk; exact Yw_bit hJ (by omega) (by omega)]
  congr 2
  ext k; simp only [mem_privCols hl hc hph, Finset.mem_filter, Finset.mem_Icc]; omega

/-- On `[θ, v]`, `θ ≥ 1`, the word difference is `1 - hwd (θ - 1)`. -/
theorem sum_window (θ : ℤ) (hθ0 : 1 ≤ θ) (hθv : θ ≤ μ.width) :
    ∑ k ∈ Finset.Icc θ (μ.width : ℤ), Yw μ.E k - ∑ k ∈ Finset.Icc θ (μ.width : ℤ), Xw μ.E k =
      1 - hwd μ.E (θ - 1) := by
  obtain ⟨-, -, hsv, hv1, hvr, hsp, hHv, -⟩ := mixedWords hl hc hph
  rw [← Finset.sum_sub_distrib]
  have := hwd_sub μ.E (k₁ := θ - 1) (k₂ := μ.width) (by omega) (by omega)
  rw [hHv, show θ - 1 + 1 = θ by ring] at this
  linarith

/-- On `[θ, r - 1]`, `θ > v`, the word difference is `1 - hwd (θ - 1)`. -/
theorem sum_private (θ : ℤ) (hθ0 : (μ.width : ℤ) < θ) (hθv : θ ≤ μ.period) :
    ∑ k ∈ Finset.Icc θ (μ.period - 1), Yw μ.E k - ∑ k ∈ Finset.Icc θ (μ.period - 1), Xw μ.E k =
      1 - hwd μ.E (θ - 1) := by
  obtain ⟨-, -, hsv, hv1, hvr, hsp, hHv, hHr, -⟩ := mixedWords hl hc hph
  rw [← Finset.sum_sub_distrib]
  have := hwd_sub μ.E (k₁ := θ - 1) (k₂ := μ.period - 1) (by omega) (by omega)
  rw [hHr, show θ - 1 + 1 = θ by ring] at this
  linarith

theorem card_markRows_pos_aux : (mxYw μ).card = (markRows μ).card + 1 := by
  have := legal_low_card hl
  have e1 : (mxYw μ).card = (((Finset.Icc (0 : ℤ) μ.width).filter (fun i => Yw μ.E i = 1)).card) :=
    rfl
  have e2 : (markRows μ).card = (((Finset.Icc (0 : ℤ) μ.width).filter (fun i => Xw μ.E i = 1)).card) :=
    rfl
  omega

theorem t_mem : t ∈ mxYw μ := by
  obtain ⟨ht0, hts, hsv, hv, -⟩ := mixedWords hl hc hph
  rw [mem_mxYw hl hc hph]
  exact ⟨⟨ht0, by omega⟩, (mixed_slots hl hc hph).2.1⟩

theorem s_mem : s ∈ mxYw μ := by
  obtain ⟨ht0, hts, hsv, hv, -⟩ := mixedWords hl hc hph
  rw [mem_mxYw hl hc hph]
  exact ⟨⟨by omega, hsv⟩, (mixed_slots hl hc hph).1⟩

/-- **The mark lists interlace.** -/
theorem count_markCols_le (θ : ℤ) :
    ((markCols μ t).filter (θ ≤ ·)).card ≤ ((markRows μ).filter (θ ≤ ·)).card := by
  obtain ⟨ht0, hts, hsv, hv1, hvr, hsp, hHv, hHr, hpos⟩ := mixedWords hl hc hph
  have hcard : (markCols μ t).card = (markRows μ).card := markCols_card hl hc hph
  by_cases h0 : θ ≤ 0
  · rw [Finset.filter_true_of_mem fun x hx => by
      simp only [markCols, Finset.mem_filter, Finset.mem_Icc, Finset.mem_erase] at hx ⊢; omega,
      Finset.filter_true_of_mem fun x hx => by
      simp only [mem_markRows hl hc hph] at hx; omega]
    exact hcard.le
  by_cases hv : (μ.width : ℤ) < θ
  · rw [Finset.filter_false_of_mem fun x hx => by
      simp only [markCols, Finset.mem_filter, Finset.mem_Icc, Finset.mem_erase] at hx ⊢; omega]
    exact Nat.zero_le _
  have h1 : (((markCols μ t).filter (θ ≤ ·)).card : ℤ) =
      ∑ k ∈ Finset.Icc θ (μ.width : ℤ), Yw μ.E k - if θ ≤ t then 1 else 0 := by
    rw [← count_mxYw hl hc hph θ (by omega)]
    by_cases hθt : θ ≤ t
    · rw [ite_eq_left hθt, markCols_eq]
      have : (mxYw μ).filter (θ ≤ ·) = insert t (((mxYw μ).erase t).filter (θ ≤ ·)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hk : k = t
          · exact Or.inl hk
          · exact Or.inr ⟨⟨hk, h1⟩, h2⟩
        · rintro (rfl | ⟨⟨-, h1⟩, h2⟩)
          · exact ⟨t_mem hl hc hph, hθt⟩
          · exact ⟨h1, h2⟩
      rw [this, Finset.card_insert_of_notMem (by simp)]
      push_cast; ring
    · rw [ite_eq_right hθt, sub_zero, markCols_eq]
      congr 2
      ext k; simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨by omega, h1⟩, h2⟩
  have h2 := count_markRows hl hc hph θ (by omega)
  have h3 := sum_window hl hc hph θ (by omega) (by omega)
  have := hpos (θ - 1) (by omega) (by omega)
  have : (if θ ≤ t then (1 : ℤ) else 0) ≥ 0 := by split_ifs <;> omega
  omega

/-- **The private lists interlace.** -/
theorem count_privCols_le (θ : ℤ) :
    ((privCols μ).filter (θ ≤ ·)).card ≤ ((privRows μ).filter (θ ≤ ·)).card := by
  obtain ⟨ht0, hts, hsv, hv1, hvr, hsp, hHv, hHr, hpos⟩ := mixedWords hl hc hph
  by_cases h0 : θ ≤ μ.width
  · rw [Finset.filter_true_of_mem fun x hx => by
      simp only [mem_privCols hl hc hph] at hx; omega,
      Finset.filter_true_of_mem fun x hx => by
      simp only [mem_privRows hl hc hph] at hx; omega]
    exact (privCols_card hl).le
  by_cases hv : μ.period - 1 < θ
  · rw [Finset.filter_false_of_mem fun x hx => by
      simp only [mem_privCols hl hc hph] at hx; omega]
    exact Nat.zero_le _
  have h1 := count_privCols hl hc hph θ (by omega)
  have h2 := count_privRows hl hc hph θ (by omega)
  have h3 := sum_private hl hc hph θ (by omega) (by omega)
  have := hpos (θ - 1) (by omega) (by omega)
  omega

/-- The closed word of the high window: `hwd (r + x) = 1 + hwd x - [s ≤ x] - [t ≤ x]` on `[0, v]`. -/
theorem hwd_shift (x : ℤ) (h0 : 0 ≤ x) (h1 : x ≤ μ.width) :
    hwd μ.E (μ.period + x) =
      1 + hwd μ.E x - (if s ≤ x then 1 else 0) - (if t ≤ x then 1 else 0) := by
  obtain ⟨ht0, hts, hsv, hv1, hvr, hsp, hHv, hHr, hpos⟩ := mixedWords hl hc hph
  obtain ⟨hY1, hY2, -, -⟩ := mixed_slots hl hc hph
  have key : ∀ n : ℕ, (n : ℤ) ≤ μ.width →
      hwd μ.E (μ.period + n) =
        1 + hwd μ.E n - (if s ≤ (n : ℤ) then 1 else 0) - (if t ≤ (n : ℤ) then 1 else 0) := by
    intro n
    induction n with
    | zero =>
      intro _
      have e1 := hwd_succ μ.E (k := μ.period - 1) (by omega)
      rw [show μ.period - 1 + 1 = μ.period by ring, hHr] at e1
      have hX := mixed_Xw_high hl hc hph (x := 0) le_rfl (by omega)
      have hY := mixed_Yw_high hl hc hph (x := 0) le_rfl (by omega)
      rw [add_zero] at hX hY
      rw [Xw_zero] at hX
      rw [Yw_zero] at hY
      simp only [Nat.cast_zero, add_zero, hwd_zero]
      rw [e1, hX]
      by_cases h : t = 0
      · rw [if_pos (Or.inr h.symm)] at hY
        rw [hY, ite_eq_right (by omega), ite_eq_left (by omega)]; ring
      · rw [if_neg (by omega)] at hY
        rw [hY, ite_eq_right (by omega), ite_eq_right (by omega)]; ring
    | succ n ih =>
      intro hn
      have ih := ih (by omega)
      have hn0 : (0 : ℤ) ≤ n := by omega
      have e1 := hwd_succ μ.E (k := μ.period + n) (by omega)
      have e2 := hwd_succ μ.E (k := (n : ℤ)) hn0
      have hX := mixed_Xw_high hl hc hph (x := (n : ℤ) + 1) (by omega) (by push_cast at hn; omega)
      have hY := mixed_Yw_high hl hc hph (x := (n : ℤ) + 1) (by omega) (by push_cast at hn; omega)
      push_cast at hn ⊢
      have hYs : (n : ℤ) + 1 = s → Yw μ.E ((n : ℤ) + 1) = 1 := fun h => h ▸ hY1
      have hYt : (n : ℤ) + 1 = t → Yw μ.E ((n : ℤ) + 1) = 1 := fun h => h ▸ hY2
      have eq1 : μ.period + ((n : ℤ) + 1) = μ.period + n + 1 := by ring
      rw [eq1] at hX hY ⊢
      rw [e1, e2, ih, hX, hY]
      split_ifs <;> omega
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
  subst hn
  exact key n h1

/-- The row `v` is a mark row: the top diagonal of `J`. -/
theorem v_mem : (μ.width : ℤ) ∈ markRows μ := by
  obtain ⟨ht0, hts, hsv, hv1, hvr, hsp, -⟩ := mixedWords hl hc hph
  have h := mixed_Xw_high hl hc hph (x := μ.width) (by omega) le_rfl
  rw [show μ.period + (μ.width : ℤ) = (span μ.E : ℤ) by omega, Xw_span (span_pos hl.1.1)] at h
  rw [mem_markRows hl hc hph]
  exact ⟨⟨by omega, le_rfl⟩, h.symm⟩

/-- The mark rows without the top row. -/
noncomputable def mxHr (μ : MarkedInner) : Finset ℤ := (markRows μ).erase μ.width

/-- The mark columns without the slots `s` and `t`. -/
noncomputable def mxHc (μ : MarkedInner) (s t : ℤ) : Finset ℤ := ((mxYw μ).erase t).erase s

omit hl hc hph in
theorem card_filter_erase (S : Finset ℤ) {a : ℤ} (ha : a ∈ S) (θ : ℤ) :
    (((S.erase a).filter (θ ≤ ·)).card : ℤ) =
      ((S.filter (θ ≤ ·)).card : ℤ) - if θ ≤ a then 1 else 0 := by
  rw [Finset.filter_erase]
  by_cases h : θ ≤ a
  · rw [if_pos h, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨ha, h⟩)]
    have : 0 < (S.filter (θ ≤ ·)).card := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, h⟩⟩
    push_cast [Nat.cast_sub this]; ring
  · rw [if_neg h, Finset.erase_eq_of_notMem (fun hm => h (Finset.mem_filter.mp hm).2)]
    ring

theorem card_mxHr : (mxHr μ).card + 1 = (markRows μ).card := by
  unfold mxHr
  exact Finset.card_erase_add_one (v_mem hl hc hph)

theorem s_mem_erase : s ∈ (mxYw μ).erase t := by
  obtain ⟨ht0, hts, hsv, hv1, -⟩ := mixedWords hl hc hph
  exact Finset.mem_erase.mpr ⟨by omega, s_mem hl hc hph⟩

theorem card_mxHc : (mxHc μ s t).card = (mxHr μ).card := by
  have h1 := card_markRows_pos_aux hl hc hph
  have h2 : ((mxYw μ).erase t).card + 1 = (mxYw μ).card :=
    Finset.card_erase_add_one (t_mem hl hc hph)
  have h3 : (mxHc μ s t).card + 1 = ((mxYw μ).erase t).card :=
    Finset.card_erase_add_one (s_mem_erase hl hc hph)
  have := card_mxHr hl hc hph
  omega

/-- **The mark minor's lists interlace.** -/
theorem count_mxHc_le (θ : ℤ) :
    ((mxHc μ s t).filter (θ ≤ ·)).card ≤ ((mxHr μ).filter (θ ≤ ·)).card := by
  obtain ⟨ht0, hts, hsv, hv1, hvr, hsp, hHv, hHr, hpos⟩ := mixedWords hl hc hph
  have hcard := card_mxHc hl hc hph
  by_cases h0 : θ ≤ 0
  · rw [Finset.filter_true_of_mem fun x hx => by
      simp only [mxHc, mxYw, Finset.mem_filter, Finset.mem_Icc, Finset.mem_erase] at hx ⊢; omega,
      Finset.filter_true_of_mem fun x hx => by
      simp only [mxHr, mem_markRows hl hc hph, Finset.mem_erase] at hx; omega]
    exact hcard.le
  by_cases hv : (μ.width : ℤ) < θ
  · rw [Finset.filter_false_of_mem fun x hx => by
      simp only [mxHc, mxYw, Finset.mem_filter, Finset.mem_Icc, Finset.mem_erase] at hx ⊢; omega]
    exact Nat.zero_le _
  have e1 := card_filter_erase _ (s_mem_erase hl hc hph) θ
  have e2 := card_filter_erase _ (t_mem hl hc hph) θ
  have e3 := card_filter_erase _ (v_mem hl hc hph) θ
  have h1 := count_mxYw hl hc hph θ (by omega)
  have h2 := count_markRows hl hc hph θ (by omega)
  have h3 := sum_window hl hc hph θ (by omega) (by omega)
  have hθv : θ ≤ μ.width := by omega
  have hh : 2 - (if θ ≤ s then 1 else 0) - (if θ ≤ t then 1 else 0) ≤ hwd μ.E (θ - 1) := by
    have h1' := hpos (θ - 1) (by omega) (by omega)
    by_cases hs' : θ ≤ s
    · split_ifs <;> omega
    · have h2' := hwd_shift hl hc hph (θ - 1) (by omega) (by omega)
      have h3' := hpos (μ.period + (θ - 1)) (by omega) (by omega)
      have a1 : s ≤ θ - 1 := by omega
      have a2 : t ≤ θ - 1 := by omega
      rw [if_pos a1, if_pos a2] at h2'
      split_ifs <;> omega
  unfold mxHc mxHr
  omega

end Words

end SkewRibbonRecognition.Comparison
